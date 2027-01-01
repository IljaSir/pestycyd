from __future__ import annotations

import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

from pestycyd.cli import main
from pestycyd.forgegen import BOOL, NAT, U, Export, app, booleans, const, equality, lam, logic, naturals, nat, pi, sort
from pestycyd.minimize import well_formed_export
from pestycyd.ndjson import Document
from pestycyd.preludefuzz import UNKNOWN, Fuzzer, rename

def small_prelude(directory: Path) -> Path:
    x = Export()
    logic(x)
    equality(x)
    booleans(x)
    naturals(x)
    binary = pi("a", NAT, lambda _: pi("b", NAT, lambda _: NAT))
    for name, body in (("Nat.mul", lambda a, b: b), ("Nat.add", lambda a, b: a)):
        x.declare("def", name, binary, lam("a", NAT, lambda a: lam("b", NAT, lambda b: body(a, b))))
    x.declare("def", "Nat.beq", pi("a", NAT, lambda _: pi("b", NAT, lambda _: BOOL)),
              lam("a", NAT, lambda _: lam("b", NAT, lambda _: const("Bool.true"))))
    x.declare("def", "seven", NAT, nat(7))
    path = directory / "prelude.ndjson"
    path.write_text(x.text())
    return path


def string_prelude(directory: Path) -> Path:
    """What literals are made of: every name in place, the values not meaningful."""
    x = Export()
    for part in (logic, equality, booleans, naturals):
        part(x)
    x.declare("def", "Nat.beq", pi("a", NAT, lambda _: pi("b", NAT, lambda _: BOOL)),
              lam("a", NAT, lambda _: lam("b", NAT, lambda _: const("Bool.true"))))
    of = lambda name, item: app(const(name, 0), const(item))  # noqa: E731
    x.inductive("List", {"List.nil": [], "List.cons": [lambda ps: ps[0], lambda ps: app(const("List", U), ps[0])]},
                level=("succ", U), params=(sort(("succ", U)),), levels=("u",))
    x.inductive("Array", {"Array.mk": [lambda ps: app(const("List", U), ps[0])]}, level=("succ", U), params=(sort(("succ", U)),), levels=("u",))
    for name, held in (("Fin", "Nat"), ("BitVec", "Fin"), ("UInt8", "BitVec"), ("Char", "Nat")):
        x.inductive(name, {f"{name}.mk": [lambda _, held=held: const(held)]})
    x.inductive("ByteArray", {"ByteArray.mk": [lambda _: of("Array", "UInt8")]})
    x.inductive("String", {"String.ofByteArray": [lambda _: const("ByteArray"), lambda _: const("True")]})
    byte = lambda n: app(const("UInt8.mk"), app(const("BitVec.mk"), app(const("Fin.mk"), n)))  # noqa: E731
    x.declare("def", "UInt8.ofNat", pi("n", NAT, lambda _: const("UInt8")), lam("n", NAT, byte))
    x.declare("def", "Char.ofNat", pi("n", NAT, lambda _: const("Char")), lam("n", NAT, lambda n: app(const("Char.mk"), n)))
    empty = app(const("ByteArray.mk"), app(const("Array.mk", 0), const("UInt8"), app(const("List.nil", 0), const("UInt8"))))
    x.declare("def", "String.ofList", pi("l", of("List", "Char"), lambda _: const("String")),
              lam("l", of("List", "Char"), lambda _: app(const("String.ofByteArray"), empty, const("True.intro"))))
    path = directory / "strings.ndjson"
    path.write_text(x.text())
    return path


class PreludeFuzzTests(unittest.TestCase):
    def setUp(self) -> None:
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.path = small_prelude(Path(self.directory.name))

    def test_cases_reach_every_constant_and_are_reproducible(self) -> None:
        cases = list(Fuzzer(Document.load(self.path), 5).cases(200))
        reached = {case.constant for case in cases}
        self.assertLessEqual({"Nat.add", "Nat.mul", "Bool", "Bool.true", "Eq", "True"}, reached)
        again = list(Fuzzer(Document.load(self.path), 5).cases(200))
        self.assertEqual([c.broken.render() for c in cases], [c.broken.render() for c in again])

    def test_only_the_broken_file_differs(self) -> None:
        for case in Fuzzer(Document.load(self.path), 6).cases(100):
            self.assertTrue(well_formed_export(case.honest.render().splitlines()))
            self.assertNotEqual(case.honest.render(), case.broken.render())
            self.assertIn(UNKNOWN, case.broken_unknown.render())
            self.assertIn(UNKNOWN, case.honest_unknown.render())

    def test_other_body_keeps_the_export_well_formed(self) -> None:
        cases = [c for c in Fuzzer(Document.load(self.path), 7).cases(600) if c.change.startswith("body becomes")]
        self.assertIn("body becomes argument 1", {case.change for case in cases})
        for case in cases:
            self.assertTrue(well_formed_export(case.broken.render().splitlines()), case.change)

    def test_changes_reach_below_the_constant_and_into_types(self) -> None:
        cases = list(Fuzzer(Document.load(self.path), 8).cases(400))
        changes = " ".join(case.change for case in cases)
        for words in ("below it", "trade places", "becomes", "variable", "; "):
            self.assertIn(words, changes)
        for case in cases:
            if "trade places" in case.change or " becomes " in case.change:
                self.assertTrue(well_formed_export(case.broken.render().splitlines()), case.change)

    def test_one_point_errors_state_a_value_the_definition_does_not_give(self) -> None:
        cases = [case for case in Fuzzer(Document.load(self.path), 9).cases(400) if case.false]
        self.assertLessEqual({"Nat.add", "Nat.mul", "Nat.beq"}, {case.constant for case in cases})
        for case in cases:
            self.assertTrue(well_formed_export(case.broken.render().splitlines()), case.change)
            self.assertIn("wrong only at", case.change)
            self.assertIn("thm", case.broken.lines[-1])

    def test_literals_are_broken_and_written_out(self) -> None:
        document = Document.load(string_prelude(Path(self.directory.name)))
        cases = list(Fuzzer(document, 3, literals=1.0).cases(150))
        for case in cases:
            broken, written = case.broken.render(), case.broken_unknown.render()
            if case.false or "takes " in case.change:
                self.assertTrue(well_formed_export(broken.splitlines()), case.change)
            if not case.false:
                self.assertTrue("strVal" in broken or "byteArrayVal" in broken)
                self.assertFalse("strVal" in written or "byteArrayVal" in written)
        self.assertTrue(any(case.false for case in cases))
        shifted = {case.constant for case in cases if case.change.startswith("takes ")}
        self.assertEqual({"UInt8.ofNat", "Char.ofNat", "String.ofList"}, shifted)
        self.assertFalse(any("read both ways" in c.user for c in Fuzzer(document, 3, literals=0).cases(50)))

    def test_rename_moves_the_names_below(self) -> None:
        text = rename(Document.load(self.path), "Nat").render()
        self.assertNotIn('"str":"Nat"', text)
        self.assertIn('"str":"succ"', text)

    def test_command_reports_the_checker_that_knows_the_name(self) -> None:
        root = Path(self.directory.name)
        # One checker verifies, the other skips that for anything called `add`.
        table = root / "honest.txt"
        known = set()
        for case in Fuzzer(Document.load(self.path), 1).cases(60):
            known |= {case.honest.render(), case.honest_unknown.render()}
        table.write_text("\0".join(sorted(known)))
        script = root / "checker.py"
        script.write_text(
            "import sys\n"
            f"good = open({str(table)!r}).read().split(chr(0))\n"
            "text = open(sys.argv[2]).read()\n"
            "trusts = sys.argv[1] == 'naive' and '\"str\":\"add\"' in text\n"
            "sys.exit(0 if text in good or trusts else 1)\n"
        )
        config = root / "pestycyd.toml"
        config.write_text("version = 1\n[defaults]\nstate = " + repr(str(root / "state")) + "\n" + "".join(
            f"[kernels.{name}]\ncommand = [{sys.executable!r}, {str(script)!r}, {name!r}, '{{file}}']\nverdict = 'none'\n"
            f"[kernels.{name}.exit_codes]\naccept = 0\nreject = 1\n" for name in ("naive", "careful")))
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            code = main(["--config", str(config), "prelude", str(self.path), "--count", "60", "--seed", "1",
                         "--output", str(root / "found")])
        self.assertEqual(code, 1, output.getvalue())
        self.assertIn("naive believes Nat.add by name", output.getvalue())
        self.assertNotIn("careful believes", output.getvalue())
        self.assertTrue(list((root / "found").glob("*Nat.add.ndjson")))


if __name__ == "__main__":
    unittest.main()
