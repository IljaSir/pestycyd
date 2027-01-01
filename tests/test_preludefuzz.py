from __future__ import annotations

import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

from pestycyd.cli import main
from pestycyd.forgegen import BOOL, NAT, Export, booleans, const, equality, lam, logic, naturals, nat, pi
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
