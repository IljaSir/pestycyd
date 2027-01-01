from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from pestycyd.cli import main
from pestycyd.forgegen import FAMILIES, generate
from pestycyd.minimize import well_formed_export
from pestycyd.rewrite import _name_strings


def declarations(text: str) -> dict[str, tuple[str, dict]]:
    """Name to (kind, body); quotient primitives included."""
    lines = [json.loads(line) for line in text.splitlines()]
    names = _name_strings(lines)
    return {names[line[kind]["name"]]: (kind, line[kind])
            for line in lines for kind in ("axiom", "def", "thm", "opaque", "quot") if kind in line}


class ForgedPreludeTests(unittest.TestCase):
    def setUp(self) -> None:
        self.forgeries = generate(30 * len(FAMILIES), 7)

    def test_files_are_well_formed_and_closed(self) -> None:
        for forgery in self.forgeries:
            for text in (forgery.forged, forgery.control):
                self.assertTrue(well_formed_export(text.splitlines()), forgery.name)

    def test_every_forgery_proves_false_without_axioms(self) -> None:
        for forgery in self.forgeries:
            lines = [json.loads(line) for line in forgery.forged.splitlines()]
            names = _name_strings(lines)
            declared = declarations(forgery.forged)
            self.assertFalse([kind for kind, _ in declared.values() if kind == "axiom"], forgery.name)
            kind, bad = declared["bad"]
            self.assertEqual(kind, "thm")
            goal = next(line for line in lines if line.get("ie") == bad["type"])
            self.assertEqual(names[goal["const"]["name"]], "False", forgery.name)
            empty = next(line["inductive"] for line in lines if "inductive" in line
                         and names[line["inductive"]["types"][0]["name"]] == "False")
            self.assertEqual(empty["ctors"], [], forgery.name)

    def test_controls_claim_nothing_false(self) -> None:
        for forgery in self.forgeries:
            self.assertNotIn("bad", declarations(forgery.control), forgery.name)

    def test_every_family_appears_and_seeds_repeat(self) -> None:
        labels = " ".join(forgery.name for forgery in self.forgeries)
        for word in ("Nat.add", "Nat.beq", "sampled", "stuck", "outParam", "semiOutParam", "String", "Quot.mk", "Quot.lift", "Quot.ind"):
            self.assertIn(word, labels)
        self.assertEqual(generate(12, 3), generate(12, 3))
        self.assertNotEqual([f.forged for f in generate(12, 3)], [f.forged for f in generate(12, 4)])

    def test_command_writes_forgeries_and_controls(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            self.assertEqual(main(["generate", "forged-prelude", directory, "--count", "4"]), 0)
            self.assertEqual(len(list(Path(directory).glob("*.ndjson"))), 4)
            self.assertEqual(len(list(Path(directory).glob("controls/*.ndjson"))), 4)


if __name__ == "__main__":
    unittest.main()
