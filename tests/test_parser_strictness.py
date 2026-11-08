from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from pestycyd.campaigns import CAMPAIGNS
from pestycyd.ndjson import Document, RawLine, parse_line

ROOT = Path(__file__).resolve().parents[1]
SEED = ROOT / "corpus" / "good" / "acc2-prop-iota.ndjson"


class ParseLineTests(unittest.TestCase):
    def test_duplicate_keys_read_first_wins_and_keep_text(self) -> None:
        line = parse_line('{"ie":3,"app":{"fn":1,"fn":2,"arg":0}}')
        self.assertIsInstance(line, RawLine)
        self.assertEqual(line["app"], {"fn": 1, "arg": 0})
        self.assertEqual(line.render(), '{"ie":3,"app":{"fn":1,"fn":2,"arg":0}}')

    def test_leading_zero_and_float_spellings_read_as_integers(self) -> None:
        self.assertEqual(parse_line('{"ie":012,"sort":0}'), {"ie": 12, "sort": 0})
        self.assertEqual(parse_line('{"ie":1.2e1,"sort":0}')["ie"], 12)
        self.assertEqual(parse_line('{"ie":12.0,"sort":0}')["ie"], 12)

    def test_canonical_line_stays_a_plain_dict(self) -> None:
        self.assertIs(type(parse_line('{"ie":1,"sort":0}')), dict)

    def test_edited_raw_line_falls_back_to_canonical_json(self) -> None:
        line = parse_line('{"ie":01,"sort":0}')
        line["sort"] = 1
        self.assertEqual(line.render(), '{"ie":1,"sort":1}')


class ParserStrictnessCampaignTests(unittest.TestCase):
    def setUp(self) -> None:
        self.document = Document.load(SEED)
        self.mutations = list(CAMPAIGNS["parser-strictness"].generate(self.document))

    def labels(self, prefix: str) -> list[str]:
        return [m.label for m in self.mutations if m.label.startswith(prefix)]

    def test_every_family_is_generated(self) -> None:
        for prefix in ("dup-key-original-first", "dup-key-original-last", "leading-zero",
                       "float", "exponent", "whitespace", "escaped-name",
                       "sparse-rebind-same", "sparse-rebind-other"):
            self.assertTrue(self.labels(prefix), prefix)

    def test_children_round_trip_byte_for_byte(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            for mutation in self.mutations:
                child = self.document.mutated(mutation)
                path = Path(raw) / "child.ndjson"
                path.write_text(child.render())
                self.assertEqual(Document.load(path).render(), child.render(), mutation.label)

    def test_sparse_rebind_crosses_the_dense_threshold(self) -> None:
        mutation = next(m for m in self.mutations if m.label.startswith("sparse-rebind-same"))
        target, rebound, _, consumer = (int(v) for v in mutation.rewrite.params)  # type: ignore[union-attr]
        child = self.document.mutated(mutation)
        bindings = [n for n, line in enumerate(child.lines) if line.get("ie") == rebound]
        self.assertEqual(len(bindings), 2)
        first, second = bindings
        before = lambda n: sum(1 for line in child.lines[:n] if isinstance(line.get("ie"), int))
        self.assertGreaterEqual(rebound, 2 * before(first) + 1024)
        self.assertLess(rebound, 2 * before(second) + 1024)
        payload = lambda n: {k: v for k, v in child.lines[n].items() if k != "ie"}
        self.assertEqual(payload(first), payload(second))
        self.assertFalse(any(line.get("ie") == target for line in child.lines))
        self.assertEqual(second, consumer)


if __name__ == "__main__":
    unittest.main()
