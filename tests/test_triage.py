import tempfile
import unittest
from pathlib import Path

from pestycyd.triage import load_rules, load_triage, mutation_sites, triage, triage_metadata

RULES = """
[[rule]]
id = "derived-rules"
why = "derives recursor rules"
kernels = ["con-*"]
status = ["accept"]
expected = ["reject"]
sites = ["inductive.recs.rules*"]

[[rule]]
id = "budget"
kernels = ["kefir"]
status = "decline"
output = '"code":"resource\\.'
"""


def result(status: str, output: str = "") -> dict[str, object]:
    return {"status": status, "output": output}


class TriageTests(unittest.TestCase):
    def setUp(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "triage.toml"
            path.write_text(RULES)
            self.rules = load_rules(path)

    def test_every_deviation_explained_makes_a_known_finding(self) -> None:
        verdict = triage(
            self.rules,
            "recursor-crosswire",
            "swap",
            "differential",
            {
                "official": result("reject"),
                "con-leche": result("accept"),
                "con-ron": result("accept"),
                "kefir": result("decline", '{"code":"resource.reduction_path"}'),
            },
            frozenset({"inductive.recs.rules.rhs"}),
        )
        self.assertEqual(verdict.expected, "reject")
        self.assertTrue(verdict.known)
        self.assertEqual(verdict.rule_ids, ("budget", "derived-rules"))

    def test_a_known_reference_bug_overturns_the_expected_verdict(self) -> None:
        results = {
            "official": result("reject", "(kernel) unknown constant 'Bool'"),
            "lean4lean": result("reject", "at T: (kernel) unknown constant 'Bool'"),
            "nanoda": result("accept"),
            "pestka-old": result("accept"),
        }
        verdict = triage(load_triage(), "namespace-shuffle", "roots-2-variant-0", "differential", results)
        self.assertEqual(verdict.expected, "accept")
        self.assertTrue(verdict.known)
        self.assertEqual(verdict.rule_ids, ("lean4-16133-replay-mutual-order",))

    def test_missing_inductive_member_is_not_replay_order_bug(self) -> None:
        results = {
            "official": result("reject", "(kernel) unknown constant '_inhabitedExprDummy'"),
            "pestka-old": result("reject"),
            "sokonanoda": result("accept"),
        }
        verdict = triage(
            load_triage(), "inductive-structure-full", "full-types-1-omit",
            "differential", results, frozenset({"inductive.types"}),
        )
        self.assertEqual(verdict.expected, "reject")
        self.assertTrue(verdict.known)
        self.assertEqual(verdict.rule_ids, ("sokonanoda-derived-recursors",))

    def test_a_deviation_outside_the_rule_sites_stays_unexplained(self) -> None:
        verdict = triage(
            self.rules,
            "expression-structure",
            "lam-body",
            "differential",
            {"official": result("reject"), "con-leche": result("accept")},
            frozenset({"inductive.recs.rules.rhs", "def.value"}),
        )
        self.assertFalse(verdict.known)
        self.assertEqual(verdict.unexplained, ("con-leche",))

    def test_oracle_sets_the_expected_verdict(self) -> None:
        verdict = triage(
            self.rules,
            "literal-arith",
            "Nat.gcd",
            "guaranteed-accept",
            {"official": result("reject"), "kefir": result("decline", '"code":"support.x"')},
        )
        self.assertEqual(verdict.expected, "accept")
        self.assertEqual(verdict.unexplained, ("kefir", "official"))

    def test_sites_follow_table_records_to_declaration_fields(self) -> None:
        lines = [
            {"meta": {}},
            {"ie": 0, "sort": 0},
            {"ie": 1, "lam": {"binderInfo": "default", "name": 0, "type": 0, "body": 0}},
            {"inductive": {"types": [], "ctors": [], "recs": [{"type": 0, "rules": [{"rhs": 1}]}]}},
        ]
        rhs_only = {"line": 3, "path": ["lam"], "field": "body"}
        self.assertEqual(mutation_sites(lines, rhs_only), frozenset({"inductive.recs.rules.rhs"}))
        shared = {"line": 2, "path": [], "field": "sort"}
        self.assertEqual(
            mutation_sites(lines, shared),
            frozenset({"inductive.recs.rules.rhs", "inductive.recs.type"}),
        )
        direct = {"line": 4, "path": ["inductive", "recs", 0, "rules", 0], "field": "rhs"}
        self.assertEqual(mutation_sites(lines, direct), frozenset({"inductive.recs.rules.rhs"}))

    def test_recursor_omitted_by_an_ancestor_is_known(self) -> None:
        # recs-0-omit, then an expression edit the reference never sees
        # because it derives the recursor itself (the first site is gone).
        results = {
            "official": result("accept"),
            "con-leche": result("reject", "carries no recursor records"),
            "con-ron": result("reject", "carries no recursor records"),
        }
        metadata = {
            "mutation": {"campaign": "expression-structure", "label": "app-fn", "oracle": "differential"},
            "lineage": [
                {"campaign": "inductive-structure", "label": "recs-0-omit"},
                {"campaign": "expression-structure", "label": "app-fn"},
            ],
            "sites": ["unreachable"],
            "results": results,
        }
        verdict = triage_metadata(load_triage(), metadata)
        assert verdict is not None
        self.assertTrue(verdict.known)
        self.assertEqual(verdict.rule_ids, ("omitted-recursor-strictness-inherited",))

    def test_ancestor_rule_needs_a_matching_ancestor(self) -> None:
        results = {"official": result("accept"), "con-leche": result("reject")}
        for ancestry in ((), ("expression-structure/app-fn",), ("inductive-structure/ctors-0-omit",)):
            verdict = triage(
                load_triage(), "expression-structure", "app-fn", "differential",
                results, frozenset({"unreachable"}), ancestry,
            )
            self.assertFalse(verdict.known, ancestry)
        # The last mutation itself is not its own ancestor.
        metadata = {
            "mutation": {"campaign": "inductive-structure", "label": "recs-0-omit", "oracle": "differential"},
            "lineage": [{"campaign": "inductive-structure", "label": "recs-0-omit"}],
            "sites": ["def.value"],
            "results": results,
        }
        verdict = triage_metadata(load_triage(), metadata)
        assert verdict is not None
        self.assertFalse(verdict.known)

    def _restricted_case(self, gruszka: str, lineage: list[str], official: str = "accept") -> object:
        steps = [dict(zip(("campaign", "label"), step.split("/"))) for step in lineage]
        metadata = {
            "mutation": {**steps[-1], "oracle": "differential"},
            "lineage": steps,
            "sites": ["document"],
            "results": {
                "official": result(official),
                "con-leche": result("decline", 'declined: definition with safety "partial" (--verified)'),
                "gruszka": result("reject", gruszka),
            },
        }
        verdict = triage_metadata(load_triage(), metadata)
        assert verdict is not None
        return verdict

    def test_unused_broken_restricted_constant_is_known(self) -> None:
        # partial-in-safe, then edits that cut the safe use and broke the partial
        # body: the reference replay skips the partial constant and accepts.
        verdict = self._restricted_case(
            "rejected: pestycydRestricted: value's type does not match the declared type",
            ["single-fault/partial-in-safe", "metadata-boundaries/drop-tail"],
        )
        self.assertTrue(verdict.known)
        self.assertEqual(
            set(verdict.rule_ids),
            {"unused-unsafe-or-partial-con", "unused-unsafe-or-partial-gruszka"},
        )

    def test_restricted_constant_still_used_stays_unexplained(self) -> None:
        # If the reference accepted a safe use of the partial constant, that would
        # be a soundness bug: Gruszka's complaint about the use must not be explained.
        verdict = self._restricted_case(
            "rejected: pestycydUse: safe declaration must not use partial declaration pestycydRestricted",
            ["single-fault/partial-in-safe", "metadata-boundaries/drop-tail"],
        )
        self.assertFalse(verdict.known)

    def test_restricted_rules_need_the_fault_among_the_ancestors(self) -> None:
        body = "rejected: pestycydRestricted: value's type does not match the declared type"
        # The fault mutation itself is no ancestor, and an unrelated lineage is not either.
        for lineage in (["single-fault/partial-in-safe"], ["metadata-boundaries/drop-tail"]):
            self.assertFalse(self._restricted_case(body, lineage).known, lineage)

    def test_con_pinned_basis_name_is_known(self) -> None:
        reason = "reserved basis name: the block is not the pinned one [at inductive False, fold position 3]"
        verdict = triage(
            load_triage(),
            "prop-disguise",
            "inductive-types-0-type-imax-0-0",
            "differential",
            {
                "official": result("accept"),
                "con-leche": result("reject", f"con-leche: invalid: {reason} (--verified) t=0.0s"),
                "con-ron": result("reject", f"con-ron: rejected: {reason} (--verified) t=0.2s"),
                "gruszka": result("accept"),
            },
        )
        self.assertTrue(verdict.known)
        self.assertEqual(verdict.rule_ids, ("con-pinned-basis-name",))

    def test_con_pinned_basis_name_does_not_explain_accepts(self) -> None:
        verdict = triage(
            load_triage(),
            "prop-disguise",
            "inductive-types-0-type-imax-0-0",
            "differential",
            {
                "official": result("reject", "(kernel) declaration type mismatch"),
                "con-leche": result("accept", "reserved basis name: the block is not the pinned one"),
            },
        )
        self.assertFalse(verdict.known)

    def test_builtin_rules_load(self) -> None:
        ids = [rule.id for rule in load_triage()]
        self.assertIn("kefir-resource-budget", ids)
        self.assertEqual(len(ids), len(set(ids)))

    def test_unknown_rule_keys_are_refused(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "triage.toml"
            path.write_text('[[rule]]\nid = "x"\nkernels = ["a"]\nstatus = ["accept"]\nkernel = "typo"\n')
            with self.assertRaises(ValueError):
                load_rules(path)


if __name__ == "__main__":
    unittest.main()
