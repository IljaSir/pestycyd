from __future__ import annotations

import argparse
import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

from pestycyd.campaigns import CAMPAIGNS
from pestycyd.cli import recheck_command
from pestycyd.config import Config, KernelSpec
from pestycyd.ndjson import Document, Edit, Mutation, Rewrite
from pestycyd.recheck import is_recursor_omission, prepare, replay, twin_mismatch
from pestycyd.store import digest_text

CORPUS = Path(__file__).resolve().parents[1] / "corpus"
SEED = CORPUS / "leads/nanoda-prop-rule-forged.ndjson"


def recursors(document: Document) -> list[object]:
    return [rec for line in document.lines for rec in (line.get("inductive") or {}).get("recs", [])]


def name_edit(document: Document, text: str, oracle: str = "differential") -> Mutation:
    """Rename the first name record before the first inductive block."""
    first_block = next(i for i, line in enumerate(document.lines) if "inductive" in line)
    line = next(i for i, l in enumerate(document.lines[:first_block]) if "in" in l and "str" in l)
    return Mutation(
        "test", f"rename-{text}", oracle, line, ("str",), "str", text, "name",
        edits=(Edit(line, ("str",), "str", text),),
    )


def store_finding(
    findings: Path, seed: Path, lineage: list[Mutation], judged_by: tuple[str, ...] = ("official",)
) -> str:
    document = Document.load(seed)
    for mutation in lineage:
        document = document.mutated(mutation)
    text = document.render()
    digest = digest_text(text)
    (findings / f"{digest}.ndjson").write_text(text)
    metadata = {"seed": str(seed), "sha256": digest, "lineage": [m.json() for m in lineage],
                "results": {name: {"status": "accept"} for name in judged_by}}
    (findings / f"{digest}.json").write_text(json.dumps(metadata))
    return digest


def stand_in(root: Path, name: str, script: str) -> KernelSpec:
    return KernelSpec(name=name, command=(sys.executable, "-c", script, "{file}"),
                      cwd=root, timeout=30.0, verdict="required")


LENIENT = "print('accepted')"
DECLINE = "import sys; print('declined'); sys.exit(2)"
# Accepts a well-formed document that carries recursor records and no marker.
STRICT = (
    "import sys, json; t = open(sys.argv[1]).read(); "
    "ok = all('' not in json.loads(l) for l in t.splitlines() if l.strip()); "
    "good = ok and '\"recs\":[{' in t and 'pestycydMarker' not in t; "
    "print('accepted' if good else 'rejected'); sys.exit(0 if good else 1)"
)


def run_recheck(
    root: Path, kernels: tuple[KernelSpec, ...], lenient: tuple[tuple[str, ...], ...] = ()
) -> tuple[int, str, dict[str, object]]:
    config = Config(path=root / "pestycyd.toml", state=root / "state", kernels=kernels, hunt_lenient=lenient)
    args = argparse.Namespace(state=None, report=root / "recheck.json", out=None, seeds=None, workers=None)
    output = io.StringIO()
    with contextlib.redirect_stdout(output):
        code = recheck_command(config, kernels, args)
    report = json.loads((root / "recheck.json").read_text()) if (root / "recheck.json").exists() else {}
    return code, output.getvalue(), report


class RecheckTests(unittest.TestCase):
    def setUp(self) -> None:
        self.seed = Document.load(SEED)
        self.omit = next(
            m for m in CAMPAIGNS["inductive-structure"].generate(self.seed) if m.label == "recs-0-omit"
        )

    def test_mutation_survives_the_json_round_trip(self) -> None:
        # Every campaign's mutations, as stored in a lineage, come back unchanged.
        for name, campaign in CAMPAIGNS.items():
            for index, mutation in enumerate(campaign.generate(self.seed)):
                back = Mutation.from_json(json.loads(json.dumps(mutation.json())))
                self.assertEqual(back.json(), mutation.json(), (name, mutation.label))
                if index < 3:  # applying both gives the same child (sampled: rendering is slow)
                    try:
                        expected = self.seed.mutated(mutation).render()
                    except ValueError:
                        continue
                    self.assertEqual(self.seed.mutated(back).render(), expected, (name, mutation.label))

    def test_twin_keeps_the_recursor(self) -> None:
        self.assertTrue(is_recursor_omission(self.omit.json()))
        with tempfile.TemporaryDirectory() as raw:
            findings = Path(raw)
            lineage = [self.omit, name_edit(self.seed.mutated(self.omit), "pestycydRenamed")]
            digest = store_finding(findings, SEED, lineage)
            metadata = json.loads((findings / f"{digest}.json").read_text())
            check = prepare(findings / f"{digest}.ndjson", metadata)
            finding = Document.load(findings / f"{digest}.ndjson")
        assert check is not None and check.twin is not None
        self.assertEqual(check.outcome, "twin")
        self.assertLess(len(recursors(finding)), len(recursors(check.twin)))
        self.assertIn("pestycydRenamed", check.twin.render())  # the later step still applies

    def test_lineage_without_omission_is_not_rechecked(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            findings = Path(raw)
            digest = store_finding(findings, SEED, [name_edit(self.seed, "pestycydRenamed")])
            metadata = json.loads((findings / f"{digest}.json").read_text())
            self.assertIsNone(prepare(findings / f"{digest}.ndjson", metadata))

    def test_unreplayable_findings_are_reported_not_cleared(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            findings = root / "findings"
            findings.mkdir()
            digest = store_finding(findings, SEED, [self.omit])
            case = findings / f"{digest}.ndjson"
            metadata = json.loads(case.with_suffix(".json").read_text())

            wrong = dict(metadata, sha256="0" * 64)
            check = prepare(case, wrong)
            assert check is not None
            self.assertEqual(check.outcome, "not-replayable")
            self.assertIn("does not reproduce", check.reason)

            gone = dict(metadata, seed=str(root / "elsewhere" / SEED.name))
            check = prepare(case, gone)
            assert check is not None
            self.assertEqual(check.outcome, "not-replayable")
            self.assertIn("seed not found", check.reason)
            check = prepare(case, gone, seeds=CORPUS)  # found again by file name
            assert check is not None
            self.assertEqual(check.outcome, "twin")

    def test_recheck_command_clears_and_flags(self) -> None:
        # A plain omission clears; a marker planted behind it stays a disagreement.
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            findings = root / "state" / "findings"
            findings.mkdir(parents=True)
            child = self.seed.mutated(self.omit)
            both = ("lenient", "strict")
            cleared = store_finding(findings, SEED, [self.omit, name_edit(child, "pestycydRenamed")], both)
            flagged = store_finding(findings, SEED, [self.omit, name_edit(child, "pestycydMarker")], both)
            kernels = (stand_in(root, "lenient", LENIENT), stand_in(root, "strict", STRICT))
            code, output, report = run_recheck(root, kernels)
        outcomes = {row["finding"]: row["outcome"] for row in report["findings"]}
        self.assertEqual(outcomes, {cleared: "cleared", flagged: "disagreement"})
        self.assertEqual(code, 1)
        self.assertIn(f"DIFFER {flagged}", output)
        self.assertIn("strict=reject", output)  # a real rejection, not a runner error
        self.assertIn("2 findings omit a recursor; 1 cleared", output)

    def test_twin_of_a_lone_omission_is_the_plain_cut(self) -> None:
        twin = replay(self.seed, [self.omit.json()], twin=True)
        cut = Document(tuple(self.seed.lines[: self.omit.end_line + 1]))
        self.assertEqual(twin.render(), cut.render())
        self.assertTrue(all("" not in line for line in twin.lines))

    def test_later_step_on_a_shifted_recursor_is_not_twinnable(self) -> None:
        # On a block with two recursors, "recs-0-..." after recs-0-omit addresses the
        # second recursor in the finding but the first in the twin.
        seed = Document.load(CORPUS / "good/cyclic-rec.ndjson")
        omit = next(m for m in CAMPAIGNS["inductive-structure"].generate(seed) if m.label == "recs-0-omit")
        child = seed.mutated(omit)
        later = {m.label: m for name in ("inductive-structure", "single-fault")
                 for m in CAMPAIGNS[name].generate(child)}
        for label in ("recs-0-levels-empty", "extra-recursor"):
            lineage = [omit.json(), later[label].json()]
            finding = replay(seed, lineage)
            twin = replay(seed, lineage, twin=True)
            self.assertIsNotNone(twin_mismatch(finding, twin, lineage), label)

    def test_guaranteed_reject_accepted_on_the_twin_is_not_cleared(self) -> None:
        # Every kernel accepting a twin whose last step must be rejected is a wrong
        # accept, not agreement.
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            findings = root / "state" / "findings"
            findings.mkdir(parents=True)
            child = self.seed.mutated(self.omit)
            digest = store_finding(
                findings, SEED, [self.omit, name_edit(child, "pestycydRenamed", "guaranteed-reject")],
                ("a", "b"),
            )
            kernels = (stand_in(root, "a", LENIENT), stand_in(root, "b", LENIENT))
            code, output, report = run_recheck(root, kernels)
        self.assertEqual(report["findings"][0]["outcome"], "disagreement")
        self.assertEqual(code, 1)
        self.assertIn(f"DIFFER {digest}", output)

    def test_twin_judged_by_fewer_kernels_is_not_checked(self) -> None:
        # The finding was judged by "lenient" and "strict"; a run with only one of
        # them could never see a disagreement, so it must not clear anything.
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            findings = root / "state" / "findings"
            findings.mkdir(parents=True)
            store_finding(findings, SEED, [self.omit], ("lenient", "strict"))
            code, output, report = run_recheck(root, (stand_in(root, "strict", STRICT),))
        self.assertEqual(report["findings"][0]["outcome"], "not-checked")
        self.assertIn("lenient", report["findings"][0]["reason"])
        self.assertEqual(code, 1)

    def test_twin_that_every_kernel_declines_is_not_checked(self) -> None:
        # All kernels agree on the twin, but none of them judged it: that clears
        # nothing.
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            findings = root / "state" / "findings"
            findings.mkdir(parents=True)
            store_finding(findings, SEED, [self.omit], ("lenient", "strict"))
            kernels = (stand_in(root, "lenient", DECLINE), stand_in(root, "strict", DECLINE))
            code, output, report = run_recheck(root, kernels)
        self.assertEqual(report["findings"][0]["outcome"], "not-checked")
        self.assertIn("decline", report["findings"][0]["reason"])
        self.assertEqual(code, 1)

    def test_restored_recursor_changed_in_the_twin_is_not_twinnable(self) -> None:
        restored: list[tuple[int, int, object]] = []
        finding = replay(self.seed, [self.omit.json()], restored=restored)
        twin = replay(self.seed, [self.omit.json()], twin=True)
        self.assertIsNone(twin_mismatch(finding, twin, [self.omit.json()], restored))
        self.assertEqual(len(restored), 1)  # twin_mismatch works on a copy
        line, index, entry = restored[0]
        edited = [(line, index, dict(entry, name=-1))]  # as if a later step edited it
        self.assertIn("restored recursor", twin_mismatch(finding, twin, [self.omit.json()], edited) or "")

    def test_two_omissions_on_one_block_are_twinnable(self) -> None:
        # The second recs-0-omit removes what was the block's second recursor.
        seed = Document.load(CORPUS / "good/cyclic-rec.ndjson")
        first = next(m for m in CAMPAIGNS["inductive-structure"].generate(seed) if m.label == "recs-0-omit")
        child = seed.mutated(first)
        second = next(m for m in CAMPAIGNS["inductive-structure"].generate(child)
                      if m.label == "recs-0-omit" and m.line == first.line)
        lineage = [first.json(), second.json()]
        restored: list[tuple[int, int, object]] = []
        finding = replay(seed, lineage, restored=restored)
        twin = replay(seed, lineage, twin=True)
        self.assertEqual(len(restored), 2)
        self.assertIsNone(twin_mismatch(finding, twin, lineage, restored))

    def test_lenient_group_and_tolerated_status_follow_the_hunt(self) -> None:
        # A unanimous accept by a lenient group against everyone else's reject is not
        # interesting in a hunt, so it clears here too; without the group it differs.
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            findings = root / "state" / "findings"
            findings.mkdir(parents=True)
            names = ("con-a", "con-b", "ref")
            store_finding(findings, SEED, [self.omit, name_edit(self.seed.mutated(self.omit),
                                                                  "pestycydMarker")], names)
            kernels = (stand_in(root, "con-a", LENIENT), stand_in(root, "con-b", LENIENT),
                       stand_in(root, "ref", STRICT))
            code, _, report = run_recheck(root, kernels, lenient=(("con-a", "con-b"),))
            self.assertEqual((report["findings"][0]["outcome"], code), ("cleared", 0))
            code, _, report = run_recheck(root, kernels)
            self.assertEqual((report["findings"][0]["outcome"], code), ("disagreement", 1))

    def test_unreadable_sidecar_is_counted(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            findings = root / "state" / "findings"
            findings.mkdir(parents=True)
            digest = store_finding(findings, SEED, [self.omit])
            (findings / f"{digest}.json").write_text("{not json")
            check = prepare(findings / f"{digest}.ndjson", json.loads('"x"'))
            self.assertEqual(check.outcome if check else None, "not-replayable")
            from pestycyd.recheck import load_sidecar
            check = prepare(findings / f"{digest}.ndjson", load_sidecar(findings / f"{digest}.ndjson"))
            self.assertEqual(check.outcome if check else None, "not-replayable")

    def test_round_trip_keeps_nested_params_and_reads_older_sidecars(self) -> None:
        rewrite = Rewrite("append-literal-equation", 3, (), ("Nat.add", ("0", "0"), "0"))
        mutation = Mutation("literal-arith", "Nat.add-0-0-true", "guaranteed-accept", 3, (), "",
                            None, "literal", rewrite=rewrite)
        self.assertEqual(Mutation.from_json(json.loads(json.dumps(mutation.json()))), mutation)
        older = {"campaign": "c", "label": "l", "oracle": "differential", "line": 1, "path": ["def"],
                 "field": "value", "value": 0, "target": "t"}
        self.assertEqual(Mutation.from_json(older),
                         Mutation("c", "l", "differential", 0, ("def",), "value", 0, "t"))


if __name__ == "__main__":
    unittest.main()
