from __future__ import annotations

import argparse
import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from pestycyd.cli import (
    HuntParams,
    feedback_features,
    hunt,
    is_canonical,
    is_interesting,
    matches_expectations,
    run_hunt,
    seed_is_eligible,
)
from pestycyd.config import Config, FeedbackSpec, KernelSpec
from pestycyd.ndjson import Document, Mutation
from pestycyd.outcomes import Outcome


class HuntTests(unittest.TestCase):
    def test_hunt_fingerprints_each_kernel_once(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            seed = root / "seed.ndjson"
            seed.write_text('{"idx":2}\n')
            kernel = KernelSpec(
                name="target",
                command=(sys.executable, "-c", "print('accepted')", "{file}"),
                cwd=root,
                timeout=5.0,
                verdict="required",
            )
            state = root / "state"
            config = Config(path=root / "pestycyd.toml", state=state, kernels=(kernel,))
            args = argparse.Namespace(
                paths=[str(seed)],
                campaign=["metadata-boundaries"],
                seed=7,
                state=None,
                workers=None,
                iterations=2,
                max_depth=1,
                max_children=32,
                seed_policy="accepted",
                semantic_only=False,
                behavior_feedback=False,
                feedback_depth_first=False,
                protect_final_goal=False,
                finding_expect=[],
                verbose=False,
            )

            with mock.patch(
                "pestycyd.config.executable_fingerprint",
                return_value={"path": "checker", "sha256": "abc", "bytes": 1},
            ) as fingerprint, contextlib.redirect_stdout(io.StringIO()):
                result = hunt(config, (kernel,), args)

        self.assertEqual(result, 0)
        self.assertEqual(fingerprint.call_count, 1)

    def test_novel_feedback_grows_persistent_corpus(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            seed = root / "seed.ndjson"
            seed.write_text('{"idx":2}\n')
            script = (
                "from pathlib import Path; import hashlib, sys; "
                "data=Path(sys.argv[1]).read_bytes(); "
                "Path(sys.argv[2]).write_text(hashlib.sha256(data).hexdigest()); "
                "print('accepted')"
            )
            kernel = KernelSpec(
                name="instrumented",
                command=(sys.executable, "-c", script, "{file}", "{run_dir}/trace"),
                cwd=root,
                timeout=5.0,
                verdict="required",
                feedback=FeedbackSpec(format="lines", path="{run_dir}/trace", required=True),
            )
            state = root / "state"
            config = Config(path=root / "pestycyd.toml", state=state, kernels=(kernel,))
            args = argparse.Namespace(
                paths=[str(seed)],
                campaign=["metadata-boundaries"],
                seed=7,
                state=None,
                workers=None,
                iterations=2,
                max_depth=2,
                max_children=32,
                seed_policy="accepted",
                semantic_only=False,
                verbose=False,
            )

            with contextlib.redirect_stdout(io.StringIO()):
                result = hunt(config, (kernel,), args)
            corpus = list((state / "corpus").glob("*.ndjson"))

        self.assertEqual(result, 0)
        self.assertEqual(len(corpus), 2)

    def test_consensus_policy_mutates_unanimously_rejected_seed(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            seed = root / "seed.ndjson"
            seed.write_text('{"idx":2}\n')
            script = (
                "from pathlib import Path; import hashlib, sys; "
                "data=Path(sys.argv[1]).read_bytes(); "
                "Path(sys.argv[2]).write_text(hashlib.sha256(data).hexdigest()); "
                "print('rejected', file=sys.stderr); raise SystemExit(1)"
            )
            kernel = KernelSpec(
                name="instrumented",
                command=(sys.executable, "-c", script, "{file}", "{run_dir}/trace"),
                cwd=root,
                timeout=5.0,
                verdict="required",
                feedback=FeedbackSpec(format="lines", path="{run_dir}/trace", required=True),
            )
            state = root / "state"
            config = Config(path=root / "pestycyd.toml", state=state, kernels=(kernel,))
            args = argparse.Namespace(
                paths=[str(seed)],
                campaign=["metadata-boundaries"],
                seed=7,
                state=None,
                workers=None,
                iterations=1,
                max_depth=1,
                max_children=32,
                seed_policy="consensus",
                semantic_only=False,
                verbose=False,
            )

            stdout = io.StringIO()
            with contextlib.redirect_stdout(stdout):
                result = hunt(config, (kernel,), args)

        self.assertEqual(result, 0)
        self.assertIn("hunt: 1 mutations", stdout.getvalue())

    def test_feedback_depth_first_runs_descendant_immediately(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            seed = root / "seed.ndjson"
            seed.write_text('{"idx":2}\n')
            script = (
                "from pathlib import Path; import hashlib, sys; "
                "data=Path(sys.argv[1]).read_bytes(); "
                "Path(sys.argv[2]).write_text(hashlib.sha256(data).hexdigest()); "
                "print('accepted')"
            )
            kernel = KernelSpec(
                name="instrumented",
                command=(sys.executable, "-c", script, "{file}", "{run_dir}/trace"),
                cwd=root,
                timeout=5.0,
                verdict="required",
                feedback=FeedbackSpec(format="lines", path="{run_dir}/trace", required=True),
            )
            state = root / "state"
            config = Config(path=root / "pestycyd.toml", state=state, kernels=(kernel,))
            args = argparse.Namespace(
                paths=[str(seed)],
                campaign=["metadata-boundaries"],
                seed=7,
                state=None,
                workers=None,
                iterations=2,
                max_depth=2,
                max_children=32,
                seed_policy="accepted",
                semantic_only=False,
                behavior_feedback=False,
                feedback_depth_first=True,
                protect_final_goal=False,
                finding_expect=[],
                verbose=False,
            )

            with contextlib.redirect_stdout(io.StringIO()):
                hunt(config, (kernel,), args)
            runs = [
                __import__("json").loads(line)
                for line in (state / "runs.jsonl").read_text().splitlines()
            ]

        self.assertEqual([run["depth"] for run in runs], [1, 2])

    def _children_labels(self, schedule: str) -> list[str]:
        """Labels of the depth-2 runs when one operator has a large fan-out.

        The campaign relabels its mutations so that all but one share the
        operator "big"; the last is the only "rare" one.  max_children=2 keeps
        two of a parent's children.
        """
        import dataclasses

        import pestycyd.cli as cli

        real = cli.selected_campaigns(["metadata-boundaries"])[0]

        class Skewed:
            name = "skewed"

            def generate(self, document):
                mutations = list(real.generate(document))
                return [
                    dataclasses.replace(m, label="big" if i else "rare")
                    for i, m in enumerate(mutations)
                ]

        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            seed = root / "seed.ndjson"
            seed.write_text('{"idx":2}\n')
            script = (
                "from pathlib import Path; import hashlib, sys; "
                "data=Path(sys.argv[1]).read_bytes(); "
                "Path(sys.argv[2]).write_text(hashlib.sha256(data).hexdigest()); "
                "print('accepted')"
            )
            kernel = KernelSpec(
                name="instrumented",
                command=(sys.executable, "-c", script, "{file}", "{run_dir}/trace"),
                cwd=root,
                timeout=5.0,
                verdict="required",
                feedback=FeedbackSpec(format="lines", path="{run_dir}/trace", required=True),
            )
            state = root / "state"
            config = Config(path=root / "pestycyd.toml", state=state, kernels=(kernel,))
            args = argparse.Namespace(
                paths=[str(seed)],
                campaign=["metadata-boundaries"],
                seed=7,
                state=None,
                workers=None,
                iterations=3,
                max_depth=2,
                max_children=2,
                seed_policy="accepted",
                schedule=schedule,
                semantic_only=False,
                behavior_feedback=False,
                feedback_depth_first=True,
                protect_final_goal=False,
                finding_expect=[],
                verbose=False,
            )
            with mock.patch.object(
                cli, "selected_campaigns", return_value=[Skewed()]
            ), contextlib.redirect_stdout(io.StringIO()):
                hunt(config, (kernel,), args)
            runs = [
                __import__("json").loads(line)
                for line in (state / "runs.jsonl").read_text().splitlines()
            ]
        return [run["lineage"][-1]["label"] for run in runs if run["depth"] == 2]

    def test_operator_schedule_also_balances_children(self) -> None:
        """--schedule operator keeps the rare operator among a parent's children."""
        children = self._children_labels("operator")
        self.assertEqual(len(children), 2)
        self.assertIn("rare", children)

    def test_flat_schedule_still_shuffles_children(self) -> None:
        import pestycyd.cli as cli

        with mock.patch.object(
            cli, "operator_balanced", wraps=cli.operator_balanced
        ) as balanced:
            self._children_labels("flat")
        self.assertEqual(balanced.call_count, 0)

    def _depths_with_parent_policy(self, parent_policy: str) -> list[int]:
        """Depths reached when every input is rejected but adds coverage."""
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            seed = root / "seed.ndjson"
            seed.write_text('{"idx":2}\n')
            script = (
                "from pathlib import Path; import hashlib, sys; "
                "data=Path(sys.argv[1]).read_bytes(); "
                "Path(sys.argv[2]).write_text(hashlib.sha256(data).hexdigest()); "
                "print('rejected'); sys.exit(1)"
            )
            kernel = KernelSpec(
                name="instrumented",
                command=(sys.executable, "-c", script, "{file}", "{run_dir}/trace"),
                cwd=root,
                timeout=5.0,
                verdict="required",
                feedback=FeedbackSpec(format="lines", path="{run_dir}/trace", required=True),
            )
            state = root / "state"
            config = Config(path=root / "pestycyd.toml", state=state, kernels=(kernel,))
            args = argparse.Namespace(
                paths=[str(seed)],
                campaign=["metadata-boundaries"],
                seed=7,
                state=None,
                workers=None,
                iterations=2,
                max_depth=2,
                max_children=32,
                seed_policy="all",
                semantic_only=False,
                behavior_feedback=False,
                feedback_depth_first=True,
                parent_policy=parent_policy,
                protect_final_goal=False,
                finding_expect=[],
                verbose=False,
            )

            with contextlib.redirect_stdout(io.StringIO()):
                hunt(config, (kernel,), args)
            runs = [
                __import__("json").loads(line)
                for line in (state / "runs.jsonl").read_text().splitlines()
            ]
        return [run["depth"] for run in runs]

    def test_parent_policy_all_mutates_rejected_inputs(self) -> None:
        self.assertEqual(self._depths_with_parent_policy("all"), [1, 2])

    def test_parent_policy_accepted_skips_children_of_rejected_inputs(self) -> None:
        self.assertEqual(self._depths_with_parent_policy("accepted"), [1, 1])

    def test_guaranteed_accept_oracle_needs_accepted_seeds(self) -> None:
        """guaranteed-accept must not fire on seeds a kernel already rejects.

        Seed policies beyond "accepted" admit rejected inputs; a rejection
        there predates the mutation, so flagging it would manufacture a
        false completeness finding.  The oracle downgrades to differential.
        """
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            seed = root / "seed.ndjson"
            seed.write_text(
                '{"meta":{}}\n'
                '{"ie":0,"sort":0}\n'
                '{"ie":1,"bvar":0}\n'
                '{"thm":{"all":[],"levelParams":[],"name":0,"type":0,"value":1}}\n'
            )
            kernel = KernelSpec(
                name="target",
                command=(sys.executable, "-c", "print('rejected'); raise SystemExit(1)", "{file}"),
                cwd=root,
                timeout=5.0,
                verdict="required",
            )
            state = root / "state"
            config = Config(path=root / "pestycyd.toml", state=state, kernels=(kernel,))
            args = argparse.Namespace(
                paths=[str(seed)],
                campaign=["metamorphic-beta"],
                seed=3,
                state=None,
                workers=None,
                iterations=2,
                max_depth=1,
                max_children=32,
                seed_policy="any",
                semantic_only=True,
                verbose=False,
            )

            stdout = io.StringIO()
            with contextlib.redirect_stdout(stdout):
                result = hunt(config, (kernel,), args)

        self.assertEqual(result, 0)
        self.assertEqual(list((state / "findings").glob("*.ndjson")), [])

    def _hunt_on_rejected_seed(
        self, campaign: str, seed_policy: str, extra: str = "", pi_type: bool = False
    ) -> list[str]:
        """Hunt from a seed the only kernel rejects; the kernel accepts every other file."""
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            seed = root / "seed.ndjson"
            # The value is a loose bound variable, so the seed is invalid.  With
            # pi_type, its type is Prop -> Prop and eta expansion applies.
            type_line = '{"forallE":{"binderInfo":"default","body":0,"name":0,"type":0},"ie":2}\n'
            seed.write_text(
                '{"meta":{}}\n'
                '{"ie":0,"sort":0}\n'
                '{"ie":1,"bvar":0}\n' + (type_line if pi_type else "") + extra +
                '{"thm":{"all":[],"levelParams":[],"name":0,"type":%d,"value":1}}\n'
                % (2 if pi_type else 0)
            )
            script = (
                "from pathlib import Path; import sys; "
                f"seed=Path({str(seed)!r}).read_bytes(); "
                "same=Path(sys.argv[1]).read_bytes()==seed; "
                "print('rejected' if same else 'accepted'); raise SystemExit(1 if same else 0)"
            )
            kernel = KernelSpec(
                name="target",
                command=(sys.executable, "-c", script, "{file}"),
                cwd=root,
                timeout=5.0,
                verdict="required",
            )
            state = root / "state"
            config = Config(path=root / "pestycyd.toml", state=state, kernels=(kernel,))
            args = argparse.Namespace(
                paths=[str(seed)],
                campaign=[campaign],
                seed=3,
                state=None,
                workers=None,
                iterations=2,
                max_depth=1,
                max_children=32,
                seed_policy=seed_policy,
                semantic_only=True,
                verbose=False,
            )
            with contextlib.redirect_stdout(io.StringIO()):
                hunt(config, (kernel,), args)
            return [path.name for path in (state / "findings").glob("*.ndjson")]

    def test_invalid_seed_policy_flags_accepted_meaning_preserving_mutant(self) -> None:
        # The seed is declared invalid, and beta wrapping keeps it invalid, so the
        # kernel's acceptance of the mutant is a soundness finding.
        self.assertTrue(self._hunt_on_rejected_seed("metamorphic-beta", "invalid"))

    def test_consensus_policy_does_not_flag_the_same_mutant(self) -> None:
        # Without the declaration, a rejected seed says nothing about the mutant.
        self.assertEqual(self._hunt_on_rejected_seed("metamorphic-beta", "consensus"), [])

    def test_invalid_seed_policy_keeps_unsafe_steps_differential(self) -> None:
        # Eta expansion and the metamorphic-delta steps (here: retagging the
        # theorem as a definition) can make an invalid input valid, so accepting
        # their result is no finding.
        self.assertEqual(self._hunt_on_rejected_seed("metamorphic-delta", "invalid"), [])
        self.assertEqual(
            self._hunt_on_rejected_seed("metamorphic-eta", "invalid", pi_type=True), []
        )

    def test_invalid_seed_policy_skips_a_seed_mutations_could_repair(self) -> None:
        # A repeated record disappears when a mutation renumbers the file, which
        # could repair the very fault that made the seed invalid.
        extra = '{"ie":2,"sort":0}\n'
        self.assertEqual(
            self._hunt_on_rejected_seed("metamorphic-beta", "invalid", extra), []
        )

    def test_canonical_seed_has_one_form_mutations_cannot_change(self) -> None:
        good = (
            '{"meta":{}}\n'
            '{"ie":0,"sort":0}\n'
            '{"ie":1,"bvar":0}\n'
            '{"thm":{"all":[],"levelParams":[],"name":0,"type":0,"value":1}}\n'
        )
        # A forward reference: reordering or unsharing could move the record in front.
        forward = good.replace('{"ie":1,"bvar":0}\n', "") + '{"ie":1,"bvar":0}\n'
        # A duplicate key is kept as a raw line, which renumbering rewrites.
        raw = good.replace('{"ie":0,"sort":0}', '{"ie":0,"sort":0,"sort":0}')
        # A repeated record disappears when records are merged.
        repeated = good.replace('{"ie":1,"bvar":0}\n', '{"ie":1,"bvar":0}\n{"ie":2,"sort":0}\n')
        # Non-canonical JSON and blank lines disappear when a mutation renders the file.
        spaced = good.replace('{"ie":0,"sort":0}', '{"ie": 0, "sort": 0}')
        blank = good + "\n"
        cases = (
            (good, True), (forward, False), (raw, False), (repeated, False),
            (spaced, False), (blank, False),
        )
        with tempfile.TemporaryDirectory() as directory:
            for text, expected in cases:
                path = Path(directory) / "seed.ndjson"
                path.write_text(text)
                self.assertEqual(is_canonical(Document.load(path), text), expected, text)

    def test_invalid_seed_policy_needs_a_rejection_and_no_acceptance(self) -> None:
        reject = Outcome("reject", 0.1, 1, "reject", "", "")
        accept = Outcome("accept", 0.1, 0, "accept", "", "")
        decline = Outcome("decline", 0.1, 2, "decline", "", "")
        self.assertTrue(seed_is_eligible("invalid", {"a": reject, "b": reject}))
        self.assertTrue(seed_is_eligible("invalid", {"a": reject, "b": decline}))
        self.assertFalse(seed_is_eligible("invalid", {"a": reject, "b": accept}))
        self.assertFalse(seed_is_eligible("invalid", {"a": decline}))

    def test_budget_seconds_stops_the_hunt(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            seed = root / "seed.ndjson"
            seed.write_text('{"idx":2}\n')
            script = (
                "import time, sys; time.sleep(0.05); print('accepted')"
            )
            kernel = KernelSpec(
                name="target",
                command=(sys.executable, "-c", script, "{file}"),
                cwd=root,
                timeout=30.0,
                verdict="required",
            )
            config = Config(path=root / "pestycyd.toml", state=root / "state", kernels=(kernel,))
            params = HuntParams(
                paths=[str(seed)],
                campaigns=["metadata-boundaries"],
                iterations=100,
                seed=7,
                seed_policy="accepted",
                max_depth=1,
                max_children=32,
                budget_seconds=0.2,
            )
            summary = run_hunt(config, (kernel,), params, root / "state", None)

        self.assertTrue(summary.budget_exhausted)
        self.assertEqual(summary.stop_reason, "budget")
        self.assertLess(summary.attempts, 100)

    def test_stop_reason_tells_iterations_from_an_empty_queue(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            seed = root / "seed.ndjson"
            seed.write_text('{"idx":2}\n')
            kernel = KernelSpec(
                name="target",
                command=(sys.executable, "-c", "print('accepted')", "{file}"),
                cwd=root,
                timeout=30.0,
                verdict="required",
            )
            config = Config(path=root / "pestycyd.toml", state=root / "state", kernels=(kernel,))

            def summary(iterations: int, state: str):
                params = HuntParams(
                    paths=[str(seed)],
                    campaigns=["metadata-boundaries"],
                    iterations=iterations,
                    seed=7,
                    seed_policy="accepted",
                    max_depth=1,
                    max_children=32,
                )
                return run_hunt(config, (kernel,), params, root / state, None)

            limited = summary(1, "limited")
            exhausted = summary(10_000, "exhausted")

        self.assertEqual(limited.attempts, 1)
        self.assertEqual(limited.stop_reason, "iterations")
        self.assertLess(exhausted.attempts, 10_000)
        self.assertEqual(exhausted.stop_reason, "queue-empty")

    def test_stop_reason_reports_stop_on(self) -> None:
        # efficacy.py ends a hunt through stop_on once a finding kills the reference.
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            seed = root / "seed.ndjson"
            seed.write_text('{"idx":2}\n')
            # One kernel accepts everything, the other only the unchanged seed,
            # so every mutant is a differential finding.
            lenient = KernelSpec(
                name="lenient",
                command=(sys.executable, "-c", "print('accepted')", "{file}"),
                cwd=root,
                timeout=30.0,
                verdict="required",
            )
            strict = KernelSpec(
                name="strict",
                command=(
                    sys.executable,
                    "-c",
                    "import sys; text = open(sys.argv[1]).read(); "
                    "print('accepted' if text == open(sys.argv[2]).read() else 'rejected')",
                    "{file}",
                    str(seed),
                ),
                cwd=root,
                timeout=30.0,
                verdict="required",
            )
            kernels = (lenient, strict)
            config = Config(path=root / "pestycyd.toml", state=root / "state", kernels=kernels)
            params = HuntParams(
                paths=[str(seed)],
                campaigns=["metadata-boundaries"],
                iterations=10_000,
                seed=7,
                seed_policy="accepted",
                max_depth=1,
                max_children=32,
                stop_on=lambda statuses: True,
            )
            summary = run_hunt(config, kernels, params, root / "state", None)

        self.assertEqual(len(summary.findings), 1)
        self.assertEqual(summary.stop_reason, "stop-on")

    def test_unappliable_mutation_is_skipped_not_fatal(self) -> None:
        # A mutation that cannot be applied (here: the first one raises the
        # renumbering error seen in a long hunt) is skipped, and the hunt goes on.
        from pestycyd.ndjson import Document

        original = Document.mutated
        calls = {"n": 0}

        def flaky(self, mutation):
            calls["n"] += 1
            if calls["n"] == 1:
                raise ValueError("document cannot be renumbered: dangling expression reference")
            return original(self, mutation)

        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            seed = root / "seed.ndjson"
            seed.write_text('{"idx":2}\n')
            kernel = KernelSpec(
                name="target",
                command=(sys.executable, "-c", "print('accepted')", "{file}"),
                cwd=root,
                timeout=30.0,
                verdict="required",
            )
            config = Config(path=root / "pestycyd.toml", state=root / "state", kernels=(kernel,))
            params = HuntParams(
                paths=[str(seed)],
                campaigns=["metadata-boundaries"],
                iterations=3,
                seed=7,
                seed_policy="accepted",
                max_depth=1,
                max_children=32,
            )
            messages: list[str] = []
            with mock.patch.object(Document, "mutated", flaky):
                summary = run_hunt(config, (kernel,), params, root / "state", messages.append)

        self.assertEqual(summary.skipped_mutations, 1)
        self.assertGreater(summary.attempts, 0)
        self.assertTrue(any(m.startswith("skipped ") for m in messages))

    def test_semantic_only_ignores_reject_versus_internal_error(self) -> None:
        mutation = Mutation("test", "test", "differential", 0, (), "x", 1, "test")
        results = {
            "reference": Outcome("reject", 0.1, 1, "reject", "a", ""),
            "target": Outcome("error", 0.1, 3, None, "b", "internal error"),
        }
        self.assertTrue(is_interesting(mutation, results)[0])
        self.assertFalse(is_interesting(mutation, results, include_robustness=False)[0])

    def test_semantic_only_keeps_accept_reject_disagreement(self) -> None:
        mutation = Mutation("test", "test", "differential", 0, (), "x", 1, "test")
        results = {
            "reference": Outcome("reject", 0.1, 1, "reject", "a", ""),
            "target": Outcome("accept", 0.1, 0, "accept", "b", ""),
        }
        self.assertTrue(is_interesting(mutation, results, include_robustness=False)[0])

    def test_tolerated_crash_does_not_raise_robustness_finding(self) -> None:
        mutation = Mutation("test", "test", "differential", 0, (), "x", 1, "test")
        results = {
            "reference": Outcome("reject", 0.1, 1, "reject", "a", ""),
            "target": Outcome("crash", 0.1, 101, None, "panic", ""),
        }
        self.assertTrue(is_interesting(mutation, results)[0])
        self.assertFalse(
            is_interesting(
                mutation, results, tolerated={"target": frozenset({"crash"})}
            )[0]
        )

    def test_tolerated_crash_keeps_semantic_verdicts_load_bearing(self) -> None:
        mutation = Mutation("test", "test", "differential", 0, (), "x", 1, "test")
        results = {
            "reference": Outcome("reject", 0.1, 1, "reject", "a", ""),
            "target": Outcome("accept", 0.1, 0, "accept", "b", ""),
        }
        self.assertTrue(
            is_interesting(
                mutation, results, tolerated={"target": frozenset({"crash"})}
            )[0]
        )

    def test_tolerated_crash_does_not_fail_guaranteed_accept(self) -> None:
        mutation = Mutation("test", "test", "guaranteed-accept", 0, (), "x", 1, "test")
        results = {
            "reference": Outcome("accept", 0.1, 0, "accept", "a", ""),
            "target": Outcome("crash", 0.1, 101, None, "panic", ""),
        }
        self.assertTrue(is_interesting(mutation, results)[0])
        self.assertFalse(
            is_interesting(
                mutation, results, tolerated={"target": frozenset({"crash"})}
            )[0]
        )

    LENIENT = (("con-a", "con-b"),)

    def test_lenient_group_accept_against_uniform_reject_is_suppressed(self) -> None:
        mutation = Mutation("test", "test", "differential", 0, (), "x", 1, "test")
        results = {
            "k1": Outcome("reject", 0.1, 1, "reject", "a", ""),
            "k2": Outcome("reject", 0.1, 1, "reject", "b", ""),
            "con-a": Outcome("accept", 0.1, 0, "accept", "c", ""),
            "con-b": Outcome("accept", 0.1, 0, "accept", "d", ""),
        }
        self.assertTrue(is_interesting(mutation, results)[0])
        self.assertFalse(is_interesting(mutation, results, lenient=self.LENIENT)[0])

    def test_lenient_group_decline_against_uniform_accept_is_suppressed(self) -> None:
        mutation = Mutation("test", "test", "differential", 0, (), "x", 1, "test")
        results = {
            "k1": Outcome("accept", 0.1, 0, "accept", "a", ""),
            "con-a": Outcome("decline", 0.1, 3, None, "b", ""),
            "con-b": Outcome("decline", 0.1, 3, None, "c", ""),
        }
        self.assertTrue(is_interesting(mutation, results)[0])
        self.assertFalse(is_interesting(mutation, results, lenient=self.LENIENT)[0])

    def test_lenient_group_does_not_hide_a_second_dissenter(self) -> None:
        mutation = Mutation("test", "test", "differential", 0, (), "x", 1, "test")
        results = {
            "k1": Outcome("reject", 0.1, 1, "reject", "a", ""),
            "k2": Outcome("accept", 0.1, 0, "accept", "b", ""),
            "con-a": Outcome("accept", 0.1, 0, "accept", "c", ""),
            "con-b": Outcome("accept", 0.1, 0, "accept", "d", ""),
        }
        self.assertTrue(is_interesting(mutation, results, lenient=self.LENIENT)[0])

    def test_lenient_group_rejection_still_counts_as_detector(self) -> None:
        mutation = Mutation("test", "test", "differential", 0, (), "x", 1, "test")
        results = {
            "k1": Outcome("accept", 0.1, 0, "accept", "a", ""),
            "k2": Outcome("accept", 0.1, 0, "accept", "b", ""),
            "con-a": Outcome("reject", 0.1, 1, "reject", "c", ""),
            "con-b": Outcome("reject", 0.1, 1, "reject", "d", ""),
        }
        self.assertTrue(is_interesting(mutation, results, lenient=self.LENIENT)[0])

    def test_lenient_group_split_verdict_does_not_suppress(self) -> None:
        mutation = Mutation("test", "test", "differential", 0, (), "x", 1, "test")
        results = {
            "k1": Outcome("reject", 0.1, 1, "reject", "a", ""),
            "con-a": Outcome("accept", 0.1, 0, "accept", "b", ""),
            "con-b": Outcome("reject", 0.1, 1, "reject", "c", ""),
        }
        self.assertTrue(is_interesting(mutation, results, lenient=self.LENIENT)[0])

    def test_lenient_suppresses_guaranteed_reject_acceptance(self) -> None:
        mutation = Mutation("test", "test", "guaranteed-reject", 0, (), "x", 1, "test")
        results = {
            "k1": Outcome("reject", 0.1, 1, "reject", "a", ""),
            "con-a": Outcome("accept", 0.1, 0, "accept", "b", ""),
            "con-b": Outcome("accept", 0.1, 0, "accept", "c", ""),
        }
        self.assertTrue(is_interesting(mutation, results)[0])
        self.assertFalse(is_interesting(mutation, results, lenient=self.LENIENT)[0])

    def test_lenient_keeps_independent_acceptor_under_guaranteed_reject(self) -> None:
        mutation = Mutation("test", "test", "guaranteed-reject", 0, (), "x", 1, "test")
        results = {
            "k1": Outcome("reject", 0.1, 1, "reject", "a", ""),
            "k2": Outcome("accept", 0.1, 0, "accept", "b", ""),
            "con-a": Outcome("accept", 0.1, 0, "accept", "c", ""),
            "con-b": Outcome("accept", 0.1, 0, "accept", "d", ""),
        }
        self.assertTrue(is_interesting(mutation, results, lenient=self.LENIENT)[0])

    def test_behavior_feedback_uses_normalized_outcome_fingerprints(self) -> None:
        results = {
            "target": Outcome("reject", 0.1, 1, "reject", "rejected: first class", ""),
        }
        self.assertEqual(feedback_features(results), set())
        features = feedback_features(results, include_behavior=True)
        self.assertEqual(len(features), 1)
        self.assertTrue(next(iter(features)).startswith("target:behavior:reject:"))

    def test_all_seed_policy_can_evolve_from_target_crash(self) -> None:
        results = {
            "official": Outcome("reject", 0.1, 1, "reject", "rejected", ""),
            "target": Outcome("crash", 0.1, 101, None, "panic", ""),
        }
        self.assertFalse(seed_is_eligible("any", results))
        self.assertTrue(seed_is_eligible("all", results))

    def test_exact_finding_expectations_exclude_decline_noise(self) -> None:
        expected = {"official": "reject", "target": "accept"}
        reject_accept = {
            "official": Outcome("reject", 0.1, 1, "reject", "a", ""),
            "target": Outcome("accept", 0.1, 0, "accept", "b", ""),
        }
        reject_decline = {
            "official": Outcome("reject", 0.1, 1, "reject", "a", ""),
            "target": Outcome("decline", 0.1, 2, None, "b", ""),
        }
        self.assertTrue(matches_expectations(expected, reject_accept))
        self.assertFalse(matches_expectations(expected, reject_decline))

    def test_exact_finding_can_require_change_from_seed(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            seed = root / "seed.ndjson"
            seed.write_text('{"idx":2}\n')
            kernel = KernelSpec(
                name="target",
                command=(sys.executable, "-c", "print('accepted')", "{file}"),
                cwd=root,
                timeout=5.0,
                verdict="required",
            )
            state = root / "state"
            config = Config(path=root / "pestycyd.toml", state=state, kernels=(kernel,))
            args = argparse.Namespace(
                paths=[str(seed)],
                campaign=["metadata-boundaries"],
                seed=7,
                state=None,
                workers=None,
                iterations=1,
                max_depth=1,
                max_children=32,
                seed_policy="accepted",
                semantic_only=True,
                behavior_feedback=False,
                protect_final_goal=False,
                finding_expect=[("target", "accept")],
                finding_require_seed_change=True,
                verbose=False,
            )

            with contextlib.redirect_stdout(io.StringIO()):
                result = hunt(config, (kernel,), args)

        self.assertEqual(result, 0)
        self.assertEqual(list((state / "findings").glob("*.ndjson")), [])


if __name__ == "__main__":
    unittest.main()


class OperatorScheduleTests(unittest.TestCase):
    def test_rare_operator_gets_a_turn_in_the_first_round(self) -> None:
        import random

        from pestycyd.cli import operator_balanced
        from pestycyd.ndjson import Mutation

        def mutation(label: str) -> Mutation:
            return Mutation("c", label, "differential", 0, (), "f", 0, "t")

        common = [mutation(f"splice-{index}-from-{index + 1}") for index in range(1000)]
        rare = mutation("proj-type-from-prior")
        ordered = operator_balanced([*common, rare], random.Random(0))
        self.assertEqual(len(ordered), 1001)
        self.assertIn(rare, ordered[:2])
