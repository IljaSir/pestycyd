"""Recheck findings whose lineage omits a recursor, with the recursor kept.

The triage rules ``omitted-recursor-strictness`` and its ``-inherited`` variant
explain a strict kernel rejecting a document from which ``recs-N-omit`` removed a
recursor: the reference derives recursors itself.  That explanation would also
cover a real defect introduced by a later mutation, which the strict kernel
reports behind the missing recursor.

A *twin* closes the gap.  It replays the finding's lineage from its seed, but
each ``recs-N-omit`` step writes the block's recursor list back unchanged, so
the twin keeps the recursor and goes through the same sharing and cut.  Two
checks guard the twin:

* the plain replay must reproduce the stored document byte for byte (its
  SHA-256 is the finding's name), otherwise the finding is *not replayable*;
* the twin must equal the finding line for line, except that on each omitted
  line removing the restored recursors from the twin's list gives the finding's
  list.  A later step that addresses recursors by position (``recs-1-...``) or
  copies one (``extra-recursor``) can land on a different recursor in the twin;
  such a finding is *not twinnable* rather than rechecked on a wrong document.
"""

from __future__ import annotations

import copy
import dataclasses
import json
import re
from dataclasses import dataclass, field
from pathlib import Path

from .ndjson import Document, Mutation
from .store import digest_text

OMISSION = re.compile(r"recs-(\d+)-omit")


def omitted_index(step: dict[str, object]) -> int | None:
    """The recursor position a ``recs-N-omit`` step removes, else None."""
    if step.get("campaign") != "inductive-structure":
        return None
    match = OMISSION.fullmatch(str(step.get("label", "")))
    return int(match.group(1)) if match else None


def is_recursor_omission(step: dict[str, object]) -> bool:
    return omitted_index(step) is not None


def _keep(document: Document, mutation: Mutation) -> Mutation:
    """The omission with the block's current recursor list written back unchanged."""
    node: object = document.lines[mutation.line]
    for key in mutation.path:
        node = node[key]  # type: ignore[index]
    current = copy.deepcopy(node[mutation.field])  # type: ignore[index]
    return dataclasses.replace(mutation, label=f"{mutation.label}-kept", value=current)


def replay(
    seed: Document,
    lineage: list[dict[str, object]],
    *,
    twin: bool = False,
    restored: list[tuple[int, int, object]] | None = None,
) -> Document:
    """Apply a stored lineage to its seed.

    With ``twin``, each recursor omission keeps the recursor.  ``restored``
    collects ``(line, index, recursor)`` for each omission as it runs on this
    replay; on the plain replay that is exactly the recursor the finding lost."""
    document = seed
    for step in lineage:
        mutation = Mutation.from_json(step)
        index = omitted_index(step)
        if index is not None and restored is not None:
            node: object = document.lines[mutation.line]
            for key in mutation.path:
                node = node[key]  # type: ignore[index]
            recs = node[mutation.field]  # type: ignore[index]
            if isinstance(recs, list) and index < len(recs):
                restored.append((mutation.line, index, copy.deepcopy(recs[index])))
        if twin and index is not None:
            mutation = _keep(document, mutation)
        document = document.mutated(mutation)
    return document


def twin_mismatch(
    finding: Document,
    twin: Document,
    lineage: list[dict[str, object]],
    restored: list[tuple[int, int, object]] | None = None,
) -> str | None:
    """Why the twin is not the finding with only its omitted recursors restored, or None.

    With ``restored`` (from the plain ``replay``), each restored entry must also
    still be the recursor its omission removed, not one a later step edited in the
    twin only."""
    pending = list(restored) if restored is not None else None
    if len(finding.lines) != len(twin.lines):
        return f"{len(twin.lines)} lines in the twin, {len(finding.lines)} in the finding"
    removed: dict[int, list[int]] = {}
    for step in lineage:
        index = omitted_index(step)
        if index is not None:
            removed.setdefault(int(step["line"]) - 1, []).append(index)  # type: ignore[arg-type]
    for number, (have, kept) in enumerate(zip(finding.lines, twin.lines)):
        if number not in removed:
            if have != kept:
                return f"line {number + 1} differs"
            continue
        have_block = dict(have.get("inductive") or {})
        kept_block = dict(kept.get("inductive") or {})
        recs = list(kept_block.pop("recs", []))
        alive = list(range(len(recs)))  # twin positions not yet accounted for
        for index in removed[number]:  # in lineage order, as the omissions ran
            if index >= len(alive):
                return f"line {number + 1}: recursor {index} is not in the twin (a later step moved or changed it)"
            position = alive.pop(index)
            if pending is not None:
                match = next((r for r in pending if r[0] == number and r[1] == index), None)
                if match is not None:
                    pending.remove(match)
                    if recs[position] != match[2]:
                        return f"line {number + 1}: the restored recursor {index} was changed by a later step"
        recs = [recs[position] for position in alive]
        if recs != have_block.pop("recs", None):
            return f"line {number + 1}: a later step changed the recursors differently in the twin"
        if have_block != kept_block or {k: v for k, v in have.items() if k != "inductive"} != {
            k: v for k, v in kept.items() if k != "inductive"
        }:
            return f"line {number + 1} differs outside its recursors"
    return None


@dataclass
class Recheck:
    finding: str
    outcome: str  # "twin" (ready to run), "not-replayable" or "not-twinnable"
    reason: str = ""
    twin: Document | None = None
    parent: Document | None = None  # the twin before the last step (for mutation sites)
    metadata: dict[str, object] = field(default_factory=dict)
    statuses: dict[str, str] = field(default_factory=dict)


def _find_seed(stored: Path, seeds: Path | None) -> Path:
    if stored.is_file() or seeds is None or not stored.name:
        return stored
    matches = sorted(path for path in seeds.rglob("*") if path.name == stored.name and path.is_file())
    return matches[0] if len(matches) == 1 else stored


def prepare(case: Path, metadata: object, seeds: Path | None = None) -> Recheck | None:
    """The twin of one stored finding, or None if its lineage omits no recursor.

    ``seeds`` locates a seed by its file name when the stored path no longer
    exists (for example after moving a state directory to another machine).
    """
    name = case.stem
    if not isinstance(metadata, dict):
        return Recheck(name, "not-replayable", "sidecar is not a JSON object")
    if "_error" in metadata:
        return Recheck(name, "not-replayable", f"sidecar unreadable: {metadata['_error']}")
    lineage = metadata.get("lineage")
    if not isinstance(lineage, list) or not any(
        isinstance(step, dict) and is_recursor_omission(step) for step in lineage
    ):
        return None
    seed_path = _find_seed(Path(str(metadata.get("seed") or "")), seeds)
    if not seed_path.is_file():
        return Recheck(name, "not-replayable", f"seed not found: {metadata.get('seed')!r}", metadata=metadata)
    try:
        seed = Document.load(seed_path)
        restored: list[tuple[int, int, object]] = []  # what each omission removed
        finding = replay(seed, lineage, restored=restored)
        if digest_text(finding.render()) != metadata.get("sha256", name):
            return Recheck(name, "not-replayable", "replay does not reproduce the stored document",
                           metadata=metadata)
        twin = replay(seed, lineage, twin=True)
        parent = replay(seed, lineage[:-1], twin=True)
    except (OSError, ValueError, LookupError, TypeError) as failure:
        return Recheck(name, "not-replayable", f"{type(failure).__name__}: {failure}", metadata=metadata)
    mismatch = twin_mismatch(finding, twin, lineage, restored)
    if mismatch is not None:
        return Recheck(name, "not-twinnable", mismatch, metadata=metadata)
    return Recheck(name, "twin", twin=twin, parent=parent, metadata=metadata)


def load_sidecar(case: Path) -> object:
    try:
        return json.loads(case.with_suffix(".json").read_text())
    except (OSError, ValueError) as failure:
        return {"_error": f"{type(failure).__name__}: {failure}"}
