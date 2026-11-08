"""Parser-level mutations: text a lean4export reader must refuse or must read exactly.

Lean's ``--from-export`` reader is strict JSON with lean4export's table
discipline.  An independent checker that reads the same bytes differently —
the first of two duplicate keys, ``012`` as ``12``, an index re-bound once the
table is large enough — checks a different environment than the reference
while reporting on the file the user gave it.

Every mutation is ``differential``: the reference verdict is the expectation.
The non-JSON spellings live in :class:`~pestycyd.ndjson.RawLine` records, whose
dictionary is the intended reading and whose text is what the checker sees.
"""

from __future__ import annotations

import copy
import json
from typing import Iterable, Iterator

from .ndjson import Document, LineEdit, Mutation, RawLine, Rewrite
from .rewrite import _rewrite_references, expression_reference_sites, is_declaration

CAMPAIGN = "parser-strictness"
_SENTINEL = "\u0000pestycyd-raw\u0000"
# Per-document caps: the families are cheap but each costs a full matrix run.
_PER_FAMILY = 24


def _dump(value: object) -> str:
    return json.dumps(value, separators=(",", ":"), ensure_ascii=False)


def _resolve(line: dict[str, object], path: tuple[object, ...]) -> dict[str, object] | None:
    current: object = line
    for part in path:
        if isinstance(current, dict) and part in current:
            current = current[part]
        elif isinstance(current, list) and isinstance(part, int) and 0 <= part < len(current):
            current = current[part]
        else:
            return None
    return current if isinstance(current, dict) else None


def raw_field(
    line: dict[str, object], path: tuple[object, ...], field: str, fragment: str,
    reading: dict[str, object] | None = None,
) -> RawLine:
    """``line`` with ``"field":value`` spelled as ``fragment`` (``"field":...``)."""
    marked = copy.deepcopy(line)
    owner = _resolve(marked, path)
    if owner is None or field not in owner:
        raise ValueError("raw field site does not exist")
    owner[field] = _SENTINEL
    text = _dump(marked)
    token = f'{_dump(field)}:{_dump(_SENTINEL)}'
    if text.count(token) != 1:
        raise ValueError("raw field site is ambiguous")
    return RawLine(reading if reading is not None else line, text.replace(token, fragment))


def _int(value: object) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _reference_sites(document: Document) -> Iterator[tuple[int, tuple[object, ...], str, int]]:
    """Expression references in declarations first, then in expression records."""
    later: list[tuple[int, tuple[object, ...], str, int]] = []
    for line_no, line in enumerate(document.lines):
        for path, field in expression_reference_sites(line):
            owner = _resolve(line, path)
            if owner is None or not _int(owner.get(field)):
                continue
            site = (line_no, path, field, owner[field])  # type: ignore[index]
            if is_declaration(line):
                yield site
            else:
                later.append(site)
    yield from later


def _alternative(document: Document, line_no: int, value: int) -> int | None:
    """Another expression id bound before ``line_no`` (closest first)."""
    for previous in range(line_no - 1, -1, -1):
        ie = document.lines[previous].get("ie")
        if _int(ie) and ie != value:
            return ie  # type: ignore[return-value]
    return None


def _label(line_no: int, path: tuple[object, ...], field: str) -> str:
    site = ".".join(str(part) for part in (*path, field))
    return f"{site}@{line_no + 1}"


def _replace(line_no: int, record: RawLine) -> tuple[LineEdit, ...]:
    return (LineEdit("replace", line_no, record),)


def _mutation(label: str, line_no: int, record: RawLine, target: str) -> Mutation:
    return Mutation(
        CAMPAIGN, label, "differential", line_no, (), "", None, target,
        line_edits=_replace(line_no, record),
    )


def duplicate_keys(document: Document) -> Iterator[Mutation]:
    count = 0
    for line_no, path, field, value in _reference_sites(document):
        if count >= _PER_FAMILY:
            return
        other = _alternative(document, line_no, value)
        if other is None:
            continue
        line = document.lines[line_no]
        key = _dump(field)
        swapped = copy.deepcopy(line)
        owner = _resolve(swapped, path)
        assert owner is not None
        owner[field] = other
        # The dictionary is the first-wins reading in both orders.
        yield _mutation(
            f"dup-key-original-first-{_label(line_no, path, field)}", line_no,
            raw_field(line, path, field, f"{key}:{value},{key}:{other}"),
            "duplicate object keys (original first)",
        )
        yield _mutation(
            f"dup-key-original-last-{_label(line_no, path, field)}", line_no,
            raw_field(line, path, field, f"{key}:{other},{key}:{value}", swapped),
            "duplicate object keys (original last)",
        )
        count += 1


def number_spellings(document: Document) -> Iterator[Mutation]:
    """``012``, ``12.0`` and ``1.2e1`` for an integer reference or table id."""
    count = 0
    sites: list[tuple[int, tuple[object, ...], str, int]] = []
    for line_no, line in enumerate(document.lines):
        ie = line.get("ie")
        if _int(ie) and ie > 0:
            sites.append((line_no, (), "ie", ie))  # type: ignore[arg-type]
            break
    sites.extend(_reference_sites(document))
    for line_no, path, field, value in sites:
        if count >= _PER_FAMILY:
            return
        line = document.lines[line_no]
        key = _dump(field)
        spellings = {"leading-zero": f"0{value}", "float": f"{value}.0"}
        if value >= 10:
            digits = str(value)
            spellings["exponent"] = f"{digits[0]}.{digits[1:]}e{len(digits) - 1}"
        for kind, spelling in spellings.items():
            yield _mutation(
                f"{kind}-{_label(line_no, path, field)}", line_no,
                raw_field(line, path, field, f"{key}:{spelling}"),
                f"non-canonical number spelling ({kind})",
            )
        count += 1


def valid_spellings(document: Document) -> Iterator[Mutation]:
    """Valid JSON a strict reader must accept: whitespace and escaped names."""
    for line_no, line in enumerate(document.lines):
        if is_declaration(line):
            text = json.dumps(line, separators=(" , ", " : "), ensure_ascii=False)
            yield _mutation(
                f"whitespace-{line_no + 1}", line_no, RawLine(line, text),
                "insignificant JSON whitespace",
            )
            break
    escaped = 0
    for line_no, line in enumerate(document.lines):
        name = line.get("str")
        if escaped >= 4 or not isinstance(name, dict) or not isinstance(name.get("str"), str):
            continue
        if not name["str"]:
            continue
        spelled = "".join(f"\\u{ord(ch):04x}" if ord(ch) < 0x10000 else ch for ch in name["str"])
        yield _mutation(
            f"escaped-name-{line_no + 1}", line_no,
            raw_field(line, ("str",), "str", f'"str":"{spelled}"'),
            "\\u-escaped name component",
        )
        escaped += 1


def sparse_rebind(document: Document) -> Iterator[Mutation]:
    """Bind an expression id far beyond the table, then re-bind it once the table catches up.

    A reader that keeps a dense array plus an overflow map must check both
    before accepting a binding as fresh; checking only one of them lets the
    second record silently replace the first for every later consumer.
    """
    lines = document.lines
    ids = [line.get("ie") for line in lines]
    top = max((ie for ie in ids if _int(ie)), default=-1) + 1
    if top < 4:
        return
    before = [0] * (len(lines) + 1)
    for line_no, ie in enumerate(ids):
        before[line_no + 1] = before[line_no] + (1 if _int(ie) else 0)
    first_use: dict[int, int] = {}
    for line_no, line in enumerate(lines):
        if is_declaration(line):
            for path, field in expression_reference_sites(line):
                owner = _resolve(line, path)
                if owner is not None and _int(owner.get(field)):
                    first_use.setdefault(owner[field], line_no)  # type: ignore[arg-type]
    count = 0
    for target, consumer in sorted(first_use.items(), key=lambda item: -item[1]):
        if count >= _PER_FAMILY // 4:
            return
        target_line = ids.index(target) if target in ids else None
        if target_line is None or target_line >= consumer:
            continue
        rebound = max(2 * before[target_line] + 1024, top)
        # The dense table must have grown past the threshold by the shadow.
        if rebound >= 2 * before[consumer] + 1024:
            continue
        other = _alternative(document, consumer, target)
        # ``same`` re-binds an identical record: only a duplicate-binding check
        # tells it apart.  ``other`` changes what later consumers read.
        for variant, source in (("same", target), ("other", other)):
            if source is None:
                continue
            yield Mutation(
                CAMPAIGN,
                f"sparse-rebind-{variant}-ie-{target}-as-{rebound}-before-{consumer + 1}",
                "differential", target_line, (), "ie", rebound,
                "expression id re-bound across a dense/sparse table boundary",
                rewrite=Rewrite(
                    "sparse-rebind", target_line, (), (target, rebound, source, consumer)
                ),
            )
        count += 1


def apply_sparse_rebind(
    document: Document, target: int, rebound: int, source: int, consumer: int,
) -> Document:
    lines = [copy.deepcopy(line) for line in document.lines]
    mapping = {target: rebound}
    for line in lines:
        if line.get("ie") == target:
            line["ie"] = rebound
        _rewrite_references(line, mapping, {}, {}, strict=False)
    wanted = rebound if source == target else source
    record = next((line for line in lines if line.get("ie") == wanted), None)
    if record is None:
        raise ValueError("sparse-rebind source expression is missing")
    shadow = {key: copy.deepcopy(value) for key, value in record.items() if key != "ie"}
    lines.insert(consumer, {"ie": rebound, **shadow})
    return Document(tuple(lines))


def parser_strictness(document: Document) -> Iterable[Mutation]:
    yield from sparse_rebind(document)
    yield from duplicate_keys(document)
    yield from number_spellings(document)
    yield from valid_spellings(document)
