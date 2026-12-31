from __future__ import annotations

import copy
import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Iterator, Literal


Oracle = Literal["guaranteed-reject", "guaranteed-accept", "differential"]


def _tree_copy(value: object) -> object:
    """A copy of a JSON value that shares no objects, with itself or the source.

    ``copy.deepcopy`` keeps repeated references repeated: a mutation value such
    as ``[rules[0], *rules]`` would put one dict into the child twice.  Code that
    rewrites a document in place (renumbering) then visits that dict twice and
    maps its references twice.  A document read from disk is always a tree, so
    every mutated document should be one as well.
    """
    return json.loads(json.dumps(value))


def format_version(document: "Document") -> tuple[int, ...]:
    """The export format a document declares, ``(0,)`` if it declares none."""
    for line in document.lines[:1]:
        meta = line.get("meta")
        if isinstance(meta, dict):
            text = str(meta.get("format", {}).get("version", "0"))
            return tuple(int(part) for part in re.findall(r"\d+", text)[:3]) or (0,)
    return (0,)


def _tuple(value: object) -> tuple[object, ...]:
    """A JSON list back as the (nested) tuple it was stored from."""
    if isinstance(value, list):
        return tuple(_tuple(item) if isinstance(item, list) else item for item in value)
    return tuple(value)  # type: ignore[arg-type]


@dataclass(frozen=True)
class Edit:
    line: int
    path: tuple[object, ...]
    field: str
    value: object
    delete: bool = False

    def json(self) -> dict[str, object]:
        return {
            "line": self.line + 1,
            "path": list(self.path),
            "field": self.field,
            "value": self.value,
            "delete": self.delete,
        }

    @classmethod
    def from_json(cls, value: dict[str, object]) -> "Edit":
        return cls(
            int(value["line"]) - 1,  # type: ignore[arg-type]
            _tuple(value["path"]),
            str(value["field"]),
            value["value"],
            bool(value.get("delete", False)),
        )


@dataclass(frozen=True)
class LineEdit:
    kind: Literal["insert", "delete", "replace"]
    line: int
    value: dict[str, object] | None = None

    def json(self) -> dict[str, object]:
        return {
            "kind": self.kind,
            "line": self.line + 1,
            "value": self.value,
        }

    @classmethod
    def from_json(cls, value: dict[str, object]) -> "LineEdit":
        return cls(value["kind"], int(value["line"]) - 1, value.get("value"))  # type: ignore[arg-type]


@dataclass(frozen=True)
class Rewrite:
    """A declarative, document-level transform applied instead of field edits."""

    kind: str
    line: int
    path: tuple[object, ...] = ()
    params: tuple[object, ...] = ()

    def json(self) -> dict[str, object]:
        return {
            "kind": self.kind,
            "line": self.line + 1,
            "path": list(self.path),
            "params": list(self.params),
        }

    @classmethod
    def from_json(cls, value: dict[str, object]) -> "Rewrite":
        return cls(
            str(value["kind"]),
            int(value["line"]) - 1,  # type: ignore[arg-type]
            _tuple(value.get("path", [])),
            _tuple(value.get("params", [])),
        )


@dataclass(frozen=True)
class Mutation:
    campaign: str
    label: str
    oracle: Oracle
    line: int
    path: tuple[object, ...]
    field: str
    value: object
    target: str
    end_line: int | None = None
    edits: tuple[Edit, ...] = ()
    delete: bool = False
    line_edits: tuple[LineEdit, ...] = ()
    rewrite: Rewrite | None = None

    def json(self) -> dict[str, object]:
        return {
            "campaign": self.campaign,
            "label": self.label,
            "oracle": self.oracle,
            "line": self.line + 1,
            "path": list(self.path),
            "field": self.field,
            "value": self.value,
            "target": self.target,
            "end_line": None if self.end_line is None else self.end_line + 1,
            "edits": [edit.json() for edit in self.edits],
            "delete": self.delete,
            "line_edits": [edit.json() for edit in self.line_edits],
            "rewrite": None if self.rewrite is None else self.rewrite.json(),
        }

    @classmethod
    def from_json(cls, value: dict[str, object]) -> "Mutation":
        """The inverse of ``json``: a mutation as stored in a finding's lineage."""
        end_line = value.get("end_line")
        rewrite = value.get("rewrite")
        return cls(
            str(value["campaign"]),
            str(value["label"]),
            value["oracle"],  # type: ignore[arg-type]
            int(value["line"]) - 1,  # type: ignore[arg-type]
            _tuple(value["path"]),
            str(value["field"]),
            value["value"],
            str(value["target"]),
            None if end_line is None else int(end_line) - 1,  # type: ignore[arg-type]
            tuple(Edit.from_json(edit) for edit in value.get("edits", [])),  # type: ignore[union-attr]
            bool(value.get("delete", False)),
            tuple(LineEdit.from_json(edit) for edit in value.get("line_edits", [])),  # type: ignore[union-attr]
            None if rewrite is None else Rewrite.from_json(rewrite),  # type: ignore[arg-type]
        )


def _dump(line: dict[str, object]) -> str:
    return json.dumps(line, separators=(",", ":"), ensure_ascii=False)


class RawLine(dict):  # type: ignore[type-arg]
    """A record whose bytes are not the canonical JSON of its contents.

    Parser-level campaigns write text a strict JSON reader refuses or reads
    differently (duplicate keys, leading zeros, ``1.0`` for ``1``).  The
    dictionary is the intended reading, which the rest of Pestycyd works on;
    ``text`` is emitted verbatim as long as nothing edited the dictionary
    since — an edited record falls back to canonical JSON.
    """

    def __init__(self, value: dict[str, object], text: str) -> None:
        super().__init__(value)
        self.text = text
        self.snapshot = _dump(value)

    def render(self) -> str:
        return self.text if _dump(self) == self.snapshot else _dump(self)


def _first_wins(pairs: list[tuple[str, object]]) -> dict[str, object]:
    value: dict[str, object] = {}
    for key, item in pairs:
        value.setdefault(key, item)
    return value


_LEADING_ZERO = re.compile(r'(?<=[:\[,])(-?)0+(\d)')


def parse_line(raw: str) -> dict[str, object]:
    """Parse one record, keeping non-canonical text as a :class:`RawLine`."""
    lenient = False

    def hook(pairs: list[tuple[str, object]]) -> dict[str, object]:
        nonlocal lenient
        if len({key for key, _ in pairs}) != len(pairs):
            lenient = True
        return _first_wins(pairs)

    def number(text: str) -> object:
        # ``12.0`` / ``1.2e1`` spell an integer table reference.
        nonlocal lenient
        value = float(text)
        if value.is_integer():
            lenient = True
            return int(value)
        return value

    def decode(text: str) -> object:
        return json.loads(text, object_pairs_hook=hook, parse_float=number)

    try:
        value = decode(raw)
    except json.JSONDecodeError:
        # Leading zeros are the one non-JSON spelling parser campaigns emit.
        value = decode(_LEADING_ZERO.sub(r"\1\2", raw))
        lenient = True
    if not isinstance(value, dict):
        raise ValueError("line is not a JSON object")
    text = raw.strip()
    # Keep the exact bytes of any record that is not canonical JSON, so a
    # stored case re-runs byte for byte.
    return RawLine(value, text) if lenient or _dump(value) != text else value


@dataclass(frozen=True)
class Document:
    lines: tuple[dict[str, object], ...]

    @classmethod
    def load(cls, path: Path) -> "Document":
        values: list[dict[str, object]] = []
        for number, raw in enumerate(path.read_text().splitlines(), 1):
            if not raw.strip():
                continue
            try:
                values.append(parse_line(raw))
            except ValueError as error:
                raise ValueError(f"{path}:{number}: {error}") from error
        return cls(tuple(values))

    def render(self) -> str:
        return "".join(
            (line.render() if isinstance(line, RawLine) else _dump(line)) + "\n"
            for line in self.lines
        )

    def final_goal_lines(self) -> frozenset[int]:
        """Return the final theorem and expression lines defining its type."""
        expressions = {
            ie: (line_no, line)
            for line_no, line in enumerate(self.lines)
            if isinstance((ie := line.get("ie")), int)
        }
        theorem_line: int | None = None
        root: int | None = None
        for line_no in range(len(self.lines) - 1, -1, -1):
            theorem = self.lines[line_no].get("thm")
            if isinstance(theorem, dict) and isinstance(theorem.get("type"), int):
                theorem_line = line_no
                root = theorem["type"]
                break
        if theorem_line is None or root is None:
            return frozenset()

        protected = {theorem_line}
        pending = [root]
        seen: set[int] = set()
        while pending:
            ie = pending.pop()
            if ie in seen or ie not in expressions:
                continue
            seen.add(ie)
            line_no, line = expressions[ie]
            protected.add(line_no)
            references: list[object] = []
            app = line.get("app")
            if isinstance(app, dict):
                references.extend((app.get("fn"), app.get("arg")))
            for binder in ("lam", "forallE"):
                obj = line.get(binder)
                if isinstance(obj, dict):
                    references.extend((obj.get("type"), obj.get("body")))
            let_expr = line.get("letE")
            if isinstance(let_expr, dict):
                references.extend(
                    (let_expr.get("type"), let_expr.get("value"), let_expr.get("body"))
                )
            proj = line.get("proj")
            if isinstance(proj, dict):
                references.append(proj.get("struct"))
            pending.extend(value for value in references if isinstance(value, int))
        return frozenset(protected)

    def mutated(self, mutation: Mutation) -> "Document":
        if mutation.rewrite is not None:
            from .transforms import apply_rewrite

            return apply_rewrite(self, mutation.rewrite)
        end = len(self.lines) if mutation.end_line is None else mutation.end_line + 1
        changed = copy.deepcopy(list(self.lines[:end]))
        edits = (
            Edit(
                mutation.line,
                mutation.path,
                mutation.field,
                mutation.value,
                delete=mutation.delete,
            ),
            *mutation.edits,
        )
        for edit in edits:
            if edit.line >= end:
                raise ValueError("mutation edit lies beyond its truncated document")
            current: object = changed[edit.line]
            for part in edit.path:
                current = current[part]  # type: ignore[index]
            if not isinstance(current, dict):
                raise ValueError("mutation path does not name an object")
            if edit.delete:
                if edit.field not in current:
                    raise ValueError("mutation deletes a missing field")
                del current[edit.field]
            else:
                current[edit.field] = _tree_copy(edit.value)
        for edit in sorted(mutation.line_edits, key=lambda item: item.line, reverse=True):
            if edit.kind == "insert":
                if edit.value is None or not 0 <= edit.line <= len(changed):
                    raise ValueError("invalid line insertion")
                changed.insert(edit.line, _tree_copy(edit.value))
            elif edit.kind == "delete":
                if not 0 <= edit.line < len(changed):
                    raise ValueError("invalid line deletion")
                del changed[edit.line]
            elif edit.kind == "replace":
                if edit.value is None or not 0 <= edit.line < len(changed):
                    raise ValueError("invalid line replacement")
                changed[edit.line] = _tree_copy(edit.value)
            else:  # pragma: no cover - Literal keeps callers honest
                raise ValueError(f"unknown line edit: {edit.kind}")
        result = Document(tuple(changed))
        if mutation.campaign in DUPLICATING_CAMPAIGNS:
            return result
        # An edit can make a record equal to another (``succ 2`` turned into
        # an existing ``succ 0``).  Nanoda-family checkers refuse a repeated
        # record outright, hiding their verdict on the edit itself.
        from .rewrite import share

        return share(result) or result


# Campaigns whose mutations are meant to repeat a record or a declaration.
DUPLICATING_CAMPAIGNS = frozenset(
    {"intern-table-shadowing", "expression-unsharing", "declaration-replay", "declaration-shadow-copy",
     "parser-strictness"}
)


def files(paths: list[str]) -> list[Path]:
    found: set[Path] = set()
    for raw in paths:
        path = Path(raw)
        if not path.exists():
            raise ValueError(f"input path does not exist: {path}")
        if path.is_dir():
            found.update(item.resolve() for item in path.rglob("*.ndjson"))
        elif path.suffix == ".ndjson":
            found.add(path.resolve())
        else:
            raise ValueError(f"input is neither an NDJSON file nor a directory: {path}")
    return sorted(found)


def walk_objects(value: object, path: tuple[object, ...] = ()) -> Iterator[tuple[tuple[object, ...], dict[str, object]]]:
    if isinstance(value, dict):
        yield path, value
        for key, child in value.items():
            yield from walk_objects(child, (*path, key))
    elif isinstance(value, list):
        for index, child in enumerate(value):
            yield from walk_objects(child, (*path, index))

