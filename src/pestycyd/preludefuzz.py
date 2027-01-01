"""Fuzz every constant of a prelude for trust that rests on its name.

One constant ``c`` of a real export is given a wrong body or wrong metadata;
what it needs and one declaration that uses it are kept.  The judge is the
checker itself: the same broken file is checked again with ``c`` under a name
nobody knows.  A name carries no meaning for a checker that verifies the
prelude, so if the broken file passes under the famous name and fails under
the unknown one, the checker believed the name.  The unbroken file must pass
both ways, or the case says nothing.
"""

from __future__ import annotations

import random
from collections import defaultdict
from collections.abc import Iterator
from dataclasses import dataclass

from .campaigns import selected
from .forgegen import BINARY, TESTS, UNARY
from .ndjson import Document
from .rewrite import (
    TRUSTED_PRELUDE,
    _declared, _name_strings, _renumber, _resolve, declares_table_id, expression_reference_sites, is_declaration,
    level_reference_sites, name_reference_sites,
)

UNKNOWN = "pestycydUnknown"
LARGE = 1500  # records; larger slices are slow to check, so only one in ten is kept
LITERAL_ROOTS = {"natVal": ("Nat",), "strVal": ("String", "Char", "List", "Nat"), "byteArrayVal": ("ByteArray", "Array", "UInt8")}
CAMPAIGNS = ("inductive-structure", "declaration-structure", "constant-retarget", "universe-structure")


@dataclass(frozen=True)
class Case:
    constant: str
    user: str
    change: str
    broken: Document
    records: tuple[dict, ...]  # the unbroken slice, renumbered only when asked for

    @property
    def broken_unknown(self) -> Document:
        return rename(self.broken, self.constant)

    @property
    def honest(self) -> Document:
        return _dense(list(self.records))

    @property
    def honest_unknown(self) -> Document:
        return rename(self.honest, self.constant)


class Prelude:
    def __init__(self, document: Document) -> None:
        self.lines = [*document.lines, *_probes(list(document.lines))]
        self.names = _name_strings(self.lines)
        self.tables = {key: no for no, line in enumerate(self.lines) if (key := declares_table_id(line)) is not None}
        self.owner: dict[int, int] = {}  # name id -> line of its declaration
        for no, line in enumerate(self.lines):
            for name in _declared(line):
                self.owner.setdefault(name, no)
        self.located = {self.names[i]: no for i, no in self.owner.items()}
        self.references = [self._references(line) for line in self.lines]
        self.users: dict[int, set[int]] = defaultdict(set)
        for no, line in enumerate(self.lines):
            if is_declaration(line):
                for used in self._direct(no):
                    if used != no:
                        self.users[used].add(no)
        self.by_type: dict[tuple, list[tuple[int, int, int]]] = defaultdict(list)  # (type, params) -> constants
        for no, line in enumerate(self.lines):
            for item in _items(line):
                self.by_type[item["type"], tuple(item["levelParams"])].append((no, item["name"], item["type"]))
        self.quotients = [no for no, line in enumerate(self.lines) if "quot" in line]
        self.params = {line["param"]: line["il"] for line in self.lines if "param" in line}

    def _references(self, line: dict) -> list[int]:
        found = []
        for key, sites in (("ie", expression_reference_sites), ("in", name_reference_sites), ("il", level_reference_sites)):
            for path, field in sites(line):
                owner = _resolve(line, path)
                value = owner.get(field) if owner is not None else None
                value = value.get("pre") if key == "in" and isinstance(value, dict) else value
                found += [self.tables[key, i] for i in (value if isinstance(value, list) else [value])
                          if isinstance(i, int) and (key, i) in self.tables]
        quot = line.get("quot")
        if quot:
            found += [self.tables["in", i] for i in (quot["name"], *quot["levelParams"])] + [self.tables["ie", quot["type"]]]
        return found

    def _constants(self, no: int) -> list[int]:
        """Declarations an expression line names directly (also through literals)."""
        line = self.lines[no]
        name = (line.get("const") or {}).get("name", (line.get("proj") or {}).get("typeName"))
        return [self.owner[name]] if name in self.owner else []

    def _direct(self, no: int) -> set[int]:
        seen, pending, found = set(), [no], set()
        while pending:
            at = pending.pop()
            if at not in seen:
                seen.add(at)
                found.update(self._constants(at))
                pending += self.references[at]
        return found

    def slice(self, roots: set[int]) -> set[int]:
        seen: set[int] = set()
        pending = [0, *roots]
        literal = self.located
        while pending:
            at = pending.pop()
            if at in seen:
                continue
            seen.add(at)
            pending += self.references[at] + self._constants(at)
            line = self.lines[at]
            if "quot" in line:
                pending += self.quotients + [literal[n] for n in ("Eq",) if n in literal]
            for key, wanted in LITERAL_ROOTS.items():
                if key in line:
                    pending += [literal[n] for n in wanted if n in literal]
                    if key == "strVal":
                        pending += [literal[n] for n in ("Char.ofNat", "String.ofList", "String.mk") if n in literal]
        return seen


def _items(line: dict) -> Iterator[dict]:
    for kind in ("axiom", "def", "thm", "opaque"):
        if kind in line:
            yield line[kind]
    block = line.get("inductive")
    if block:
        yield from block["types"]
        yield from block["ctors"]


def _probes(lines: list[dict]) -> list[dict]:
    """``op 3 5 = v := rfl`` for the operations kernels compute by name."""
    names = {name: i for i, name in _name_strings(lines).items()}
    added: list[dict] = []
    counts = {key: 1 + max((line[key] for line in lines if key in line), default=0) for key in ("in", "ie", "il")}

    def emit(key: str, value: dict) -> int:
        counts[key] += 1
        added.append({key: counts[key] - 1, **value})
        return counts[key] - 1

    if not {"Eq", "Eq.refl", "Nat"} <= names.keys():
        return []
    one = emit("il", {"succ": 0})
    const = lambda name, *us: emit("ie", {"const": {"name": names[name], "us": list(us)}})  # noqa: E731
    app = lambda fn, *args: fn if not args else app(emit("ie", {"app": {"fn": fn, "arg": args[0]}}), *args[1:])  # noqa: E731
    for name, function in {**BINARY, **UNARY, **TESTS}.items():
        if name not in names:
            continue
        for index, args in enumerate(((7,), (12,)) if name in UNARY else ((7, 2), (5, 5), (2, 9))):
            value = function(*args)
            type_ = const("Bool" if name in TESTS else "Nat")
            result = const(f"Bool.{str(value).lower()}") if name in TESTS else emit("ie", {"natVal": str(value)})
            left = app(const(name), *(emit("ie", {"natVal": str(a)}) for a in args))
            label = emit("in", {"str": {"pre": names[name], "str": f"probe{index}"}})
            goal, proof = app(const("Eq", one), type_, left, result), app(const("Eq.refl", one), type_, result)
            added.append({"thm": {"name": label, "levelParams": [], "type": goal, "value": proof, "all": [label]}})
    return added


def _dense(records: list[dict]) -> Document:
    lines = _renumber(records)
    if lines is None:
        raise ValueError("duplicate table identifiers in the prelude export")
    return Document(tuple(lines))


def rename(document: Document, old: str) -> Document:
    """Give ``old``, and every name under it, a prefix no checker knows."""
    lines = list(document.lines)
    names = _name_strings(lines)
    for no, line in enumerate(lines):
        if "in" in line and names[line["in"]] == old:
            key = "str" if "str" in line else "num"
            lines[no] = {"in": line["in"], "str": {"pre": line[key]["pre"], "str": UNKNOWN}}
            return Document(tuple(lines))
    raise ValueError(f"{old} is not a name of this document")


class Fuzzer:
    def __init__(self, document: Document, seed: int) -> None:
        self.prelude, self.rng = Prelude(document), random.Random(seed)
        # One entry per constant a kernel could know: definitions, theorems, types and constructors.
        self.constants = [(no, item["name"]) for no, line in enumerate(self.prelude.lines) for item in _items(line)
                          if ".probe" not in self.prelude.names[item["name"]]]

    def cases(self, count: int) -> Iterator[Case]:
        """Constants take turns in random order, so every one is reached.
        Every second turn goes to a constant some kernel is known to treat by name."""
        known = [c for c in self.constants if self.prelude.names[c[1]] in TRUSTED_PRELUDE]
        pools = [pool for pool in (self.constants, known) if pool]
        turns: list[list] = [[] for _ in pools]
        made = turn = 0
        while made < count:
            turn = (turn + 1) % len(pools)
            if not turns[turn]:
                turns[turn] = self.rng.sample(pools[turn], len(pools[turn]))
            case = self.case(*turns[turn].pop())
            if case is not None:
                made += 1
                yield case

    def case(self, no: int, name: int) -> Case | None:
        prelude, rng = self.prelude, self.rng
        users = sorted(prelude.users[no])
        probes = [u for u in users if ".probe" in prelude.names[_declared(prelude.lines[u])[0]]]
        user = rng.choice(probes if probes and rng.random() < 0.5 else users) if users else no
        constant = prelude.names[name]
        donor = self._other_body(no) if "def" in prelude.lines[no] and rng.random() < 0.7 else None
        roots = {no, user} | (donor[1] if donor else set())
        kept = sorted(prelude.slice(roots))
        sliced = [prelude.lines[i] for i in kept]
        if any(key in line and constant.split(".")[0] == constant and constant in wanted
               for line in sliced for key, wanted in LITERAL_ROOTS.items()):
            return None  # a literal keeps its type's famous name; forgegen covers these
        if len(kept) > LARGE and rng.random() > 0.1:
            return None
        if donor:
            change, _, build = donor
            at = kept.index(no)
            fresh = 1 + max(line["ie"] for line in sliced if "ie" in line)
            added, value = build(fresh)
            changed = {"def": {**sliced[at]["def"], "value": value}}
            broken = _dense([*sliced[:at], *added, changed, *sliced[at + 1:]])
        else:
            honest = _dense(sliced)
            own = kept.index(no)
            options = [m for campaign in selected(list(CAMPAIGNS)) for m in campaign.generate(honest) if m.line == own]
            if not options:
                return None
            mutation = rng.choice(options)
            change, broken = f"{mutation.campaign}/{mutation.label}", honest.mutated(mutation)
        return Case(constant, prelude.names[_declared(prelude.lines[user])[0]], change, broken, tuple(sliced))

    def _other_body(self, no: int):
        """Another closed value of the same type: a different constant of that
        type, one of the arguments, or a constant of the result type."""
        prelude = self.prelude
        body = prelude.lines[no]["def"]
        levels = tuple(body["levelParams"])
        us = [prelude.params[u] for u in levels]
        binders, at = [], body["type"]
        while "forallE" in (line := prelude.lines[prelude.tables["ie", at]]):
            binders.append(line["forallE"])
            at = line["forallE"]["body"]

        def wrap(inner: dict):
            def build(fresh: int):
                added = [{"ie": fresh, **inner}]
                for binder in reversed(binders if wrapped else []):
                    added.append({"ie": fresh + len(added), "lam": {**binder, "body": fresh + len(added) - 1}})
                return added, added[-1]["ie"]
            return build

        options = []
        for wrapped_choice, type_ in ((False, body["type"]), (True, at)):
            for where, name, _ in prelude.by_type[type_, levels]:
                if where < no:
                    options.append((wrapped_choice, prelude.names[name], {where}, {"const": {"name": name, "us": us}}))
        for index, binder in enumerate(binders):
            if binder["type"] == at and "bvar" not in prelude.lines[prelude.tables["ie", at]]:
                options.append((True, f"argument {index}", set(), {"bvar": len(binders) - 1 - index}))
        if not options:
            return None
        wrapped, label, needs, inner = self.rng.choice(options)
        return f"body becomes {label}", needs, wrap(inner)
