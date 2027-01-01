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

import copy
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
OPERATIONS = {**BINARY, **UNARY, **TESTS}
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
    false: bool = False  # the user states a wrong value: accepting it is wrong whatever the controls say

    @property
    def broken_unknown(self) -> Document:
        return rename(self.broken, self.constant)

    @property
    def honest(self) -> Document:
        return _dense(list(self.records))

    @property
    def honest_unknown(self) -> Document:
        return rename(self.honest, self.constant)


@dataclass(frozen=True)
class Change:
    label: str
    needs: set[int]  # lines the new declaration refers to
    added: list[dict]  # new expressions, placed before it
    line: dict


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
        self.signature = {name: key for key, found in self.by_type.items() for _, name, _ in found}
        self.fresh = 1 + max(line["ie"] for line in self.lines if "ie" in line)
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
    for name, function in OPERATIONS.items():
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
        if constant in OPERATIONS and "def" in prelude.lines[no] and rng.random() < 0.4:
            return self._corner(no, constant)
        # A checker that compares only the constant itself misses a change below it.
        below = [i for i in prelude.slice({no}) if i < no and any(k in prelude.lines[i] for k in ("def", "inductive"))]
        targets = {rng.choice(below) if below and rng.random() < 0.4 else no}
        while below and rng.random() < 0.35:
            targets.add(rng.choice(below))
        changes: dict[int, Change] = {}
        self.fresh = prelude.fresh
        if rng.random() < 0.85:
            for target in sorted(targets):
                change = rng.choice(self._kinds(prelude.lines[target]))(target)
                if change is not None:
                    changes[target] = change
                    self.fresh += len(change.added)
        kept = sorted(prelude.slice({no, user}.union(*(change.needs for change in changes.values()))))
        if len(kept) > LARGE and rng.random() > 0.1:
            return None
        sliced = [prelude.lines[i] for i in kept]
        if any(key in line and constant in wanted for line in sliced for key, wanted in LITERAL_ROOTS.items()):
            return None  # a literal keeps its type's famous name; forgegen covers these
        if changes:
            what = "; ".join(change.label + ("" if target == no else f" in {self._name(target)} below it")
                             for target, change in changes.items())
            broken = _dense([new for i in kept for new in (
                [*changes[i].added, changes[i].line] if i in changes else [prelude.lines[i]])])
        else:
            target = rng.choice(sorted(targets))
            honest, at = _dense(sliced), kept.index(target)
            options = [m for campaign in selected(list(CAMPAIGNS)) for m in campaign.generate(honest) if m.line == at]
            if not options:
                return None
            mutation = rng.choice(options)
            what, broken = f"{mutation.campaign}/{mutation.label}", honest.mutated(mutation)
            if target != no:
                what += f" in {self._name(target)} below it"
        if constant not in _name_strings(list(broken.lines)).values():
            return None  # the change took the name itself away
        return Case(constant, prelude.names[_declared(prelude.lines[user])[0]], what, broken, tuple(sliced))

    def _name(self, no: int) -> str:
        return self.prelude.names[_declared(self.prelude.lines[no])[0]]

    def _kinds(self, line: dict) -> list:
        kinds = [self._other_constant, self._edited_term]
        if "def" in line:
            kinds += [self._other_body, self._edited_term]
        elif "inductive" in line:
            kinds.append(self._swapped_constructors)
        return kinds

    def _corner(self, no: int, constant: str) -> Case | None:
        """The operation is right everywhere except at one point, and a
        theorem states the right value there.  Neither the shape of the
        definition nor a few samples give this away."""
        prelude, rng = self.prelude, self.rng
        names = {name: i for i, name in prelude.names.items()}
        if not {"Nat.beq", "Bool.rec", "Eq", "Eq.refl", "Nat.succ", "Bool.true", "Bool.false"} <= prelude.located.keys():
            return None
        function, arity = OPERATIONS[constant], 1 if constant in UNARY else 2
        # A checker may have to unfold `Nat.beq`, or the operation, one successor at a time.
        size = rng.choice((4, 20) if constant == "Nat.beq" else (4, 20, 300, 2 ** 33, 2 ** 70))
        point = [rng.randrange(size) for _ in range(arity)]
        if arity == 2 and constant in ("Nat.pow", "Nat.shiftLeft"):
            point[1] %= 20
        value = function(*point)
        test = constant in TESTS
        kept = sorted(prelude.slice({no} | {prelude.located[n] for n in ("Nat.beq", "Bool", "Eq", "Nat")}))
        tail: list[dict] = []
        fresh = {"ie": prelude.fresh, "in": 1 + max(prelude.names), "il": 1 + max(line.get("il", 0) for line in prelude.lines)}

        def emit(key: str, line: dict) -> int:
            fresh[key] += 1
            tail.append({key: fresh[key] - 1, **line})
            return fresh[key] - 1

        one, real = emit("il", {"succ": 0}), emit("in", {"str": {"pre": 0, "str": "pestycydReal"}})
        const = lambda name, *us: emit("ie", {"const": {"name": name, "us": list(us)}})  # noqa: E731
        app = lambda fn, *args: fn if not args else app(emit("ie", {"app": {"fn": fn, "arg": args[0]}}), *args[1:])  # noqa: E731
        literal = lambda n: emit("ie", {"natVal": str(n)})  # noqa: E731
        boolean = lambda b: const(names["Bool.true" if b else "Bool.false"])  # noqa: E731
        nat_type, bool_type = const(names["Nat"]), const(names["Bool"])
        result = bool_type if test else nat_type
        variables = [emit("ie", {"bvar": arity - 1 - i}) for i in range(arity)]
        usual = app(const(real), *variables)
        odds = [lambda: literal(value + 1), lambda: literal(0 if value else 7)]
        if size <= 20 and value < 500:
            odds.append(lambda: app(const(names["Nat.succ"]), usual))
        odd = boolean(not value) if test else rng.choice(odds)()
        motive = emit("ie", {"lam": {"name": 0, "type": bool_type, "body": result, "binderInfo": "default"}})
        equal = real if constant == "Nat.beq" else names["Nat.beq"]
        body = odd
        for variable, at in zip(variables, point):
            body = app(const(names["Bool.rec"], one), motive, usual, body, app(const(equal), variable, literal(at)))
        for _ in range(arity):
            body = emit("ie", {"lam": {"name": 0, "type": nat_type, "body": body, "binderInfo": "default"}})
        original = prelude.lines[no]["def"]
        label = emit("in", {"str": {"pre": 0, "str": "pestycydProbe"}})
        forged = {"def": {**original, "value": body}}
        before, tail = tail, []
        right = boolean(value) if test else literal(value)
        goal = app(const(names["Eq"], one), result, app(const(original["name"]), *(literal(at) for at in point)), right)
        proof = app(const(names["Eq.refl"], one), result, right)
        theorem = {"thm": {"name": label, "levelParams": [], "type": goal, "value": proof, "all": [label]}}
        rest = [prelude.lines[i] for i in kept if i != no]
        moved = {"def": {**original, "name": real, "all": [real]}}
        # Whatever needs the operation itself would need the forged one: keep only what comes before both.
        if any(no in prelude.slice({i}) for i in kept if i != no and is_declaration(prelude.lines[i])):
            return None
        return Case(constant, "pestycydProbe", f"wrong only at {', '.join(map(str, point))}",
                    _dense([*rest, *before[:2], moved, *before[2:], forged, *tail, theorem]),
                    (*(prelude.lines[i] for i in kept), *before, *tail, theorem), True)

    def _edited_term(self, no: int) -> Change | None:
        """Two arguments trade places, or a variable becomes its neighbour."""
        prelude, inside = self.prelude, self._inside(no)
        options = []
        for i in inside:
            line = prelude.lines[i]
            inner = prelude.lines[prelude.tables["ie", line["app"]["fn"]]] if "app" in line else {}
            if "app" in inner and inner["app"]["arg"] != line["app"]["arg"]:
                options.append((i, "swap"))
            elif "bvar" in line:
                options.append((i, "variable"))
        if not options:
            return None
        at, kind = self.rng.choice(sorted(options))
        line = prelude.lines[at]
        if kind == "variable":
            index = line["bvar"] + self.rng.choice((-1, 1)) if line["bvar"] else 1
            return self._rewritten(no, inside, {at: [{"bvar": index}]}, f"variable {line['bvar']} becomes {index}", set())
        inner = prelude.lines[prelude.tables["ie", line["app"]["fn"]]]["app"]
        return self._rewritten(no, inside, {at: [
            {"app": {"fn": inner["fn"], "arg": line["app"]["arg"]}}, {"app": {"fn": None, "arg": inner["arg"]}}]},
            "two arguments trade places", set())

    def _inside(self, no: int) -> set[int]:
        inside, pending = set(), [no]
        while pending:
            at = pending.pop()
            if at not in inside:
                inside.add(at)
                pending += [i for i in self.prelude.references[at] if "ie" in self.prelude.lines[i]]
        return inside

    def _rewritten(self, no: int, inside: set[int], new: dict[int, list[dict]], label: str, needs: set[int]) -> Change | None:
        """The declaration with the given expressions replaced, sharing the
        rest.  ``None`` inside a replacement stands for the record before it."""
        moved: dict[int, int] = {}
        added: list[dict] = []
        for i in sorted(inside):
            line = self.prelude.lines[i]
            if i in new:
                for record in new[i]:
                    record = copy.deepcopy(record)
                    if "app" in record and record["app"]["fn"] is None:
                        record["app"]["fn"] = added[-1]["ie"]
                    added.append({"ie": self.fresh + len(added), **record})
                moved[line["ie"]] = added[-1]["ie"]
                continue
            sites = [(path, field) for path, field in expression_reference_sites(line)
                     if (owner := _resolve(line, path)) is not None and owner.get(field) in moved]
            if not sites and i != no:
                continue
            line = copy.deepcopy(line)
            for path, field in sites:
                owner = _resolve(line, path)
                owner[field] = moved[owner[field]]
            if i == no:
                return Change(label, needs, added, line) if sites else None
            moved[line["ie"]] = self.fresh + len(added)
            line["ie"] = self.fresh + len(added)
            added.append(line)
        return None

    def _swapped_constructors(self, no: int) -> Change | None:
        """Two constructors of one type trade names, and so their order."""
        line = self.prelude.lines[no]
        names = [ctor["name"] for ctor in line["inductive"]["ctors"]]
        if len(names) < 2:
            return None
        a, b = self.rng.sample(names, 2)
        trade = {a: b, b: a}
        line = copy.deepcopy(line)
        for type_ in line["inductive"]["types"]:
            type_["ctors"] = [trade.get(n, n) for n in type_["ctors"]]
        for ctor in line["inductive"]["ctors"]:
            ctor["name"] = trade.get(ctor["name"], ctor["name"])
        for rec in line["inductive"]["recs"]:
            for rule in rec["rules"]:
                rule["ctor"] = trade.get(rule["ctor"], rule["ctor"])
        return Change(f"{self.prelude.names[a]} and {self.prelude.names[b]} trade places", set(), [], line)

    def _other_constant(self, no: int) -> Change | None:
        """One constant is replaced by another of the same type everywhere in
        the declaration; a type keeps its recursor in step."""
        prelude, inside = self.prelude, self._inside(no)
        own = set(_declared(prelude.lines[no]))
        used = sorted({prelude.lines[i]["const"]["name"] for i in inside if "const" in prelude.lines[i]} - own)
        options = [(old, where, new) for old in used if old in prelude.signature
                   for where, new, _ in prelude.by_type[prelude.signature[old]] if where < no and new != old]
        if not options:
            return None
        old, where, new = self.rng.choice(options)
        replaced = {i: [{"const": {**prelude.lines[i]["const"], "name": new}}] for i in inside
                    if prelude.lines[i].get("const", {}).get("name") == old}
        return self._rewritten(no, inside, replaced, f"{prelude.names[old]} becomes {prelude.names[new]}", {where})

    def _other_body(self, no: int) -> Change | None:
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
        added = [{"ie": self.fresh, **inner}]
        for binder in reversed(binders if wrapped else []):
            added.append({"ie": self.fresh + len(added), "lam": {**binder, "body": self.fresh + len(added) - 1}})
        return Change(f"body becomes {label}", needs, added, {"def": {**body, "value": added[-1]["ie"]}})
