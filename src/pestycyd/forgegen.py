"""Proofs of ``False`` that work only for a checker trusting a name.

A kernel gives some constants a meaning of its own: it computes ``Nat.add`` on
literals, types ``"a"`` as ``String``, erases ``outParam``.  That is sound only
when the constant is what the name promises.  Each file here declares such a
constant with *another* meaning and then proves ``False`` from the difference,
without axioms.  ``False`` is the plain empty proposition, so no checker may
accept any file: the verdict needs no reference kernel and no Lean.

Lean's own kernel assumes the official prelude, so for it an accept is a stated
policy and not a bug.  The files are for checkers that promise to check the
prelude themselves.

Each file has a *control*: the same declarations under untrusted names,
without the last theorem.  It is ordinary valid Lean, and a checker that
refuses it would refuse the forgery for the wrong reason.
"""

from __future__ import annotations

import json
import math
import random
from dataclasses import dataclass
from typing import Callable

Level = object  # an int, ("param", name) or ("succ", level)
Term = tuple
U = ("param", "u")
Built = tuple[str, "str | None", Callable[["Export"], None]]  # label, forged constant, the false theorem


@dataclass(frozen=True)
class Forgery:
    name: str
    forged: str
    control: str


# ---- terms; binders take Python functions, so no de Bruijn index is written by hand
def sort(level: Level) -> Term:
    return ("sort", level)


PROP, TYPE = sort(0), sort(1)


def const(name: str, *levels: Level) -> Term:
    return ("const", name, levels)


def app(fn: Term, *args: Term) -> Term:
    for arg in args:
        fn = ("app", fn, arg)
    return fn


_fresh = 0


def _bind(kind: str, name: str, type_: Term, body: Callable[[Term], Term]) -> Term:
    global _fresh
    _fresh += 1
    free = _fresh
    return (kind, name, type_, _abstract(body(("free", free)), free, 0))


def _abstract(term: Term, free: int, depth: int) -> Term:
    tag = term[0]
    if tag == "free":
        return ("bvar", depth) if term[1] == free else term
    if tag == "app":
        return ("app", _abstract(term[1], free, depth), _abstract(term[2], free, depth))
    if tag in ("lam", "forallE"):
        return (tag, term[1], _abstract(term[2], free, depth), _abstract(term[3], free, depth + 1))
    if tag == "proj":
        return ("proj", term[1], term[2], _abstract(term[3], free, depth))
    return term


def lam(name: str, type_: Term, body: Callable[[Term], Term]) -> Term:
    return _bind("lam", name, type_, body)


def pi(name: str, type_: Term, body: Callable[[Term], Term]) -> Term:
    return _bind("forallE", name, type_, body)


def arrow(domain: Term, codomain: Term) -> Term:
    return pi("a", domain, lambda _: codomain)


def telescope(bind: Callable, binders: list[tuple[str, Callable]], body: Callable[[list[Term]], Term]) -> Term:
    """Bind in order; each type is a function of the variables before it."""

    def go(variables: list[Term]) -> Term:
        if len(variables) == len(binders):
            return body(variables)
        name, type_ = binders[len(variables)]
        return bind(name, type_(variables), lambda x: go([*variables, x]))

    return go([])


class Export:
    """An NDJSON export, with every name, level and expression shared."""

    def __init__(self, rename: dict[str, str] | None = None) -> None:
        self.rename = rename or {}
        self.lines: list[dict[str, object]] = [{"meta": {
            "exporter": {"name": "lean4export", "version": "3.2.0"}, "format": {"version": "3.2.0"},
            "lean": {"githash": "4b0b4e960f459d46bcc702df65fcda065cba602f", "version": "4.38.0-rc1"},
        }}]
        self.names: dict[str, int] = {"": 0}
        self.levels: dict[object, int] = {0: 0}
        self.terms: dict[Term, int] = {}

    def name(self, name: str) -> int:
        name = self.rename.get(name, name)
        if name not in self.names:
            prefix, _, last = name.rpartition(".")
            pre = self.name(prefix)
            self.names[name] = len(self.names)
            self.lines.append({"in": self.names[name], "str": {"pre": pre, "str": last}})
        return self.names[name]

    def level(self, level: Level) -> int:
        if level not in self.levels:
            if isinstance(level, int):
                line = {"succ": self.level(level - 1)}
            elif level[0] == "succ":  # type: ignore[index]
                line = {"succ": self.level(level[1])}  # type: ignore[index]
            elif level[0] == "max":  # type: ignore[index]
                line = {"max": [self.level(level[1]), self.level(level[2])]}  # type: ignore[index]
            else:
                line = {"param": self.name(level[1])}  # type: ignore[index]
            self.levels[level] = len(self.levels)
            self.lines.append({"il": self.levels[level], **line})
        return self.levels[level]

    def term(self, term: Term) -> int:
        if term not in self.terms:
            tag = term[0]
            line: dict[str, object]
            if tag == "sort":
                line = {"sort": self.level(term[1])}
            elif tag == "const":
                line = {"const": {"name": self.name(term[1]), "us": [self.level(u) for u in term[2]]}}
            elif tag == "app":
                line = {"app": {"fn": self.term(term[1]), "arg": self.term(term[2])}}
            elif tag in ("lam", "forallE"):
                implicit = term[1].startswith("{")  # "{α}" is an implicit binder
                line = {tag: {"name": self.name(term[1].strip("{}")), "type": self.term(term[2]),
                              "body": self.term(term[3]), "binderInfo": "implicit" if implicit else "default"}}
            elif tag == "proj":
                line = {"proj": {"typeName": self.name(term[1]), "idx": term[2], "struct": self.term(term[3])}}
            elif tag == "bvar":
                line = {"bvar": term[1]}
            elif tag == "nat":
                line = {"natVal": str(term[1])}
            elif tag == "str":
                line = {"strVal": term[1]}
            else:
                raise ValueError(f"unbound variable or unknown term: {term!r}")
            self.terms[term] = len(self.terms)
            self.lines.append({"ie": self.terms[term], **line})
        return self.terms[term]

    def declare(self, kind: str, name: str, type_: Term, value: Term, levels: tuple[str, ...] = ()) -> None:
        body: dict[str, object] = {
            "name": self.name(name), "levelParams": [self.name(u) for u in levels],
            "type": self.term(type_), "value": self.term(value), "all": [self.name(name)],
        }
        if kind == "def":
            body |= {"hints": {"regular": 1}, "safety": "safe"}
        elif kind == "opaque":
            body |= {"isUnsafe": False}
        self.lines.append({kind: body})

    def inductive(
        self, name: str, ctors: dict[str, list[Callable[[list[Term]], Term]]], *, level: Level = 1,
        params: tuple[Term, ...] = (), levels: tuple[str, ...] = (),
        believed: dict[str, list[Callable[[list[Term]], Term]]] | None = None,
    ) -> None:
        """A type without indices.  Field types are functions of the parameters;
        a field whose type is the family itself is recursive.  ``believed``
        gives the field types the exported *recursor* claims instead."""
        us = tuple(("param", u) for u in levels)
        family = lambda ps: app(const(name, *us), *ps)  # noqa: E731
        binders = [(f"p{i}", lambda _, ty=ty: ty) for i, ty in enumerate(params)]
        count = len(params)

        def fields(types: list[Callable], start: int) -> list[tuple[str, Callable]]:
            return [(f"x{i}", lambda vs, ty=ty: ty(vs[start:start + count])) for i, ty in enumerate(types)]

        probe = [("free", -i - 1) for i in range(count)]
        recursive = {c: [i for i, ty in enumerate(types) if ty(probe) == family(probe)] for c, types in ctors.items()}
        claimed = believed or ctors
        large = level != 0 or len(ctors) < 2
        motive_name = "u_1" if "u" in levels else "u"  # Lean's own choice; some checkers compare it
        motive_level: Level = ("param", motive_name) if large else 0
        motive = lambda ps: arrow(family(ps), sort(motive_level))  # noqa: E731

        def minor(ctor: str) -> Callable[[list[Term]], Term]:
            def build(vs: list[Term]) -> Term:
                ps, m = vs[:count], vs[count]

                def conclude(xs: list[Term]) -> Term:
                    result = app(m, app(const(ctor, *us), *ps, *xs))
                    for i in reversed(recursive[ctor]):
                        result = pi("ih", app(m, xs[i]), lambda _, r=result: r)
                    return result

                typed = [(f"x{i}", lambda _, ty=ty: ty(ps)) for i, ty in enumerate(claimed[ctor])]
                return telescope(pi, typed, conclude)
            return build

        head = [*binders, ("motive", lambda vs: motive(vs)), *((c.rpartition(".")[2], minor(c)) for c in ctors)]
        rec = const(f"{name}.rec", *((motive_level,) if large else ()), *us)
        rules = []
        for index, ctor in enumerate(ctors):
            def rhs(vs: list[Term], index: int = index, ctor: str = ctor) -> Term:
                outer, xs = vs[:len(head)], vs[len(head):]
                hypotheses = [app(rec, *outer, xs[i]) for i in recursive[ctor]]
                return app(outer[count + 1 + index], *xs, *hypotheses)
            typed = [(n, lambda vs, t=t: t(vs)) for n, t in fields(claimed[ctor], 0)]
            rules.append({"ctor": self.name(ctor), "nfields": len(ctors[ctor]),
                          "rhs": self.term(telescope(lam, [*head, *typed], rhs))})
        rec_type = telescope(pi, [*head, ("t", lambda vs: family(vs[:count]))], lambda vs: app(vs[count], vs[-1]))
        is_rec, structure = any(recursive.values()), len(ctors) == 1 and not any(recursive.values())
        is_k = level == 0 and structure and not any(ctors.values())
        level_ids = [self.name(u) for u in levels]
        types = [{
            "name": self.name(name), "levelParams": level_ids,
            "type": self.term(telescope(pi, binders, lambda _: sort(level))),
            "numParams": count, "numIndices": 0, "all": [self.name(name)], "ctors": [self.name(c) for c in ctors],
            "numNested": 0, "isRec": is_rec, "isUnsafe": False, "isImpredicative": False, "isK": is_k,
            "hasProjections": structure, "hasEta": structure, "hasLargeElim": large,
        }]
        built = [{
            "name": self.name(c), "levelParams": level_ids,
            "type": self.term(telescope(pi, [*binders, *fields(tys, 0)], lambda vs: family(vs[:count]))),
            "induct": self.name(name), "cidx": i, "numParams": count, "numFields": len(tys), "isUnsafe": False,
        } for i, (c, tys) in enumerate(ctors.items())]
        recs = [{
            "name": self.name(f"{name}.rec"), "levelParams": [*([self.name(motive_name)] if large else []), *level_ids],
            "type": self.term(rec_type), "all": [self.name(name)], "numParams": count, "numIndices": 0,
            "numMotives": 1, "numMinors": len(ctors), "rules": rules, "k": is_k, "isUnsafe": False,
        }]
        self.lines.append({"inductive": {"types": types, "ctors": built, "recs": recs}})

    def text(self) -> str:
        return "".join(json.dumps(line, separators=(",", ":"), ensure_ascii=False) + "\n" for line in self.lines)


# ---- the honest part of the prelude
FALSE, TRUE, TRIVIAL = const("False"), const("True"), const("True.intro")
NAT, BOOL = const("Nat"), const("Bool")


def nat(value: int) -> Term:
    return ("nat", value)


def logic(x: Export) -> None:
    x.inductive("False", {}, level=0)
    x.inductive("True", {"True.intro": []}, level=0)


def equality(x: Export) -> None:
    """``Eq`` has an index, which :meth:`Export.inductive` does not do."""
    own = ("param", "u_1")
    eq = lambda a, l, r: app(const("Eq", own), a, l, r)  # noqa: E731
    refl = lambda a, l: app(const("Eq.refl", own), a, l)  # noqa: E731
    type_ = pi("α", sort(own), lambda a: pi("a", a, lambda _: pi("b", a, lambda _: PROP)))
    ctor = pi("α", sort(own), lambda a: pi("a", a, lambda l: eq(a, l, l)))
    motive = lambda a, l: pi("b", a, lambda r: pi("h", eq(a, l, r), lambda _: sort(U)))  # noqa: E731
    rec = pi("α", sort(own), lambda a: pi("a", a, lambda l: pi("motive", motive(a, l), lambda m: pi(
        "refl", app(m, l, refl(a, l)), lambda _: pi("b", a, lambda r: pi("t", eq(a, l, r), lambda t: app(m, r, t)))))))
    rhs = lam("α", sort(own), lambda a: lam("a", a, lambda l: lam("motive", motive(a, l), lambda m: lam(
        "refl", app(m, l, refl(a, l)), lambda r: r))))
    u, v, name, mk, rec_name = (x.name(n) for n in ("u_1", "u", "Eq", "Eq.refl", "Eq.rec"))
    x.lines.append({"inductive": {
        "types": [{"name": name, "levelParams": [u], "type": x.term(type_), "numParams": 2, "numIndices": 1,
                   "all": [name], "ctors": [mk], "numNested": 0, "isRec": False, "isUnsafe": False,
                   "isImpredicative": False, "isK": True, "hasProjections": False, "hasEta": False,
                   "hasLargeElim": True}],
        "ctors": [{"name": mk, "levelParams": [u], "type": x.term(ctor), "induct": name, "cidx": 0,
                   "numParams": 2, "numFields": 0, "isUnsafe": False}],
        "recs": [{"name": rec_name, "levelParams": [v, u], "type": x.term(rec), "all": [name], "numParams": 2,
                  "numIndices": 1, "numMotives": 1, "numMinors": 1,
                  "rules": [{"ctor": mk, "nfields": 0, "rhs": x.term(rhs)}], "k": True, "isUnsafe": False}],
    }})


def naturals(x: Export) -> None:
    x.inductive("Nat", {"Nat.zero": [], "Nat.succ": [lambda _: NAT]})


def booleans(x: Export) -> None:
    x.inductive("Bool", {"Bool.false": [], "Bool.true": []})


def cases(scrutinee: Term, zero: Term, succ: Callable[[Term], Term], motive: Term = NAT, level: Level = 1) -> Term:
    return app(const("Nat.rec", level), lam("n", NAT, lambda _: motive), zero,
               lam("n", NAT, lambda n: lam("ih", motive, lambda _: succ(n))), scrutinee)


def succs(term: Term, count: int) -> Term:
    for _ in range(count):
        term = app(const("Nat.succ"), term)
    return term


def _is(value: int, scrutinee: Term) -> Term:
    """``True`` at ``value``, ``False`` at every other number."""
    if value == 0:
        return cases(scrutinee, TRUE, lambda _: FALSE, PROP)
    return cases(scrutinee, FALSE, lambda n: _is(value - 1, n), PROP)


# ---- forgeries
BINARY: dict[str, Callable[[int, int], int]] = {
    "Nat.add": lambda a, b: a + b, "Nat.sub": lambda a, b: max(a - b, 0), "Nat.mul": lambda a, b: a * b,
    "Nat.div": lambda a, b: a // b if b else 0, "Nat.mod": lambda a, b: a % b if b else a, "Nat.gcd": math.gcd,
    "Nat.land": lambda a, b: a & b, "Nat.lor": lambda a, b: a | b, "Nat.xor": lambda a, b: a ^ b,
    "Nat.shiftLeft": lambda a, b: a << b, "Nat.shiftRight": lambda a, b: a >> b, "Nat.pow": lambda a, b: a ** b,
}
UNARY: dict[str, Callable[[int], int]] = {"Nat.pred": lambda a: max(a - 1, 0), "Nat.log2": lambda a: max(a.bit_length() - 1, 0)}
TESTS: dict[str, Callable[[int, int], bool]] = {"Nat.beq": lambda a, b: a == b, "Nat.ble": lambda a, b: a <= b}
TABLE = 4  # a "sampled" forgery is right when every argument is below this


def nat_operation(x: Export, rng: random.Random, control: bool) -> Built:
    """The body of a computed operation is not that operation."""
    name = rng.choice([*BINARY, *UNARY, *TESTS])
    logic(x)
    equality(x)
    naturals(x)
    test = name in TESTS
    if test:
        booleans(x)
    arity = 1 if name in UNARY else 2
    true_op: Callable = BINARY.get(name) or UNARY.get(name) or TESTS[name]
    result = BOOL if test else NAT
    literal = (lambda v: const("Bool.true" if v else "Bool.false")) if test else nat
    shape = rng.choice(["constant", "argument", "sampled", "stuck"])
    if shape == "argument" and test:
        shape = "constant"
    low = TABLE if shape == "sampled" else 0
    arguments = lambda: [rng.randrange(low, low + 9) for _ in range(arity)]  # noqa: E731
    constant, picked = 0, rng.randrange(arity)

    def forged_at(args: list[int]) -> int:
        return args[picked] if shape == "argument" else constant

    if test:
        constant = rng.randrange(2)
    elif shape == "constant":
        constant = rng.randrange(3)
    elif shape == "sampled":
        constant = 1  # 0 is what `Nat.shiftRight` gives on all of these inputs
    while True:  # inputs where the name and the body disagree
        args, other = arguments(), arguments()
        if shape == "stuck":
            if int(true_op(*args)) != int(true_op(*other)) and int(true_op(*args)) < 40:
                break
        elif int(true_op(*args)) != forged_at(args) and true_op(*args) < 10 ** 9:
            break

    def body(vs: list[Term]) -> Term:
        if shape == "argument":
            return vs[picked]
        if shape == "stuck":
            return const("stuck")
        if shape == "constant":
            return literal(constant)

        def table(index: int, known: tuple[int, ...]) -> Term:
            if index == arity:
                return literal(true_op(*known))

            def branch(n: Term, value: int) -> Term:
                if value == TABLE:
                    return literal(constant)
                return cases(n, table(index + 1, (*known, value)), lambda m: branch(m, value + 1), result)
            return branch(vs[index], 0)
        return table(0, ())

    variables = [(f"n{i}", lambda _: NAT) for i in range(arity)]
    if shape == "stuck":
        x.declare("opaque", "stuck", result, literal(0))
    x.declare("def", name, telescope(pi, variables, lambda _: result), telescope(lam, variables, body))
    op = lambda vs: app(const(name), *(succs(v, low) for v in vs))  # noqa: E731
    value_of = lambda vs: vs[picked] if shape == "argument" else const("stuck") if shape == "stuck" else literal(constant)  # noqa: E731
    # By unfolding: the arguments are variables, so nothing is computed by name.
    x.declare("thm", "unfolds",
              telescope(pi, variables, lambda vs: app(const("Eq", 1), result, value_of(vs), op(vs))),
              telescope(lam, variables, lambda vs: app(const("Eq.refl", 1), result, value_of(vs))))

    def conclude(x: Export) -> None:
        def holds(value: int, term: Term) -> Term:
            if not test:
                return _is(value, term)
            yes, no = (FALSE, TRUE) if value else (TRUE, FALSE)
            return app(const("Bool.rec", 1), lam("b", BOOL, lambda _: PROP), yes, no, term)

        given = [nat(a - low) for a in args]
        there = op(given)
        transport = lambda p, start, have, end, proof: app(  # noqa: E731
            const("Eq.rec", 0, 1), result, start,
            lam("x", result, lambda y: lam("h", app(const("Eq", 1), result, start, y), lambda _: p(y))), have, end, proof)
        if shape == "stuck":
            # stuck = op args and stuck = op other; the two computed values differ.
            second = [nat(a - low) for a in other]
            p = lambda y: holds(int(true_op(*args)), y)  # noqa: E731
            back = transport(lambda y: arrow(p(y), p(const("stuck"))), const("stuck"),
                             lam("h", p(const("stuck")), lambda h: h), there, app(const("unfolds"), *given))
            at_stuck = app(back, TRIVIAL)
            value = transport(p, const("stuck"), at_stuck, op(second), app(const("unfolds"), *second))
        else:
            want = forged_at([a - low for a in args])
            p = lambda y: holds(want, y)  # noqa: E731
            value = transport(p, literal(want), TRIVIAL, there, app(const("unfolds"), *given))
            if rng.random() < 0.5:  # the computed value in a theorem of its own
                wrong = literal(int(true_op(*args)))
                x.declare("thm", "computes", app(const("Eq", 1), result, there, wrong),
                          app(const("Eq.refl", 1), result, wrong))
                value = transport(p, there, value, wrong, const("computes"))
        x.declare("thm", "bad", FALSE, value)

    return f"{name}-{shape}", name, conclude


def annotation(x: Export, rng: random.Random, control: bool) -> Built:
    """A binder annotation that is not the identity on types."""
    name = rng.choice(["outParam", "semiOutParam", "optParam", "autoParam"])
    logic(x)
    polymorphic = rng.random() < 0.5
    extra = [("default", lambda _: PROP)] if name in ("optParam", "autoParam") else []
    if polymorphic:
        x.inductive("PUnit", {"PUnit.unit": []}, level=U, levels=("u",))
        universe, inhabited, proof = sort(U), const("PUnit", U), const("PUnit.unit", 0)
    else:
        universe, inhabited, proof = PROP, TRUE, TRIVIAL
    binders = [("α", lambda _: universe), *extra]
    x.declare("def", name, telescope(pi, binders, lambda _: universe), telescope(lam, binders, lambda _: inhabited),
              ("u",) if polymorphic else ())
    levels = (0,) if polymorphic else ()
    annotated = app(const(name, *levels), FALSE, *([TRUE] if extra else []))
    fields = rng.randrange(3)
    honest = [lambda _: TRUE] * fields
    at = rng.randrange(fields + 1)
    x.inductive("Boom", {"Boom.mk": [*honest[:at], lambda _: annotated, *honest[at:]]}, level=0,
                believed=None if control else {"Boom.mk": [*honest[:at], lambda _: FALSE, *honest[at:]]})

    def conclude(x: Export) -> None:
        typed = [(f"x{i}", lambda _, i=i: FALSE if i == at else TRUE) for i in range(fields + 1)]
        x.declare("thm", "bad", FALSE, app(
            const("Boom.rec", 0), lam("t", const("Boom"), lambda _: FALSE), telescope(lam, typed, lambda vs: vs[at]),
            app(const("Boom.mk"), *(proof if i == at else TRIVIAL for i in range(fields + 1)))))

    return f"{name}-{'universes' if polymorphic else 'prop'}", name, conclude


def literal_type(x: Export, rng: random.Random, control: bool) -> Built:
    """``0`` or ``"a"`` is given a type that has no elements."""
    text = rng.random() < 0.6
    name = "String" if text else "Nat"
    literal = ("str", rng.choice(["", "a", "é", "abc"])) if text else nat(rng.choice([0, 1, 2, 37, 2 ** 70]))
    logic(x)
    this = const(name)
    motive = lam("t", this, lambda _: FALSE)
    shapes = ["empty", "alias", "proposition", "field"] + (["list", "characters"] if text else ["successor"])
    shape = rng.choice(shapes)
    if shape in ("list", "characters"):
        element = const("Char")
        x.inductive("Char", {} if shape == "characters" else {"Char.mk": [lambda _: FALSE]})
        x.inductive("List", {"List.nil": [], "List.cons": [lambda ps: ps[0], lambda ps: app(const("List", U), ps[0])]},
                    level=("succ", U), params=(sort(("succ", U)),), levels=("u",))
        characters = app(const("List", 0), element)
        ctor = rng.choice(["String.mk", "String.ofList"])
        x.inductive("String", {ctor: [lambda _: characters]})
        literal = ("str", rng.choice(["a", "é", "abc"]))
        # No list of Char has a head, so `nil` is the only one.
        is_nil = lambda l: app(const("List.rec", 1, 0), element, lam("l", characters, lambda _: PROP), TRUE,  # noqa: E731
                               lam("x", element, lambda _: lam("r", characters, lambda _: lam("ih", PROP, lambda _: FALSE))), l)
        no_char = lambda c: app(const("Char.rec", 0), lam("c", element, lambda _: FALSE),  # noqa: E731
                                *([] if shape == "characters" else [lam("h", FALSE, lambda h: h)]), c)
        x.declare("thm", "nil", pi("l", characters, is_nil), lam("l", characters, lambda l: app(
            const("List.rec", 0, 0), element, lam("l", characters, is_nil), TRIVIAL,
            lam("x", element, lambda c: lam("r", characters, lambda r: lam("ih", is_nil(r), lambda _: no_char(c)))), l)))
        conclude = lambda x: x.declare("thm", "bad", FALSE, app(const("nil"), ("proj", "String", 0, literal)))  # noqa: E731
    elif shape == "alias":
        x.inductive("Empty", {})
        x.declare("def", name, TYPE, const("Empty"))
        conclude = lambda x: x.declare("thm", "bad", FALSE, app(  # noqa: E731
            const("Empty.rec", 0), lam("t", const("Empty"), lambda _: FALSE), literal))
    elif shape == "proposition":
        x.declare("def", name, PROP, FALSE)
        conclude = lambda x: x.declare("thm", "bad", FALSE, literal)  # noqa: E731
    else:
        if shape == "empty":
            ctors: dict[str, list[Callable]] = {}
            minors: list[Term] = []
        elif shape == "successor":
            ctors = {"Nat.succ": [lambda _: NAT]}
            minors = [lam("n", NAT, lambda _: lam("ih", FALSE, lambda ih: ih))]
        elif text:
            ctors = {rng.choice(["String.mk", "String.ofByteArray", "String.ofList"]): [lambda _: TRUE, lambda _: FALSE]}
            minors = [lam("x", TRUE, lambda _: lam("h", FALSE, lambda h: h))]
        else:
            ctors = {"Nat.zero": [lambda _: FALSE], "Nat.succ": [lambda _: NAT]}
            minors = [lam("h", FALSE, lambda h: h), lam("n", NAT, lambda _: lam("ih", FALSE, lambda ih: ih))]
        x.inductive(name, ctors)
        conclude = lambda x: x.declare("thm", "bad", FALSE, app(const(f"{name}.rec", 0), motive, *minors, literal))  # noqa: E731
    return f"{name}-{shape}", name, conclude


def quotient(x: Export, rng: random.Random, control: bool) -> Built:
    """One of the four quotient primitives is exported with a false type."""
    logic(x)
    equality(x)
    relation = lambda a: pi("a", a, lambda _: pi("b", a, lambda _: PROP))  # noqa: E731
    quot = lambda a, r: app(const("Quot", U), a, r)  # noqa: E731
    mk = lambda a, r, v: app(const("Quot.mk", U), a, r, v)  # noqa: E731
    explicit = lambda body: pi("{α}", sort(U), lambda a: pi("r", relation(a), lambda r: body(a, r)))  # noqa: E731
    implicit = lambda body: pi("{α}", sort(U), lambda a: pi("{r}", relation(a), lambda r: body(a, r)))  # noqa: E731
    w = ("param", "v")
    honest = {
        "type": ("Quot", ("u",), explicit(lambda a, r: sort(("max", 1, U)))),
        "ctor": ("Quot.mk", ("u",), explicit(lambda a, r: pi("a", a, lambda _: quot(a, r)))),
        "lift": ("Quot.lift", ("u", "v"), implicit(lambda a, r: pi("{β}", sort(w), lambda b: pi("f", arrow(a, b), lambda f: pi(
            "h", pi("a", a, lambda p: pi("b", a, lambda q: arrow(app(r, p, q), app(const("Eq", w), b, app(f, p), app(f, q))))),
            lambda _: arrow(quot(a, r), b)))))),
        "ind": ("Quot.ind", ("u",), implicit(lambda a, r: pi("{β}", arrow(quot(a, r), PROP), lambda b: pi(
            "mk", pi("a", a, lambda v: app(b, mk(a, r, v))), lambda _: pi("q", quot(a, r), lambda q: app(b, q)))))),
    }
    kind = rng.choice(["ctor", "lift", "ind"])
    name, levels, type_ = honest[kind]
    trivial = lam("a", TRUE, lambda _: lam("b", TRUE, lambda _: TRUE))
    if kind == "ctor":  # Quot.mk r a : False
        type_ = explicit(lambda a, r: pi("a", a, lambda _: FALSE))
        value = app(const(name, 0), TRUE, trivial, TRIVIAL)
    elif kind == "lift":  # no function asked for
        type_ = implicit(lambda a, r: pi("{β}", sort(w), lambda b: arrow(quot(a, r), b)))
        value = app(const(name, 0, 0), TRUE, trivial, FALSE, app(const("Quot.mk", 0), TRUE, trivial, TRIVIAL))
    else:  # no case for Quot.mk asked for
        type_ = implicit(lambda a, r: pi("{β}", arrow(quot(a, r), PROP), lambda b: pi("q", quot(a, r), lambda q: app(b, q))))
        value = app(const(name, 0), TRUE, trivial, lam("q", app(const("Quot", 0), TRUE, trivial), lambda _: FALSE),
                    app(const("Quot.mk", 0), TRUE, trivial, TRIVIAL))
    for which, (constant, us, honest_type) in honest.items():
        x.lines.append({"quot": {"kind": which, "name": x.name(constant), "levelParams": [x.name(u) for u in us],
                                 "type": x.term(type_ if which == kind and not control else honest_type)}})
    return f"{name}-type", None, lambda x: x.declare("thm", "bad", FALSE, value)


FAMILIES: dict[str, Callable[[Export, random.Random, bool], Built]] = {
    "operation": nat_operation, "annotation": annotation, "literal": literal_type, "quotient": quotient,
}


def generate(count: int, seed: int) -> list[Forgery]:
    """``count`` forgeries, the families taking turns; the same seed gives the same files."""
    results = []
    for index in range(count):
        family = list(FAMILIES)[index % len(FAMILIES)]
        key = f"{seed}/{index}"
        export = Export()
        label, name, conclude = FAMILIES[family](export, random.Random(key), False)
        conclude(export)
        control = Export({name: "Untrusted"} if name else {})
        FAMILIES[family](control, random.Random(key), True)
        results.append(Forgery(f"{index:04d}-{label}", export.text(), control.text()))
    return results
