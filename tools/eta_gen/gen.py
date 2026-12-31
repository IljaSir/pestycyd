"""Structure-eta grid: one-constructor inductives across sorts × parameters × fields.

Each structure `W{i}` is added with `addDecl` (no elaborator restrictions), in
a sort from Prop through `Sort u`, `Sort (imax u v)`, ..., with data, proof and
dependent fields.  For each, theorems by `rfl` exercise the places where a
kernel must tell Prop from "maybe Prop" from "never Prop":

* `proj-i`     — `proj% W i x` is well typed (projection out of the sort);
* `rec-const`  — `W.rec (fun _ => Nat) (fun .. => 0) x = 0` (major-premise eta/K);
* `rec-proj-i` — `W.rec (fun _ => Ti) (fun .. => fi) x = proj% W i x`;
* `eta`        — `x = W.mk (proj% W 0 x) ..`;
* `xy`         — `x = y` (unit-like / proof irrelevance);
* false controls `rec-one` (`… = 1`) and `rec-proj-xy-i` (`… x = proj% W i y`).

Lean's kernel decides each (`T…`, or `T…_f` added unchecked when it refuses).
`oracle.json` marks the statements that are false in every model
(`false: true`): a checker accepting one is unsound.  The rest are
differentials against `official`.
"""

from __future__ import annotations

import argparse
import itertools
import json
import os
import random
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

# Up to Lean 4.37 the kernel derives how a type eliminates; from 4.38 on the
# declaration states it and the kernel checks it, so the strongest statement
# that the kernel accepts is the one the older kernels would have derived.
INDUCTIVE_TYPES_DERIVED = r'''def inductiveTypes (name : Name) (type : Expr) (ctors : List Constructor) : List InductiveType :=
  [{ name, type, ctors }]
'''
INDUCTIVE_TYPES_STATED = r'''def inductiveTypes (name : Name) (type : Expr) (ctors : List Constructor) : List InductiveType := Id.run do
  let mut out := []
  for hasLargeElim in [true, false] do
    for hasProjections in [true, false] do
      for hasEta in [true, false] do
        for isK in [true, false] do
          for isImpredicative in [true, false] do
            out := { name, type, ctors, isImpredicative, isK, hasProjections, hasEta, hasLargeElim } :: out
  return out.reverse
'''

LEAN_PRELUDE = r'''import Lean
open Lean Meta Elab Term Command
set_option maxRecDepth 100000
set_option maxHeartbeats 20000
set_option Elab.async false
set_option autoImplicit false
universe u v

elab "proj% " s:ident i:num e:term:max : term => do
  let e ← elabTerm e none
  return .proj s.getId i.getNat e

def logVerdict (n : Name) (r : String) : IO Unit :=
  IO.FS.withFile "lean.txt" .append fun h => h.putStrLn s!"{n} {r}"

def logError (n : Name) (e : Exception) : MetaM Unit := do
  let msg ← e.toMessageData.toString
  IO.FS.withFile "errors.txt" .append fun h => h.putStrLn s!"{n}: {msg.replace "\n" " "}"

def levelParamsOf (es : List Expr) : List Name :=
  (es.foldl (fun s e => collectLevelParams s e) {}).params.toList

INDUCTIVE_TYPES
syntax "try_struct " ident bracketedBinder* " : " term " where " bracketedBinder* : command
elab_rules : command
  | `(try_struct $n:ident $ps:bracketedBinder* : $s:term where $fs:bracketedBinder*) =>
    liftTermElabM do
      let name := n.getId
      try
        let _ ← Term.withoutErrToSorry <| Term.elabBinders ps fun pvars => do
          let sort ← Term.elabType s
          let indTy ← instantiateMVars (← mkForallFVars pvars sort)
          withLocalDeclD `self indTy fun self => do
            Term.elabBinders fs fun fvars => do
              Term.synthesizeSyntheticMVarsNoPostponing
              let res := mkAppN self pvars
              let ctorTy ← instantiateMVars (← mkForallFVars pvars (← mkForallFVars fvars res))
              let lps := levelParamsOf [indTy, ctorTy]
              let c := Lean.mkConst name (lps.map mkLevelParam)
              let ctorTy := ctorTy.replaceFVar self c
              let ctors : List Constructor := [{ name := name ++ `mk, type := ctorTy }]
              let mut verdict := "rej"
              for ty in inductiveTypes name indTy ctors do
                let env ← getEnv
                try
                  addDecl (.inductDecl lps pvars.size [ty] false)
                  verdict := "ok"
                  break
                catch e =>
                  setEnv env  -- a refused declaration keeps its name taken
                  logError name e
              logVerdict name verdict
        pure ()
      catch e =>
        logError name e
        logVerdict name "elab"

syntax "try_eq " ident bracketedBinder* " : " term " | " term " | " term : command
elab_rules : command
  | `(try_eq $n:ident $bs:bracketedBinder* : $t:term | $l:term | $r:term) =>
    liftTermElabM do
      let name := n.getId
      try
        let (ty, pf) ← Term.withoutErrToSorry <| Term.elabBinders bs fun xs => do
          let T ← Term.elabType t
          let lhs ← Term.elabTermEnsuringType l T
          let rhs ← Term.elabTermEnsuringType r T
          Term.synthesizeSyntheticMVarsNoPostponing
          let lvl ← instantiateLevelMVars (← getLevel T)
          let eq := mkApp3 (Lean.mkConst ``Eq [lvl]) T lhs rhs
          let pf := mkApp2 (Lean.mkConst ``Eq.refl [lvl]) T lhs
          return (← instantiateMVars (← mkForallFVars xs eq),
                  ← instantiateMVars (← mkLambdaFVars xs pf))
        -- Constants with universe parameters leave level metavariables that
        -- nothing constrains: make them parameters, shared by type and proof.
        let ty ← Term.levelMVarToParam ty
        let pf ← Term.levelMVarToParam (← instantiateMVars pf)
        let ty ← instantiateMVars ty
        let pf ← instantiateMVars pf
        if ty.hasMVar || pf.hasMVar || ty.hasSorry || pf.hasSorry then
          logVerdict name "elab"
          return
        let lps := levelParamsOf [ty, pf]
        let ok ← try
            addDecl (.thmDecl { name, levelParams := lps, type := ty, value := pf })
            pure true
          catch _ => pure false
        modifyThe Core.State fun s => { s with messages := {} }
        unless ok do
          withOptions (debug.skipKernelTC.set · true) <|
            addDecl (.thmDecl { name := name.appendAfter "_f", levelParams := lps, type := ty, value := pf })
        logVerdict name (if ok then "true" else "false")
      catch e =>
        logError name e
        logVerdict name "elab"
'''

SORTS = ["Prop", "Sort u", "Sort (u+1)", "Type", "Sort (max 1 u)", "Sort (imax 1 u)",
         "Sort (max u v)", "Sort (imax u v)"]
# (binder, the parameter's sort can be a data sort)
PARAMS = [None, ("α", "Sort u", True), ("α", "Type", True), ("α", "Prop", False), ("α", "Sort v", True)]
FIELDS = [
    [], [("a", "α")], [("h", "True")], [("n", "Nat")], [("a", "α"), ("h", "True")],
    [("a", "α"), ("b", "α")], [("n", "Nat"), ("e", "n = n")], [("a", "α"), ("p", "a = a")],
    [("h", "True"), ("k", "True")],
]
PROOF_TYPES = {"True", "n = n", "a = a"}


def subst(text: str, names: list[str], proj: list[str]) -> str:
    for name, term in zip(names, proj):
        text = re.sub(rf"\b{name}\b", f"({term})", text)
    return text


def structure_cases(i: int, sort: str, param, fields) -> tuple[list[str], list[dict]]:
    w = f"W{i}"
    pbind = f"({param[0]} : {param[1]})" if param else ""
    pargs = " α" if param else ""
    fbind = " ".join(f"({f} : {t})" for f, t in fields)
    lines = [f"try_struct {w} {pbind} : {sort} where {fbind}"]
    app = f"{w}{pargs}"
    bx = f"{pbind} (x : {app})"
    bxy = f"{bx} (y : {app})"
    names = [f for f, _ in fields]
    proj_x = [f"proj% {w} {k} x" for k in range(len(fields))]
    proj_y = [f"proj% {w} {k} y" for k in range(len(fields))]
    data_param = bool(param and param[2])
    is_data = [t == "Nat" or (t == "α" and data_param) for _, t in fields]
    may_be_data_sort = sort != "Prop"
    tests: list[tuple[str, str, str, str, str, bool]] = []  # kind, binders, T, lhs, rhs, false

    def minor(body: str) -> str:
        return f"(fun {' '.join(names)} => {body})" if names else f"({body})"

    for k, (f, t) in enumerate(fields):
        tk = subst(t, names[:k], proj_x[:k])
        tests.append((f"proj-{k}", bx, tk, proj_x[k], proj_x[k], False))
    rec = f"@{w}.rec{pargs}"
    tests.append(("rec-const", bx, "Nat", f"{rec} (fun _ => Nat) {minor('0')} x", "0", False))
    tests.append(("rec-one", bx, "Nat", f"{rec} (fun _ => Nat) {minor('0')} x", "1", True))
    for k, (f, t) in enumerate(fields):
        if any(re.search(rf"\b{n}\b", t) for n in names):
            continue  # dependent field: the motive would need the earlier fields
        tests.append((f"rec-proj-{k}", bx, t, f"{rec} (fun _ => {t}) {minor(f)} x", proj_x[k], False))
        if is_data[k] and may_be_data_sort:
            tests.append((f"rec-proj-xy-{k}", bxy, t, f"{rec} (fun _ => {t}) {minor(f)} x",
                          proj_y[k], True))
    mk = f"@{w}.mk{pargs}" + "".join(f" ({p})" for p in proj_x)
    tests.append(("eta", bx, app, "x", mk, False))
    tests.append(("xy", bxy, app, "x", "y", may_be_data_sort and any(is_data)))
    cases = []
    for kind, binders, typ, lhs, rhs, false in tests:
        name = f"T{i}_{kind.replace('-', '_')}"
        lines.append(f"try_eq {name} {binders} : {typ} | {lhs} | {rhs}")
        cases.append({"name": name, "struct": w, "sort": sort,
                      "param": param[1] if param else None,
                      "fields": [t for _, t in fields], "test": kind, "false": false})
    return lines, cases


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("output", type=Path)
    ap.add_argument("--sample", type=int, default=0, help="random subset of structures (0: all)")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--lean", default=str(Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"))
    a = ap.parse_args()
    grid = [(s, p, f) for s, p, f in itertools.product(SORTS, PARAMS, FIELDS)
            if p is not None or not any(t == "α" or "a" in t.split() for _, t in f)]
    if a.sample:
        random.seed(a.seed)
        grid = random.sample(grid, min(a.sample, len(grid)))
    a.output.mkdir(parents=True, exist_ok=False)
    version = subprocess.check_output([a.lean, "--version"], text=True)
    major, minor = map(int, re.search(r"version (\d+)\.(\d+)", version).groups())
    stated = INDUCTIVE_TYPES_STATED if (major, minor) >= (4, 38) else INDUCTIVE_TYPES_DERIVED
    lines, cases = [LEAN_PRELUDE.replace("INDUCTIVE_TYPES", stated)], []
    for i, (sort, param, fields) in enumerate(grid):
        more_lines, more_cases = structure_cases(i, sort, param, fields)
        lines += more_lines
        cases += more_cases
    (a.output / "Eta.lean").write_text("\n".join(lines) + "\n")
    prefix = subprocess.check_output([a.lean, "--print-prefix"], text=True).strip()
    env = {**os.environ, "LEAN_PATH": f"{a.output}:{prefix}/lib/lean"}
    p = subprocess.run([a.lean, "-o", "Eta.olean", "Eta.lean"], cwd=a.output, env=env,
                       capture_output=True, text=True)
    errors = [line for line in p.stdout.splitlines() if ": error" in line]
    if p.returncode or errors:
        print("\n".join(errors[:20]), p.stderr[-2000:])
        raise SystemExit(1)
    verdicts = dict(line.split() for line in (a.output / "lean.txt").read_text().splitlines())
    (a.output / "ex").mkdir()
    exported = [c for c in cases if verdicts.get(c["name"]) in ("true", "false")]

    def export(case: dict) -> None:
        name = case["name"] + ("" if verdicts[case["name"]] == "true" else "_f")
        out = subprocess.run([str(Path(prefix) / "bin/leanexport"), "Eta", "--", name],
                             cwd=a.output, env=env, capture_output=True, text=True, check=True).stdout
        (a.output / "ex" / f"{name}.ndjson").write_text(out)

    with ThreadPoolExecutor(a.workers) as pool:
        list(pool.map(export, exported))
    for c in cases:
        c["lean"] = verdicts.get(c["name"])
        c["struct_lean"] = verdicts.get(c["struct"])
    (a.output / "oracle.json").write_text(json.dumps(cases, indent=1))
    print(json.dumps({
        "structures": len(grid),
        "structures_accepted": sum(verdicts.get(f"W{i}") == "ok" for i in range(len(grid))),
        "tests": len(cases), "exported": len(exported),
        "lean_true": sum(c["lean"] == "true" for c in cases),
        "lean_accepts_false": [c["name"] for c in cases if c["lean"] == "true" and c["false"]],
    }, indent=1))


if __name__ == "__main__":
    main()
