# eta_gen

A grid of one-constructor inductives `W{i}` — sorts `Prop`, `Sort u`,
`Sort (u+1)`, `Type`, `Sort (max 1 u)`, `Sort (imax 1 u)`, `Sort (max u v)`,
`Sort (imax u v)` × an optional parameter `α` (`Sort u`, `Type`, `Prop`,
`Sort v`) × data, proof and dependent fields — added with `addDecl`, so the
elaborator's structure restrictions do not apply. For each, theorems by `rfl`
probe where a kernel must tell *Prop* from *maybe Prop* from *never Prop*:
projection typing, `W.rec` on a variable (major-premise eta / K), `rec`
against a projection, structure eta and `x = y`, plus controls false in every
model (`rec … = 1`, `rec … x = proj y` on data). Lean's kernel decides each
(`T…`, or `T…_f` added unchecked); `oracle.json` records the verdicts and which
statements are false by construction.

```bash
python3 tools/eta_gen/gen.py /tmp/eta            # full grid, ~1500 exports
python3 tools/eta_gen/gen.py /tmp/eta --sample 12 --seed 5
uv run pestycyd --config pestycyd.toml matrix /tmp/eta/ex
```

Elaboration errors are fatal per test (`withoutErrToSorry`, terms with `sorry`
are skipped; reasons in `errors.txt`) and `autoImplicit` is off, so a rejected
structure cannot silently become an auto-bound variable.

Results (2026-11-08, full grid, 244 structures, 1510 exports, 12 checkers):
nobody accepted a false-by-construction statement. Two classes:

- **maybe-Prop sorts treated as Prop** (`Sort u`, `imax`, `max u v`):
  logos-kernel and lean4lean reject 126 officially valid cases (`rec` on a
  variable 76, projection 30, eta 20), nanoda master the same by panicking,
  nanobruijn slightly more, con-ron the 76 `rec` cases. The everyday instance is
  `theorem (x : PUnit.{u}) : PUnit.rec (motive := fun _ => Nat) 0 x = 0 := rfl`,
  which Lean elaborates and accepts. Tenet, nano-lean, sokonanoda and Pestka
  are clean.
- **Prop structures with large elimination**: `rec` on a variable is accepted
  by logos-kernel, Pestka, kefir, nanoclo and sokonanoda (eta via proof
  irrelevance), refused by official. Consistent, stricter reference.
