# Working notes

## Test / verify

- `uv run --locked --with pytest python -m pytest -q` — the venv is editable
  install only; pytest is not a project dependency. Bare `pytest` picks up a
  stray conda pytest that cannot import `pestycyd`.
- `uv run --locked python -m unittest discover -s tests -v` also works (README).

## Local kernel layout (this machine)

`pestycyd.toml` (untracked, machine-local; `pestycyd.example.toml` is the
committed template):

- `pestka` — `../pestka/.build/target/release/main FILE 1` (single core;
  the `old`/`next` split is gone). Verdict `required`. Rebuild with
  `AVER=<aver main> ../pestka/bin/build`.
- `official`, `paranoid`, `lean4lean` — elan toolchain
  `~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/`.
- Every other external checker (nanoda family, sokonanoda, kefir, tenet,
  con-leche, con-ron, nano-lean, logos) plus aver are upstream-HEAD builds
  from `tools/build_kernels.sh` in `~/.local/share/pestycyd/kernels/`
  (revisions in `REVS` there). `/private/tmp` gets wiped — never keep
  binaries there. `pestycyd.toml`'s `nanoda` is nanoda_lib master; in
  `.pestycyd/all-checkers.toml` `nanoda` is nanobruijn (upstream HEAD 7a04996
  still accepts the `nanoda-proj-rec-rule*` and `nanoda-forged-quot-ind-false`
  regressions) and `nanoda-master` is nanoda_lib master. Nanoda-family panics (`tc.rs` def_eq assertions) are
  their way of rejecting: `crash` there is not a robustness finding.
- `logos` (logos-kernel, Arena) — `logos_kernel --check sem FILE`, Arena
  exit protocol 0/1/2; reasons on stderr.
- `con-*` exit codes: 0 accept, 1 reject, 3 malformed input → mapped to
  `decline` in config (they never reached semantic checking).
- `pestka-vm` runs `../pestka/main.av` through aver main
  (`~/.local/share/pestycyd/kernels/aver-src`) — a genuinely independent
  implementation, but slow (~seconds per input): keep it out of broad hunts,
  use it on matrices of already-interesting candidates.
- `pestka-llvm` is the coverage-instrumented pestka build
  (`../pestka/.build-pestycyd/`, `AVER=... PESTYCYD_REUSE_GENERATED=1
  adapters/pestka/build-coverage ../pestka`) feeding `pestycyd-llvm-feedback`.
- Older toolchains (4.32.0, 4.34.1) under `~/.elan/toolchains/` provide
  older copies of the same checkers for version-differential runs.

`leanexport` (same bin dir) writes lean4export NDJSON to stdout:
`LEAN_PATH=<olean dirs> leanexport Module > out.ndjson`. Full `Init` exports
are ~300 MB; `prelude` files export small but then almost nothing is
available (no `=`, no `CoeFun`) — nontrivial to hand-write.


## Hunting lessons

- nanoda panics on any export whose expression table contains
  structurally-equal records (`Attempted to insert duplicate Expr`,
  parser.rs:120) — even valid, validity-preserving outputs (eta/let wraps
  re-emit `bvar:0`). Also `tc.rs def_eq` assertion panics. Robustness class.
  `tolerate = ["crash"]` on `[kernels.nanoda]` suppresses it in hunts
  (per-kernel tolerated severe statuses, `KernelSpec.tolerate`); its
  accept/reject verdicts still count for differentials. But a tolerated
  crash is a *lost* verdict: every wrap-beta/let/eta output used to crash
  nanoda, so metamorphic hunts never tested it. Appending and wrapping
  rewrites now go through `rewrite.share` (one record per structure, as
  lean4export emits); run `share` over any hand-assembled seed too —
  sokonanoda refuses repeated names (`duplicate Name`) the same way.
- con-leche/con-ron **derive recursor rules and ignore serialized
  `rules[].rhs`** entirely (probe: `rhs` pointing at `Sort` still accepts).
  Any mutation confined to serialized rec-rule payload fields yields
  `con-*=accept` vs `reject` elsewhere — expected conformance divergence,
  not a bug (same family as the withdrawn prop-recursor report).
- sokonanoda likewise **installs only the recursors it derives** and drops
  serialized extras: `extra-recursor` copies (and Arena's `rogue`) are
  accepted at the block but absent from the environment (`unknown const
  ….pestycydCopy` on use). Its lone `accept` on `extra-recursor` is
  conformance divergence, not a hole. The same holds for its lone accepts
  on `recs[].*`, `ctors[].levelParams/cidx/numFields` and `types[].ctors`
  mutations (closedness, level-params, inductive-structure): it rebuilds
  all of them from the block (`checker/inductive/mod.rs` `ctors_env_ext`,
  `mk_declars`). It needs `--nat-extension --string-extension`, otherwise
  it *declines* every export with a Nat literal.
- nanoclo's NbE conversion ignores `lam` binder domains, so it admits a
  serialized recursor rule whose RHS differs from the derived one only in
  lambda annotations (official/nanoda master reject: `Invalid recursor`,
  `tc.rs:985`). Inert — the lambdas vanish under iota — same class as the
  `nanoda-rule-rhs-wrong-arg` lead. Erase binder types before comparing
  (scratch `erase.py` pattern) to triage nanoclo-only accepts.
- nanoclo also accepts *swapped* recursor-rule RHS (`recursor-crosswire`
  `swap-adjacent-rhs-*`) — but only for recursors eliminating into `Prop`.
  There the swapped RHS is def-eq to the derived one by proof irrelevance
  once lambda domains are ignored; on `Type` families nanoclo rejects every
  swap (43/43 in the generated-seed hunt). Inert, same family as the
  withdrawn nanoda #76 / sokonanoda #11 reports. Left untriaged on purpose:
  a rule cannot yet tell `Prop` from `Type` recursors.
- nanobruijn (`nanoda` in `.pestycyd/all-checkers.toml`) panics at
  `inductive.rs:32` on every mutual block with a non-recursive member: it
  recomputes `isRec` per type, Lean flags the whole block. Reported as
  nanobruijn#2; upstream nanoda fixed it silently in 05024bd. About 30% of
  `generate nested` seeds hit it, so expect it in `nested` hunts.
- `leanchecker --from-export`, `leanchecker-paranoid` and `lean4lean --import`
  reject valid exports with `unknown constant` when a mutual block's later
  member uses a constant in its type that no constructor mentions, and hash
  order reaches an earlier member first (lean4#16133, `Lean/Replay.lean`;
  fixed on lean4 master by #16138, still in 4.35.0 and in lean4lean's own
  `Lean4Lean/Replay.lean` copy).
  The official verdict is then wrong: check `unknown constant` rejections
  against the export before trusting them as the expected status.
- The same three reject valid exports that use `Quot.mk`/`Quot.lift`/`Quot.ind`
  without naming `Quot` (`unknown constant 'Quot.lift'`, name-dependent):
  `checkExport` erases those names from the replay map, so nothing forces
  `Quot` in first. Already reported as lean4#15643 and lean4lean#66.
- lean4lean validates the *bodies* of Nat primitives (`invalid form for
  primitive def Nat.gcd`) through Init helpers it looks up by name (`ite`,
  `HMod.hMod`, `OfNat.ofNat`, `rfl`, `WellFounded.Nat.fix`, `Bool.casesOn`,
  ...): metamorphic rewrites of those, which official accepts, make it
  reject. Stricter than reference by design; hunt with `--protect-prelude`.
- The nanoda family (nanoda, nanoda master, nanoclo, sokonanoda) parses
  `hints.regular` as u16 (`expected u16`): a height above 65535 is refused at
  parse time, though Lean's is UInt32. `metamorphic-delta`'s
  `def-hints-regular-max` hits it on every seed; triaged, not reported (Lean
  never computes such heights in practice).
- Hunt nano-lean's fixtures with `--finding-require-seed-change`:
  `primitives.ndjson` (lean4#15643) and `forged-nat-add.ndjson` (a forged
  `Nat.add` proving `False`) already diverge as seeds.
- con-leche/con-ron treat theorem bodies as opaque and rescue `And.rec` on
  stuck proofs by the *name* `And` (README, OVERVIEW §3): `namespace-shuffle`
  renaming `And` makes them reject `theorem-reduction.ndjson`. Documented.
- `namespace-shuffle` rediscovers lean4#16133 and lean4#15643 unaided; triage
  overturns official's verdict when a rule with `expected` explains it.
- nano-lean (`nl-fast`, `nl-ref`, `nl-fast --term-core`; sdiehl/nano-lean,
  binaries in /private/tmp/nano-lean-bin) is exact on all 613 level probes
  (official rejects 50 semantically equal pairs), rejects forged data-type
  rules and false theorems they would prove, and passes its own
  `derivecheck` build on every corpus input. It is stricter than the
  reference on export metadata (`all` groups, counts, omitted recursors).
- nanoda master accepts serialized recursor rules equal to the derived ones
  up to definitional equality, including structure eta: a minor nobody
  reaches (the inner recursor's major is a fieldless structure) may be
  anything. Forged rules that change a computed value are still refused.
- tenet (and nanoda master) need all four quotient constants declared:
  without `Quot.ind` tenet never reduces `Quot.lift` and rejects `funext`,
  nanoda master crashes. `corpus/real/slice-d1.ndjson` used to lack it (a
  slicing artefact; lean4export always emits all four) and now carries it.
- pestka and lean4lean both resolve re-bound intern ids first-binding-wins
  (`intern-table-shadowing`); con-* decline them, nanoda panics.
- `leanchecker --from-export` is the reference oracle: Pestka has exact
  parity with it on all 613 `corpus/probes/level-diff/` probes; lean4lean
  over-accepts 28 (folds `imax(u+1,1)→u+1` past Lean's def-eq).
- Serialized-field authority split (probed): official *re-derives* inductive
  metadata — `types[].all`, `numNested`, `numIndices`, `numParams`, `isRec`,
  `isReflexive` mutations are all accepted even when wrong — but *validates*
  `recs[].all` order. Pestka validates all of them (stricter than reference,
  ~74 officially-valid rejections); lean4lean/con-* derive all of them;
  nanoda derives `all`-as-set and misses the `recs[].all` order check.
- logos-kernel (`--check sem`) rejects structures whose sort is *maybe*
  Prop (`Sort u`, `imax`, `max u v`): no major-premise eta (`sem/whnf.rs:553`,
  `is_never_zero`) and no projections (`sem/types.rs:266`); lean4lean, nanoda
  and con-ron share it (`tools/eta_gen/README.md`). It also accepts `rec` on a
  variable of a large-eliminating Prop structure (as do Pestka, kefir, nanoclo,
  sokonanoda) and semantically equal levels official misses (full `≤`
  decision procedure, like nano-lean). Its parser is lenient: duplicate keys
  (first wins), leading zeros, and an expression id first bound beyond
  `2*len+1024` (sparse map) can be re-bound once the dense table catches up
  (`export.rs` `IdMap::insert`) — the `parser-strictness` campaign. Unsafe or
  partial definitions are checked against axiom placeholders, so a value that
  needs delta of itself or a sibling is refused (official accepts).
- logos-kernel does not validate quotient initialisation: it reserves no
  quotient names and `add_quot(Lift)` checks only that the `Quot` type exists
  (`dag/check.rs`), not that `Quot.mk` exists with `Kind::Quot(Ctor)`.  An
  ordinary axiom may therefore occupy the name `Quot.mk`, and both reducers
  (`dag/tc.rs` quot reduction, `dag/sem/whnf.rs::quot_reduce_rec`) fire
  `Quot.lift`/`Quot.ind` on any 3-argument application of that *name*.  This
  is a real soundness hole at the malformed-export boundary (not under a
  trusted Init, where the genuine `Quot.mk` already holds the name):
  `corpus/regressions/logos-quot-mk-kind-confusion-false.ndjson` adds only
  the semantically consistent axiom
  `Quot.mk {dummy} (r : Decidable True → Decidable True → Prop) : Decidable False → Quot r`
  (modelled by `fun _ => Quot.mk r (isTrue ⟨⟩)`), lifts the identity over
  `Quot.mk (isFalse id)`, and gets `tag bad ≡ false` for `bad : Decidable True`,
  hence `False` via `Bool.noConfusion`.  Dropping the `Quot.ind` record
  (no `quot_init`) makes logos reject `finalContradiction`, so acceptance
  depends on the bad reduction.  Expected verdict: reject (in the local
  matrix logos alone accepts; Arena's nanobruijn and tenet reportedly accept too).
  Reported as logicaffeine #39, Arena test PR #342.
- `findings` prints a `campaign × status-vector` signature rollup — use it
  to triage large stores before reading individual cases.
- `src/pestycyd/triage.toml` is the machine-readable form of the lessons
  above: once a divergence class is understood, add a narrow rule (prefer
  `sites`/`output`/`reference` over kernel names) so hunts stop surfacing
  it. Check a new rule against the archive (`.pestycyd/*/findings`) — it
  should explain the class and nothing else.
