# Seeds for Lean 4.38 (export format 3.2.0)

The official kernel of Lean 4.38 refuses format 3.1 inductive blocks for
their `isReflexive` key, so hunts against it need seeds in format 3.2.0.
Everything here is accepted by the `leanchecker` of Lean 4.38.0-rc1.

- `nested-indexed-iota`, `prop-rec-family` and `quot-universe-poly` are fresh
  exports of [`../good/lean/PestycydSeeds.lean`](../good/lean/PestycydSeeds.lean).
- The others are the files of the same name in `../good`, `../crossed` and
  `../real`, rewritten by `tools/upgrade_corpus.py`:

```bash
uv run --locked python tools/upgrade_corpus.py \
  --official $(dirname $(elan which lean))/leanchecker corpus/lean-4.38 corpus/good/*.ndjson
```

Some seeds have no counterpart, because Lean 4.38 changed the rules: `Acc`
and propositions whose proofs carry data no longer eliminate into data, so
exports with such a recursor (`acc2-*`, `iota-rose-mutual`, most of
`../crossed`) are invalid now. The old files stay for checkers that read
only format 3.1.
