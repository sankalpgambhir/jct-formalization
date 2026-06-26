# Jordan Curve Theorem Formalization

Lean 4 formalization work for the Jordan curve theorem, originally structured from the
Mizar development.

## Build

```bash
lake exe cache get
lake build
```

## Layout

- `Jord.lean`: root import.
- `Jord/Jordan.lean`: final theorem interface.
- `Jord/JordanProof.lean`: core theorem chain.
- `Jord/Defs`: shared definitions.
- `Jord/Lemmas`: supporting lemmas grouped by source article/theme.
- `scripts`: Mizar extraction and skeleton-generation utilities retained for provenance.
