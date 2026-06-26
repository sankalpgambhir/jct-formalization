# Jordan Curve Theorem Formalization

Lean 4 formalization of the Jordan curve theorem, reformalized from the Mizar
development.

## Credits and Sources

This project is based on the Mizar formalization of the Jordan curve theorem and should be
read as a Lean reconstruction of that development.

Primary source:

- Artur Kornilowicz, [Jordan Curve Theorem](https://fm.mizar.org/2005-13/pdf13-4/jordan.pdf),
  Formalized Mathematics 13(4), 481-491, 2005. MML identifier: `JORDAN`.
- Current MML HTML article: [`JORDAN: Jordan Curve Theorem`](https://mizar.uwb.edu.pl/version/current/html/jordan.html).
- Mizar project overview page for this development:
  [Mizar formalization of Jordan Curve Theorem](https://mizar.uwb.edu.pl/jordan/).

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
