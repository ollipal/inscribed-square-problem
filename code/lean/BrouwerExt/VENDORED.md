# BrouwerExt: Brouwer's fixed point theorem in every dimension

- Source: https://github.com/math-xmum/Brouwer, by Yuwei Lyu and Kai Li ("Formalizing Scarf, Brouwer, and Nash in Lean", arXiv:2607.05987)
- Commit: 7ad618b835be4eec62dd38b8bb11c8764ae2da1d (20 November 2026)
- Licence: MIT, Copyright (c) 2025 Math_XMUM, see `LICENSE`.
- Lean and Mathlib there: v4.35.0; here: Lean v4.34.1, Mathlib `d13f23b`.
- Files (there `Gametheory/`, here `BrouwerExt/`): `Simplex.lean`, `Scarf.lean`, `PathComponents.lean`, `ScarfPath.lean`, `Brouwer.lean`,
  `Brouwer_product.lean`; these are all files that `Brouwer_Product` needs.
- Changes: `import Gametheory.X` became `import BrouwerExt.X`, and three lines about the source stand at the top of each file. Statements and proofs are
  unchanged, and the declarations keep their names.
