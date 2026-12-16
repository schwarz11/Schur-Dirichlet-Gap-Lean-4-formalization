/-
Copyright (c) 2026 Zhaohui Du, Zhenjie Wang, Pengxiang Ren. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import SchurDirichletGap.Gap
import SchurDirichletGap.Sharpness
import SchurDirichletGap.Gram

/-!
# Removing the coherence hypothesis from multi-snapshot ESPRIT

Lean 4 formalization accompanying

> Z. Du, Z. Wang and P. Ren, *Removing the coherence hypothesis from multi-snapshot
> ESPRIT: a Schur-Dirichlet spectral gap* (preprint, 2026).

## Contents

* `SchurDirichletGap.Gap` — Lemma 2, the Schur-Dirichlet gap in Loewner form
  (`schur_dirichlet_gap`) and its unit-diagonal specialization
  (`schur_dirichlet_gap_unit_diag`).
* `SchurDirichletGap.Sharpness` — the algebraic mechanism behind Proposition 1:
  for the equicorrelated family the gap difference is exactly `r·(D - δ·1)`
  (`equicorrelated_gap_difference`, `equicorrelated_gap_difference_posSemidef`).
* `SchurDirichletGap.Gram` — Lemma 3, the three exact identities of the fully
  coherent model (`yss_eq`, `gram_identity`, `mmat_gram`) together with the
  orthogonality `M S^* = 0` (`mmat_mul_smat_conj`).

Everything is stated over an arbitrary `RCLike` scalar field where possible, so
the real and complex cases are covered by the same proof.
-/
