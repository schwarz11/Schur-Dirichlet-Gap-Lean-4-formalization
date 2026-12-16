/-
Copyright (c) 2026 Zhaohui Du, Zhenjie Wang, Pengxiang Ren. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Order

set_option linter.unusedSectionVars false

/-!
# Sharpness of the gap on the equicorrelated family

This file formalizes the algebraic content of Proposition 1 of

> Z. Du, Z. Wang and P. Ren, *Removing the coherence hypothesis from multi-snapshot
> ESPRIT: a Schur-Dirichlet spectral gap* (preprint, 2026).

For the equicorrelated amplitude covariance `A = (1-r)·1 + r·11^*` and a matrix
`D` with unit diagonal (the Dirichlet kernel matrix `D_L` has `D_L(i,i) = 1`),

* `A ∘ D = (1-r)·diag(D) + r·D = (1-r)·1 + r·D`, and
* the difference in Lemma 2 for this family is *exactly* `r·(D - δ·1)`.

The second identity is the mechanism behind the sharpness statement: the Schur
term `A₀ ∘ B₀` of the proof of Lemma 2 collapses to `r·(D - δ·1)`, because the
all-ones matrix is a neutral element for the Hadamard product.
-/

open Matrix
open scoped ComplexOrder

namespace SchurDirichletGap

section Sharpness

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The all-ones matrix `11^*`. -/
def ones : Matrix n n 𝕜 := Matrix.of fun _ _ => 1

@[simp] lemma ones_apply (i j : n) : (ones : Matrix n n 𝕜) i j = 1 := rfl

/-- The all-ones matrix is a neutral element for the Hadamard product. -/
@[simp] lemma hadamard_ones (A : Matrix n n 𝕜) : Matrix.hadamard ones A = A := by
  ext i j; simp [ones]

@[simp] lemma ones_hadamard (A : Matrix n n 𝕜) : Matrix.hadamard A ones = A := by
  ext i j; simp [ones]

/-- The equicorrelated amplitude covariance `A = (1-r)·1 + r·11^*`. -/
def equicorrelated (r : 𝕜) : Matrix n n 𝕜 := (1 - r) • (1 : Matrix n n 𝕜) + r • ones

/-- `A ∘ D = (1-r)·diag(D) + r·D` for the equicorrelated family. -/
theorem equicorrelated_hadamard (D : Matrix n n 𝕜) (r : 𝕜) :
    Matrix.hadamard (equicorrelated r) D = (1 - r) • diagonal D.diag + r • D := by
  unfold equicorrelated
  rw [Matrix.add_hadamard, Matrix.smul_hadamard, Matrix.smul_hadamard,
    Matrix.one_hadamard, hadamard_ones]

/-- If `D` has unit diagonal, `A ∘ D = (1-r)·1 + r·D`. -/
theorem equicorrelated_hadamard_unit_diag (D : Matrix n n 𝕜) (r : 𝕜) (hD : ∀ i, D i i = 1) :
    Matrix.hadamard (equicorrelated r) D = (1 - r) • (1 : Matrix n n 𝕜) + r • D := by
  rw [equicorrelated_hadamard]
  have h1 : diagonal D.diag = (1 : Matrix n n 𝕜) := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.diag_apply, Matrix.one_apply, hD]
  rw [h1]

/-- **Sharpness mechanism** (Proposition 1).  For the equicorrelated family with a
unit-diagonal `D`, the difference between `A ∘ D` and the lower bound of Lemma 2
is exactly `r·(D - δ·1)`: the Schur term `A₀ ∘ B₀` collapses to `r·(D - δ·1)`. -/
theorem equicorrelated_gap_difference (D : Matrix n n 𝕜) (r δ : 𝕜) (hD : ∀ i, D i i = 1) :
    Matrix.hadamard (equicorrelated r) D -
        (δ • diagonal (equicorrelated r).diag + (1 - r) • diagonal D.diag -
          ((1 - r) * δ) • (1 : Matrix n n 𝕜))
      = r • (D - δ • (1 : Matrix n n 𝕜)) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.hadamard_apply,
    Matrix.diagonal_apply, Matrix.diag_apply, Matrix.one_apply, equicorrelated,
    ones_apply, smul_eq_mul, hD]
  by_cases hij : i = j
  · subst hij
    simp [hD]
    ring
  · simp [hij]

/-- Consequently the bound of Lemma 2 holds for the equicorrelated family as soon
as `D - δ·1` is positive semidefinite and `r` is nonnegative; the bound is
attained exactly when the Schur term `r·(D - δ·1)` vanishes. -/
theorem equicorrelated_gap_difference_posSemidef (D : Matrix n n 𝕜) (r δ : 𝕜)
    (hD : ∀ i, D i i = 1) (hδ : (D - δ • (1 : Matrix n n 𝕜)).PosSemidef) (hr : 0 ≤ r) :
    (Matrix.hadamard (equicorrelated r) D -
        (δ • diagonal (equicorrelated r).diag + (1 - r) • diagonal D.diag -
          ((1 - r) * δ) • (1 : Matrix n n 𝕜))).PosSemidef := by
  rw [equicorrelated_gap_difference D r δ hD]
  exact hδ.smul hr

end Sharpness

end SchurDirichletGap
