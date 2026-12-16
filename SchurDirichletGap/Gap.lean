/-
Copyright (c) 2026 Zhaohui Du, Zhenjie Wang, Pengxiang Ren. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Order

set_option linter.unusedSectionVars false

/-!
# The Schur-Dirichlet gap

This file formalizes Lemma 2 of

> Z. Du, Z. Wang and P. Ren, *Removing the coherence hypothesis from multi-snapshot
> ESPRIT: a Schur-Dirichlet spectral gap* (preprint, 2026).

The lemma states that for Hermitian positive semidefinite matrices `A`, `B` with
smallest eigenvalues `λ_a`, `λ_b`,

`A ∘ B ⪰ λ_a · diag(B) + λ_b · diag(A) - λ_a λ_b · 1`,

and in particular, when `B` has unit diagonal,

`A ∘ B ⪰ λ_a (1 - λ_b) · 1 + λ_b · diag(A)`.

Here `⪰` is the Loewner order on matrices and `∘` is the Hadamard (entrywise)
product.  We formalize the statement for an arbitrary pair of real numbers
`a`, `b` such that `A - a·1` and `B - b·1` are positive semidefinite; taking
`a = λ_min A` and `b = λ_min B` gives the lemma as stated in the paper.
-/

open Matrix
open scoped ComplexOrder

namespace SchurDirichletGap

section Gap

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **Schur-Dirichlet gap, Loewner form** (Lemma 2, equation (2) of the paper).

If `A - a·1` and `B - b·1` are positive semidefinite, then the Hadamard product
`A ∘ B` dominates `a·diag(B) + b·diag(A) - a·b·1`. -/
theorem schur_dirichlet_gap (A B : Matrix n n 𝕜) (a b : ℝ)
    (hA : (A - (a : 𝕜) • (1 : Matrix n n 𝕜)).PosSemidef)
    (hB : (B - (b : 𝕜) • (1 : Matrix n n 𝕜)).PosSemidef) :
    (Matrix.hadamard A B -
      ((a : 𝕜) • diagonal B.diag + (b : 𝕜) • diagonal A.diag -
        ((a : 𝕜) * (b : 𝕜)) • (1 : Matrix n n 𝕜))).PosSemidef := by
  have hkey :
      Matrix.hadamard A B -
        ((a : 𝕜) • diagonal B.diag + (b : 𝕜) • diagonal A.diag -
          ((a : 𝕜) * (b : 𝕜)) • (1 : Matrix n n 𝕜))
      = Matrix.hadamard (A - (a : 𝕜) • (1 : Matrix n n 𝕜))
          (B - (b : 𝕜) • (1 : Matrix n n 𝕜)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.hadamard_apply, Matrix.diagonal_apply, Matrix.diag_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  rw [hkey]
  exact hA.hadamard hB

/-- **Schur-Dirichlet gap for a unit-diagonal factor** (Lemma 2, equation (4)).

If `B` has unit diagonal (this is the case of the Dirichlet kernel matrix
`D_L`), the bound reads `A ∘ B ⪰ a (1 - b) · 1 + b · diag(A)`. -/
theorem schur_dirichlet_gap_unit_diag (A B : Matrix n n 𝕜) (a b : ℝ)
    (hA : (A - (a : 𝕜) • (1 : Matrix n n 𝕜)).PosSemidef)
    (hB : (B - (b : 𝕜) • (1 : Matrix n n 𝕜)).PosSemidef)
    (hdiag : ∀ i, B i i = 1) :
    (Matrix.hadamard A B -
      (((a * (1 - b) : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) + (b : 𝕜) • diagonal A.diag)).PosSemidef := by
  have h := schur_dirichlet_gap A B a b hA hB
  have hkey :
      (a : 𝕜) • diagonal B.diag + (b : 𝕜) • diagonal A.diag -
          ((a : 𝕜) * (b : 𝕜)) • (1 : Matrix n n 𝕜)
        = ((a * (1 - b) : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) + (b : 𝕜) • diagonal A.diag := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.diag_apply, Matrix.one_apply, smul_eq_mul, hdiag]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  rwa [hkey] at h

end Gap

end SchurDirichletGap
