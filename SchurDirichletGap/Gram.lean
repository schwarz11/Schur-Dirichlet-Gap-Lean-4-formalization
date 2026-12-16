/-
Copyright (c) 2026 Zhaohui Du, Zhenjie Wang, Pengxiang Ren. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Abel

/-!
# The coherent Gram identities

This file formalizes Lemma 3 of

> Z. Du, Z. Wang and P. Ren, *Removing the coherence hypothesis from multi-snapshot
> ESPRIT: a Schur-Dirichlet spectral gap* (preprint, 2026).

In the fully coherent model `a_{j,t} = b_j s_t` the smoothed data matrix
`Y_ss ∈ C^{m × TL}` satisfies the three exact identities

* `Y_ss = Z S + M` with `M S^* = 0`,
* `Y_ss Y_ss^* = ‖s‖² Z Z^* + M M^*`,
* `M M^* = E_ss E_ss^* − ‖s‖² Ñ Ñ^*`.

Here `Z = H + Ñ` is the Hankel matrix of the matched-filtered sequence
`ĥ = h + Ê s / ‖s‖²`, `S = I_L ⊗ s^*`, `Π = S^* S / ‖s‖²` is the orthogonal
projector onto `range(S^*)`, and `M = E_ss (I − Π)`.

The statements below are indexed by `Fin m`, `Fin L` and `Fin L × Fin T`, while
the underlying sequences are indexed by `ℕ`; this avoids any boundary
arithmetic in the Hankel structure `k + l`.
-/

open Matrix BigOperators

namespace SchurDirichletGap

noncomputable section Gram

variable {m L T : ℕ}

/-- The energy `‖s‖² = Σ_t |s_t|²` of the temporal waveform. -/
def normS2 (s : Fin T → ℂ) : ℂ := ∑ t, star (s t) * s t

lemma star_normS2 (s : Fin T → ℂ) : star (normS2 s) = normS2 s := by
  unfold normS2
  rw [star_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [star_mul, star_star]

/-- The matched-filtered noise `ê_k = (E s)_k / ‖s‖²`. -/
def ehat (s : Fin T → ℂ) (E : ℕ → Fin T → ℂ) (k : ℕ) : ℂ :=
  (∑ t, E k t * s t) / normS2 s

/-- The observation `y_{k,t} = h_k \bar s_t + E_{k,t}`. -/
def obs (s : Fin T → ℂ) (h : ℕ → ℂ) (E : ℕ → Fin T → ℂ) (k : ℕ) (t : Fin T) : ℂ :=
  h k * star (s t) + E k t

/-- The smoothed data matrix `Y_ss`, with entries `y_{k+l,t}`. -/
def Yss (s : Fin T → ℂ) (h : ℕ → ℂ) (E : ℕ → Fin T → ℂ) :
    Matrix (Fin m) (Fin L × Fin T) ℂ :=
  Matrix.of fun k p => obs s h E ((k : ℕ) + (p.1 : ℕ)) p.2

/-- The smoothed noise matrix `E_ss`, with entries `E_{k+l,t}`. -/
def Ess (E : ℕ → Fin T → ℂ) : Matrix (Fin m) (Fin L × Fin T) ℂ :=
  Matrix.of fun k p => E ((k : ℕ) + (p.1 : ℕ)) p.2

/-- The Hankel matrix `H` of the signal sequence `h`. -/
def Hmat (h : ℕ → ℂ) : Matrix (Fin m) (Fin L) ℂ :=
  Matrix.of fun k l => h ((k : ℕ) + (l : ℕ))

/-- The Hankel matrix `Ñ` of the matched-filtered noise. -/
def ZN (s : Fin T → ℂ) (E : ℕ → Fin T → ℂ) : Matrix (Fin m) (Fin L) ℂ :=
  Matrix.of fun k l => ehat s E ((k : ℕ) + (l : ℕ))

/-- `Z = H + Ñ`. -/
def Zmat (s : Fin T → ℂ) (h : ℕ → ℂ) (E : ℕ → Fin T → ℂ) : Matrix (Fin m) (Fin L) ℂ :=
  Hmat h + ZN s E

/-- `S = I_L ⊗ s^*`, i.e. `S_{l,(l',t)} = δ_{l,l'} \bar s_t`. -/
def Smat (s : Fin T → ℂ) : Matrix (Fin L) (Fin L × Fin T) ℂ :=
  Matrix.of fun l p => if l = p.1 then star (s p.2) else 0

/-- The orthogonal projector `Π = S^* S / ‖s‖²` onto `range(S^*)`. -/
def Proj (s : Fin T → ℂ) : Matrix (Fin L × Fin T) (Fin L × Fin T) ℂ :=
  (normS2 s)⁻¹ • (Matrix.conjTranspose (Smat s) * Smat s)

/-- The fluctuation matrix `M = E_ss (I − Π)`. -/
def Mmat (s : Fin T → ℂ) (E : ℕ → Fin T → ℂ) : Matrix (Fin m) (Fin L × Fin T) ℂ :=
  Ess E * (1 - Proj s)

/-! ### Entry formulas -/

@[simp] lemma Ess_apply (E : ℕ → Fin T → ℂ) (k : Fin m) (p : Fin L × Fin T) :
    Ess E k p = E ((k : ℕ) + (p.1 : ℕ)) p.2 := rfl

@[simp] lemma Yss_apply (s : Fin T → ℂ) (h : ℕ → ℂ) (E : ℕ → Fin T → ℂ)
    (k : Fin m) (p : Fin L × Fin T) :
    Yss s h E k p = obs s h E ((k : ℕ) + (p.1 : ℕ)) p.2 := rfl

@[simp] lemma Hmat_apply (h : ℕ → ℂ) (k : Fin m) (l : Fin L) :
    Hmat h k l = h ((k : ℕ) + (l : ℕ)) := rfl

@[simp] lemma ZN_apply (s : Fin T → ℂ) (E : ℕ → Fin T → ℂ) (k : Fin m) (l : Fin L) :
    ZN s E k l = ehat s E ((k : ℕ) + (l : ℕ)) := rfl

@[simp] lemma Smat_apply (s : Fin T → ℂ) (l : Fin L) (p : Fin L × Fin T) :
    Smat s l p = if l = p.1 then star (s p.2) else 0 := rfl

@[simp] lemma Smat_conjTranspose_apply (s : Fin T → ℂ) (p : Fin L × Fin T) (l : Fin L) :
    Matrix.conjTranspose (Smat s) p l = if l = p.1 then s p.2 else 0 := by
  simp only [Matrix.conjTranspose_apply, Smat_apply]
  by_cases h : l = p.1
  · simp [h]
  · simp [h]

/-! ### The identities -/

/-- `E_ss S^* = ‖s‖² Ñ`: the part of the smoothed noise aligned with the temporal
waveform is exactly the Hankel matrix of the matched-filtered noise. -/
theorem ess_mul_smat_conj (s : Fin T → ℂ) (E : ℕ → Fin T → ℂ) (hs : normS2 s ≠ 0) :
    Ess (m := m) (L := L) E * Matrix.conjTranspose (Smat (T := T) s)
      = normS2 s • ZN (m := m) (L := L) s E := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : (∑ p : Fin L × Fin T, Ess E k p * Matrix.conjTranspose (Smat s) p l)
      = ∑ p : Fin L × Fin T,
          E ((k : ℕ) + (p.1 : ℕ)) p.2 * (if l = p.1 then s p.2 else 0) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp
  rw [h1, Fintype.sum_prod_type]
  have h2 : (∑ x : Fin L, ∑ t : Fin T,
        E ((k : ℕ) + (x : ℕ)) t * (if l = x then s t else 0))
      = ∑ t : Fin T, E ((k : ℕ) + (l : ℕ)) t * s t := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h3 : (∑ x : Fin L, E ((k : ℕ) + (x : ℕ)) t * (if l = x then s t else 0))
        = ∑ x : Fin L, (if l = x then E ((k : ℕ) + (x : ℕ)) t * s t else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_ite, mul_zero]
    rw [h3, Finset.sum_ite_eq]
    simp
  rw [h2]
  simp only [ZN_apply, ehat]
  exact (mul_div_cancel₀ _ hs).symm

/-- `S S^* = ‖s‖² I_L`. -/
theorem smat_mul_smat_conj (s : Fin T → ℂ) :
    Smat (L := L) (T := T) s * Matrix.conjTranspose (Smat (L := L) (T := T) s)
      = normS2 s • (1 : Matrix (Fin L) (Fin L) ℂ) := by
  ext l l'
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hterm : ∀ p : Fin L × Fin T, Smat s l p * Matrix.conjTranspose (Smat s) p l'
      = (if l = p.1 then star (s p.2) else 0) * (if l' = p.1 then s p.2 else 0) := by
    intro p
    simp
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  by_cases h : l = l'
  · subst h
    have hinner : ∀ x : Fin L,
        (∑ t : Fin T, (if l = x then star (s t) else 0) * (if l = x then s t else 0))
          = if l = x then normS2 s else 0 := by
      intro x
      by_cases hx : l = x
      · subst hx
        simp [normS2]
      · simp [hx]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq]
    simp [normS2]
  · have hinner : ∀ x : Fin L,
        (∑ t : Fin T, (if l = x then star (s t) else 0) * (if l' = x then s t else 0)) = 0 := by
      intro x
      by_cases hx : l = x
      · subst hx
        simp [Ne.symm h]
      · simp [hx]
    simp_rw [hinner]
    simp [h]

/-- `E_ss Π = Ñ S`, so that `M = E_ss − Ñ S`. -/
theorem ess_mul_proj (s : Fin T → ℂ) (E : ℕ → Fin T → ℂ) (hs : normS2 s ≠ 0) :
    Ess (m := m) (L := L) E * Proj (L := L) (T := T) s
      = ZN (m := m) (L := L) s E * Smat (L := L) (T := T) s := by
  unfold Proj
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ess_mul_smat_conj s E hs, Matrix.smul_mul,
    smul_smul, inv_mul_cancel₀ hs, one_smul]

theorem mmat_eq (s : Fin T → ℂ) (E : ℕ → Fin T → ℂ) (hs : normS2 s ≠ 0) :
    Mmat (m := m) (L := L) s E
      = Ess (m := m) (L := L) E - ZN (m := m) (L := L) s E * Smat (L := L) (T := T) s := by
  unfold Mmat
  rw [Matrix.mul_sub, Matrix.mul_one, ess_mul_proj s E hs]

/-- **Lemma 3, identity (18)**: `Y_ss = Z S + M`. -/
theorem yss_eq (s : Fin T → ℂ) (h : ℕ → ℂ) (E : ℕ → Fin T → ℂ) (hs : normS2 s ≠ 0) :
    Yss (m := m) (L := L) s h E
      = Zmat (m := m) (L := L) s h E * Smat (L := L) (T := T) s
        + Mmat (m := m) (L := L) s E := by
  rw [mmat_eq s E hs]
  have hsplit : Zmat (m := m) (L := L) s h E * Smat (L := L) (T := T) s
        + (Ess (m := m) (L := L) E - ZN (m := m) (L := L) s E * Smat (L := L) (T := T) s)
      = Hmat (m := m) (L := L) h * Smat (L := L) (T := T) s + Ess (m := m) (L := L) E := by
    unfold Zmat
    rw [Matrix.add_mul]
    abel
  rw [hsplit]
  ext k p
  simp only [Matrix.add_apply, Matrix.mul_apply, Yss_apply, obs, Ess_apply, Hmat_apply,
    Smat_apply]
  have hsum : (∑ l' : Fin L, h ((k : ℕ) + (l' : ℕ)) * (if l' = p.1 then star (s p.2) else 0))
      = h ((k : ℕ) + (p.1 : ℕ)) * star (s p.2) := by
    have h3 : (∑ l' : Fin L, h ((k : ℕ) + (l' : ℕ)) * (if l' = p.1 then star (s p.2) else 0))
        = ∑ l' : Fin L, (if l' = p.1 then h ((k : ℕ) + (l' : ℕ)) * star (s p.2) else 0) := by
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [mul_ite, mul_zero]
    rw [h3, Finset.sum_ite_eq']
    simp
  rw [hsum]

/-- **Lemma 3, orthogonality**: `M S^* = 0`. -/
theorem mmat_mul_smat_conj (s : Fin T → ℂ) (E : ℕ → Fin T → ℂ) (hs : normS2 s ≠ 0) :
    Mmat (m := m) (L := L) s E * Matrix.conjTranspose (Smat (L := L) (T := T) s) = 0 := by
  rw [mmat_eq s E hs, Matrix.sub_mul, ess_mul_smat_conj s E hs, Matrix.mul_assoc,
    smat_mul_smat_conj s, Matrix.mul_smul, Matrix.mul_one, sub_self]

/-- **Lemma 3, identity (19)**: `Y_ss Y_ss^* = ‖s‖² Z Z^* + M M^*`. -/
theorem gram_identity (s : Fin T → ℂ) (h : ℕ → ℂ) (E : ℕ → Fin T → ℂ) (hs : normS2 s ≠ 0) :
    Yss (m := m) (L := L) s h E * Matrix.conjTranspose (Yss (m := m) (L := L) s h E)
      = normS2 s • (Zmat (m := m) (L := L) s h E
          * Matrix.conjTranspose (Zmat (m := m) (L := L) s h E))
        + Mmat (m := m) (L := L) s E * Matrix.conjTranspose (Mmat (m := m) (L := L) s E) := by
  set Z := Zmat (m := m) (L := L) s h E
  set S := Smat (L := L) (T := T) s
  set M := Mmat (m := m) (L := L) s E
  have hM : M * Matrix.conjTranspose S = 0 := mmat_mul_smat_conj s E hs
  have hSM : S * Matrix.conjTranspose M = 0 := by
    have h := congrArg Matrix.conjTranspose hM
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] using h
  have hS : S * Matrix.conjTranspose S = normS2 s • (1 : Matrix (Fin L) (Fin L) ℂ) :=
    smat_mul_smat_conj s
  rw [yss_eq s h E hs]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  have t1 : Z * S * (Matrix.conjTranspose S * Matrix.conjTranspose Z)
      = normS2 s • (Z * Matrix.conjTranspose Z) := by
    rw [Matrix.mul_assoc Z S, ← Matrix.mul_assoc S (Matrix.conjTranspose S), hS,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  have t2 : Z * S * Matrix.conjTranspose M = 0 := by
    rw [Matrix.mul_assoc Z S (Matrix.conjTranspose M), hSM, Matrix.mul_zero]
  have t3 : M * (Matrix.conjTranspose S * Matrix.conjTranspose Z) = 0 := by
    rw [← Matrix.mul_assoc, hM, Matrix.zero_mul]
  rw [t1, t2, t3]
  abel

/-- **Lemma 3, identity (20)**: `M M^* = E_ss E_ss^* − ‖s‖² Ñ Ñ^*`. -/
theorem mmat_gram (s : Fin T → ℂ) (E : ℕ → Fin T → ℂ) (hs : normS2 s ≠ 0) :
    Mmat (m := m) (L := L) s E * Matrix.conjTranspose (Mmat (m := m) (L := L) s E)
      = Ess (m := m) (L := L) E * Matrix.conjTranspose (Ess (m := m) (L := L) E)
        - normS2 s • (ZN (m := m) (L := L) s E
            * Matrix.conjTranspose (ZN (m := m) (L := L) s E)) := by
  set S := Smat (L := L) (T := T) s
  set N := ZN (m := m) (L := L) s E
  set X := Ess (m := m) (L := L) E
  have hXS : X * Matrix.conjTranspose S = normS2 s • N := ess_mul_smat_conj s E hs
  have hSX : S * Matrix.conjTranspose X = normS2 s • Matrix.conjTranspose N := by
    have h := congrArg Matrix.conjTranspose hXS
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_normS2] using h
  have hSS : S * Matrix.conjTranspose S = normS2 s • (1 : Matrix (Fin L) (Fin L) ℂ) :=
    smat_mul_smat_conj s
  rw [mmat_eq s E hs]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
  have u1 : X * (Matrix.conjTranspose S * Matrix.conjTranspose N)
      = normS2 s • (N * Matrix.conjTranspose N) := by
    rw [← Matrix.mul_assoc, hXS, Matrix.smul_mul]
  have u2 : N * S * Matrix.conjTranspose X = normS2 s • (N * Matrix.conjTranspose N) := by
    rw [Matrix.mul_assoc N S (Matrix.conjTranspose X), hSX, Matrix.mul_smul]
  have u3 : N * S * (Matrix.conjTranspose S * Matrix.conjTranspose N)
      = normS2 s • (N * Matrix.conjTranspose N) := by
    rw [Matrix.mul_assoc N S, ← Matrix.mul_assoc S (Matrix.conjTranspose S), hSS,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  rw [u1, u2, u3]
  abel

end Gram

end SchurDirichletGap
