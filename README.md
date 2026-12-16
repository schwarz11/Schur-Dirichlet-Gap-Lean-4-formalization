# Schur-Dirichlet Gap: Lean 4 formalization

Companion formalization for the preprint

> Z. Du, Z. Wang and P. Ren, *Removing the coherence hypothesis from multi-snapshot
> ESPRIT: a Schur-Dirichlet spectral gap*.

The repository machine-checks the algebraic core of the paper: the Schur-Dirichlet
gap inequality, the sharpness mechanism behind Proposition 1, and the exact Gram
identities of the fully coherent model. No `sorry` is used anywhere; every
theorem below depends only on the standard axioms `propext`,
`Classical.choice` and `Quot.sound` (see `AxiomCheck.lean`).

## What is formalized

| Paper statement | Lean declaration | File |
| --- | --- | --- |
| Lemma 2, equation (2): `A ∘ B ⪰ a·diag(B) + b·diag(A) − ab·1` | `schur_dirichlet_gap` | `SchurDirichletGap/Gap.lean` |
| Lemma 2, equation (4): unit-diagonal specialization | `schur_dirichlet_gap_unit_diag` | `SchurDirichletGap/Gap.lean` |
| `A ∘ D = (1−r)·diag(D) + r·D` for the equicorrelated family | `equicorrelated_hadamard` | `SchurDirichletGap/Sharpness.lean` |
| Proposition 1 mechanism: the gap difference is exactly `r·(D − δ·1)` | `equicorrelated_gap_difference` | `SchurDirichletGap/Sharpness.lean` |
| The bound holds for the equicorrelated family whenever `D − δ·1 ⪰ 0`, `r ≥ 0` | `equicorrelated_gap_difference_posSemidef` | `SchurDirichletGap/Sharpness.lean` |
| `E_ss S^* = ‖s‖² Ñ` and `S S^* = ‖s‖² I_L` | `ess_mul_smat_conj`, `smat_mul_smat_conj` | `SchurDirichletGap/Gram.lean` |
| Lemma 3, identity (18): `Y_ss = Z S + M` | `yss_eq` | `SchurDirichletGap/Gram.lean` |
| Lemma 3, orthogonality: `M S^* = 0` | `mmat_mul_smat_conj` | `SchurDirichletGap/Gram.lean` |
| Lemma 3, identity (19): `Y_ss Y_ss^* = ‖s‖² Z Z^* + M M^*` | `gram_identity` | `SchurDirichletGap/Gram.lean` |
| Lemma 3, equation (20), first half: `M M^* = E_ss E_ss^* − ‖s‖² Ñ Ñ^*` | `mmat_gram` | `SchurDirichletGap/Gram.lean` |

Lemma 2 is stated for an arbitrary pair of scalars `a`, `b` such that
`A − a·1 ⪰ 0` and `B − b·1 ⪰ 0`; taking `a = λ_min A` and `b = λ_min B`
recovers the statement of the paper. The Schur product theorem itself is
Mathlib's `Matrix.PosSemidef.hadamard`; the formalization supplies the
decomposition `A ∘ B − (a·diag B + b·diag A − ab·1) = (A − a·1) ∘ (B − b·1)`.

All matrix statements are proved over an arbitrary `RCLike` field, so the real
and complex cases are covered by the same proof.

## Scope

Not formalized: the scalar eigenvalue forms (3) and (4) of Lemma 2, which follow
from the Loewner statement by testing against unit vectors; the eigenvalue
equality `λ_min(A ∘ D) = (1−r) + rδ` of Proposition 1, for which the
formalization supplies the mechanism (`A ∘ D = (1−r)·1 + r·D` and the exact gap
difference `r·(D − δ·1)`); the expectation identity
`E[M M^*] = σ² L (T−1) I_m` in the second half of (20), which needs the noise
model; the deterministic perturbation bounds of the main theorem; and the
numerical experiments. The formalization covers the identities and inequalities
on which those results are built.

## Building

Toolchain: `leanprover/lean4:v4.37.0` (see `lean-toolchain`), with Mathlib
pinned to the tag `v4.37.0` in `lake-manifest.json`.

```bash
elan toolchain install leanprover/lean4:v4.37.0
lake exe cache get          # precompiled Mathlib oleans
lake build
```

To check the axiom footprint:

```bash
lake env lean AxiomCheck.lean
```

To build against a local Mathlib checkout instead of the pinned remote, create
`.lake/package-overrides.json` (untracked):

```json
{"schemaVersion": "1.3.0",
 "packages":
 [{"type": "path", "name": "mathlib", "scope": "leanprover-community",
   "inherited": false, "configFile": "lakefile.lean",
   "manifestFile": "lake-manifest.json", "dir": "../mathlib4", "copy": false}]}
```

## Contributions

The Lean 4 statements and proofs in this repository were produced with the AI
coding agent Codex CLI, driven by the MiniMax M4 and DeepSeek-V4.1-Flash-1017
models, working under the direction of the authors. Every proof is
machine-checked with Lean 4.37.0 and Mathlib v4.37.0, and no `sorry` is used.

## License

MIT, see `LICENSE`.
