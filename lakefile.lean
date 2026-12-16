import Lake
open Lake DSL

package «schur-dirichlet-gap» where
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- Mathlib is pinned to the tag `v4.37.0`, matching `lean-toolchain`.
To build against a local checkout instead, add an entry for `mathlib` to
`.lake/package-overrides.json` (this file is not tracked by git). -/
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.0"

@[default_target]
lean_lib «SchurDirichletGap»
