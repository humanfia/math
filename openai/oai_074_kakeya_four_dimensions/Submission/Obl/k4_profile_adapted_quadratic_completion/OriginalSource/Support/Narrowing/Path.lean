/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Support/Narrowing/Path.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Support/Narrowing/Path.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/Narrowing/Path.lean. Existing attributions are retained below.
/- Adapted from this LOT tree, obligation o204, session x0749, commit
   1955092c3d4727495e5b2717738d1b879f8c062c, file Submission/Obl/k4_uniform_sampled_isotropic_branches/Native/Path.lean.
   Earlier o116/x0389 provenance is retained below. -/
/- Adapted from LOT obligation o116, branch x0389, commit e3859a9b;
   original file Submission/Obl/k4_isotropic_residual_candidates/Path.lean.
   Original comments and attributions are preserved below. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Interface

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Narrowing
open MeasureTheory Set

/-- The finite data of a path, before imposing its geometric and mass bounds. -/
structure PathData (W : ℕ) where
  r : ℕ → ℝ
  T : ℕ → ℕ
  nw : ℕ → ℝ
  κ : ℝ
  C : ℕ
  lev : Fin C → ℕ
  par : Fin C → Fin C
  γ : Fin C → Fin W
  j : Fin C → ℕ
  c : Fin C → EuclideanSpace ℝ (Fin 2)
  u : Fin C → EuclideanSpace ℝ (Fin 2)
  Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ
  R : Fin C → MvPolynomial (Fin 4) ℝ
  A : Fin C → Set (ℕ × (Fin 6 → ℝ))
  F : Fin C → Set ((ℕ × (Fin 6 → ℝ)) × ℝ)
  lst : ℕ → Fin W → (EuclideanSpace ℝ (Fin 3) × ℤ) → Finset (Fin C)

/-- The frozen path predicate, with its data packed into one structure. -/
def PathData.Valid {W : ℕ} (p : PathData W) (Nk L : ℝ) (ω : Fin W → ℝ)
    (ν : Fin W → Measure (ℕ × (Fin 6 → ℝ)))
    (E : Fin W → Set ((ℕ × (Fin 6 → ℝ)) × ℝ)) (B : Fin W → ℝ)
    (f : ℝ → ℝ) (κ₁ : ℝ) (m : ℕ) (s : ℕ → ℝ) (δ₀ : ℝ)
    (Mp Dp : ℕ) (σ : ℝ) : Prop :=
  path Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ p.r p.T p.nw p.κ
    p.C p.lev p.par p.γ p.j p.c p.u p.Q p.R p.A p.F p.lst


end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Narrowing
