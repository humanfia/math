/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Support/PathReferences.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Support/PathReferences.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/PathReferences.lean. Existing attributions are retained below.
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Interface

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support

open MeasureTheory Set

/-- The original path arrays, bundled without adding any hypothesis. -/
structure PathPackets (W : ℕ) where
  count : ℕ
  level : Fin count → ℕ
  parent : Fin count → Fin count
  world : Fin count → Fin W
  block : Fin count → ℕ
  center : Fin count → Plane
  slope : Fin count → Plane
  frame : Fin count → Matrix (Fin 2) (Fin 2) ℝ
  quad : Fin count → Quad
  assignment : Fin count → Set Line
  incidence : Fin count → Set Event
  terminalList : ℕ → Fin W → Observation → Finset (Fin count)

abbrev PathPackets.Valid {W : ℕ} (p : PathPackets W)
    (Nk L : ℝ) (ω : Fin W → ℝ) (ν : Fin W → Measure Line)
    (E : Fin W → Set Event) (B : Fin W → ℝ) (f : ℝ → ℝ)
    (κ₁ : ℝ) (m : ℕ) (s : ℕ → ℝ) (δ₀ : ℝ) (Mp Dp : ℕ) (σ : ℝ)
    (r : ℕ → ℝ) (T : ℕ → ℕ) (nw : ℕ → ℝ) (κ : ℝ) : Prop :=
  Path Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ p.count p.level
    p.parent p.world p.block p.center p.slope p.frame p.quad p.assignment
    p.incidence p.terminalList


end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support
