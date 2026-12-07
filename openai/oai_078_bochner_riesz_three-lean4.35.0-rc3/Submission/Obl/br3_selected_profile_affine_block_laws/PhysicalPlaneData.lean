/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PhysicalPlaneData.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PhysicalPlaneData.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalAmbient
import Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticAssembly

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Set MeasureTheory Filter
open scoped Topology
open AnalyticCertificate

namespace AmbientPresentation

variable {m γ β τ : ℝ} {g : (Fin 5 → ℝ) → ℝ} (A : AmbientPresentation m g τ)

/-- The physical profile supplies every geometric field of the analytic
assembly. Only contact and the finite-projection rate rules enter here
as construction-specific assumptions. -/
noncomputable def toPlaneData (hm : 0 < m) (Kp : NNReal) (b S : ℝ → ℝ)
    (hblip : LipschitzWith Kp b) (hSlip : LipschitzWith Kp S)
    (hrange : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ b u ∧ b u + (1 + m) * u ≤ 1 + m)
    (hderiv : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      0 ≤ -deriv b u ∧ -deriv b u ≤ 1 + m ∧ 0 < deriv S u ∧ deriv S u ≤ 1)
    (hobstacle : ∀ q ∈ strip, 0 ≤ q.1 → q.1 + (1 + m) * q.2 ≤ 1 + m →
      2 * q.1 + (1 - γ) * m * q.2 + 2 * S q.2 - β * q.2 ≤ planePotential m g τ q)
    (hcontact : ∀ u ∈ Ioo (0 : ℝ) 1,
      planePotential m g τ (b u, u) = 2 * b u + (1 - γ) * m * u + 2 * S u - β * u)
    (hgain : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → t ≤ m * u →
      γ * t ≤ incrementX g (matchedAperturePoint m (b u) u) t)
    (hrates : ∀ᵐ q ∂volume.restrict strip, 0 < q.1 → q.1 + (1 + m) * q.2 < 1 + m →
      ∀ (a : Fin A.σ.n → ℝ) (D : ℝ), IsBlowup A.σ A.f (A.σ.plane q) a D →
        ClosureIneqs m (deriv S q.2) (A.σ.certRate a)) : PlaneData γ β m A.σ where
  K := A.K
  f := A.f
  lip := A.lip
  inc := A.inc
  mix := A.mix
  Kp := Kp
  b := b
  S := S
  lip_b := hblip
  lip_S := hSlip
  τ := 0
  b_range := hrange
  deriv_ae := hderiv
  obstacle := by simpa only [sub_zero, A.plane_eq] using hobstacle
  contact := by simpa only [sub_zero, A.plane_eq] using hcontact
  xgain := by
    intro u hu
    refine ⟨m * u, mul_pos hm hu.1, ?_⟩
    intro t ht htu
    rw [A.X_eq]
    exact hgain u hu t ht htu
  rates := hrates

end AmbientPresentation

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
