import Submission.Obl.iharm_rescaled_limit_equation.AffineTransfer
import Submission.Obl.iharm_rescaled_limit_equation.Domain

open Filter Set Topology

namespace Submission.Obl.iharm_rescaled_limit_equation

open Submission.Seed.IHarm

/-- The particular linear map in the frozen normalization has the inner product
identity required by the affine transfer. -/
lemma rescaled_subsolutions_via_inner {m : ℕ}
    {U : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {z : EuclideanSpace ℝ (Fin (m + 1))} {r l c : ℝ}
    {Q : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
    {v : EuclideanSpace ℝ (Fin m) × ℝ → ℝ}
    (hU : IsInfinityHarmonic (Metric.ball 0 1) U)
    (hr : 0 < r) (hl : 0 < l) (hc : 0 < c)
    (hQ : ∀ x t, ‖Q (x, t)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2)
    (hv : ∀ x t, U (z + r • Q (Real.sqrt l • x, t)) =
      U z + r * c * (t + l * v (x, t))) :
    let Ω := (fun w : EuclideanSpace ℝ (Fin m) × ℝ =>
      z + r • Q (Real.sqrt l • w.1, w.2)) ⁻¹' Metric.ball 0 1
    ContinuousOn v Ω ∧ IsDirSubsolution (direction l) Ω v ∧
      IsDirSubsolution (fun L => direction l (-L)) Ω (fun w => -v w) := by
  let S : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin m))
      (Units.mk0 (Real.sqrt l) (Real.sqrt_pos.mpr hl).ne')
  let R : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin (m + 1)))
      (Units.mk0 r hr.ne')
  let M := ((S.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans Q).trans R
  have hMapp (w : EuclideanSpace ℝ (Fin m) × ℝ) :
      M w = r • Q (Real.sqrt l • w.1, w.2) := rfl
  have hMinner (X Y : EuclideanSpace ℝ (Fin m) × ℝ) :
      inner ℝ (M X) (M Y) = r ^ 2 * (l * inner ℝ X.1 Y.1 + X.2 * Y.2) := by
    simp only [hMapp, real_inner_smul_left, real_inner_smul_right,
      inner_coordinates_of_norm_sq Q hQ]
    calc
      r * (r * (Real.sqrt l * (Real.sqrt l * inner ℝ X.1 Y.1) + X.2 * Y.2)) =
        r ^ 2 * ((Real.sqrt l) ^ 2 * inner ℝ X.1 Y.1 + X.2 * Y.2) := by ring
      _ = _ := by rw [Real.sq_sqrt hl.le]
  have hvM (w : EuclideanSpace ℝ (Fin m) × ℝ) :
      U (M w + z) = U z + r * c * (w.2 + l * v w) := by
    simpa only [hMapp, add_comm] using hv w.1 w.2
  have hp := normalized_subsolutions_of_inner U z r l c M v hU hr hl hc hMinner hvM
  have hdom : ((fun w => M w + z) ⁻¹' Metric.ball 0 1) =
      ((fun w : EuclideanSpace ℝ (Fin m) × ℝ =>
        z + r • Q (Real.sqrt l • w.1, w.2)) ⁻¹' Metric.ball 0 1) := by
    congr 1
    funext w
    rw [hMapp]
    exact add_comm _ _
  rw [hdom] at hp
  exact ⟨normalized_continuousOn U z r l c Q v hU.1 hr hl hc hv _ (fun w hw => hw), hp⟩

end Submission.Obl.iharm_rescaled_limit_equation
