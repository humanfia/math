import Submission.Lib.K4NativeNormalProjection

/-! The normal-projection interface used by the original prepared-pair
integration. Its volume estimate is imported from the accepted shared
library K4NativeNormalProjection. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.NormalProjection

open MeasureTheory Set
open scoped ENNReal

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Base := EuclideanSpace ℝ (Fin 3)
abbrev visiblePoint := Submission.Lib.K4NativeNormalProjection.spatial

def project (n : Plane) (z : Base) : ℝ × ℝ := (z 0, inner ℝ (visiblePoint z) n)

theorem measurable_project (n : Plane) : Measurable (project n) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).measurable.prodMk
    (Submission.Lib.K4NativeNormalProjection.measurable_spatial.inner measurable_const)

private def identityFrame : Submission.Lib.K4ChartLifting.Frame where
  t₀ := 0
  q := 1
  c := 0
  u := 0
  D := 1

private theorem identityFrame_obsBase : identityFrame.obsBase = id := by
  funext x
  ext i
  fin_cases i <;> simp [Submission.Lib.K4ChartLifting.Frame.obsBase, identityFrame]

/-- A physical base ceiling gives an actual planar Lebesgue ceiling in
 every fixed unit-normal projection. The original measure is retained. -/
theorem normal_projection_cap (mu : Measure Base) (C : ENNReal) (K : ℝ)
    (hmu : mu ≤ C • volume) (hbounded : ∀ᵐ z ∂mu, ‖visiblePoint z‖ ≤ K)
    (n : Plane) (hn : ‖n‖ = 1) :
    mu.map (project n) ≤
      (C * ENNReal.ofReal (2 * K)) • ((volume : Measure ℝ).prod volume) := by
  have hbox : ∀ᵐ z ∂mu,
      ‖Submission.Lib.K4NativeNormalProjection.spatial (identityFrame.obsBase z)‖ ≤ K := by
    simpa only [identityFrame_obsBase, id_eq] using hbounded
  have hjac : |identityFrame.obsMatrix.det|⁻¹ = 1 := by
    rw [Submission.Lib.K4NativeNormalProjection.frame_jacobian]
    simp [identityFrame]
  have hh := Submission.Lib.K4NativeNormalProjection.native_normal_cap
    mu C hmu identityFrame (by simp [identityFrame]) (by simp [identityFrame]) n hn K hbox
  simp only [identityFrame_obsBase, id_eq, hjac, ENNReal.ofReal_one, mul_one] at hh
  exact hh

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.NormalProjection
