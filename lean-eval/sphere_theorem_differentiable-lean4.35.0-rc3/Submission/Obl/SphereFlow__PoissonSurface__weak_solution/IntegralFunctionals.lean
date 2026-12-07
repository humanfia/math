import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.LpTools

open MeasureTheory Filter Topology Set

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

section Pairing
variable {X V W : Type*} [MeasurableSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {μ : Measure X}

/-- Integration against an `L²` coefficient, as a bounded linear functional. -/
noncomputable def l2IntegralAgainst (B : V →L[ℝ] W →L[ℝ] ℝ)
    {w : X → W} (hw : MemLp w 2 μ) : Lp V 2 μ →L[ℝ] ℝ :=
  (B.lpPairing μ 2 2).flip (hw.toLp w)

lemma l2IntegralAgainst_eq (B : V →L[ℝ] W →L[ℝ] ℝ)
    {w : X → W} (hw : MemLp w 2 μ) (v : Lp V 2 μ) :
    l2IntegralAgainst B hw v = ∫ x, B (v x) (w x) ∂μ := by
  rw [l2IntegralAgainst, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [hx]

lemma l2IntegralAgainst_eq_of_ae (B : V →L[ℝ] W →L[ℝ] ℝ)
    {w : X → W} (hw : MemLp w 2 μ) (v : Lp V 2 μ) {f : X → V}
    (hv : (v : X → V) =ᵐ[μ] f) :
    l2IntegralAgainst B hw v = ∫ x, B (f x) (w x) ∂μ := by
  rw [l2IntegralAgainst_eq]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx]

end Pairing

/-- Restricting an integral to a set containing the support changes nothing. -/
lemma integral_restrict_of_support {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}
    {K : Set X} (hK : MeasurableSet K) {f : X → F} (hf : Function.support f ⊆ K) :
    ∫ x, f x ∂μ.restrict K = ∫ x, f x ∂μ := by
  rw [← integral_indicator hK]
  congr 1
  exact indicator_eq_self.mpr hf

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
