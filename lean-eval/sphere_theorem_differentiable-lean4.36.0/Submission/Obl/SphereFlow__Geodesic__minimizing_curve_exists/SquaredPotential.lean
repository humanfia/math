import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.PotentialCalculus
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.LocalPotential

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M]

/-- A smooth squared radial potential satisfying Gauss' gradient identity provides the sharp
local lower bound for Riemannian distance. -/
theorem sqrt_potential_le_dist
    {U : Set M} (hU : IsOpen U) {S : M → ℝ}
    (hS : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ S U)
    (hgrad : ∀ z ∈ U, ∃ ξ : TangentSpace I z,
      S z = ‖ξ‖ ^ 2 ∧ ∀ w : TangentSpace I z, mvfderiv I S z w = 2 * inner ℝ ξ w)
    (x : M) (hx : x ∈ U) (hSx : S x = 0) {r : ℝ} (hball : Metric.ball x r ⊆ U)
    {y : M} (hy : y ∈ U) (hyr : Real.sqrt (S y) ≤ r) :
    Real.sqrt (S y) ≤ dist x y := by
  have hS0 (z : M) (hz : z ∈ U) : 0 ≤ S z := by
    obtain ⟨ξ, hξ, _⟩ := hgrad z hz
    rw [hξ]
    positivity
  apply le_of_forall_pos_le_add
  intro ε hε
  let F : M → ℝ := fun z => Real.sqrt (S z + ε ^ 2)
  have hF : ContMDiffOn I 𝓘(ℝ, ℝ) 1 F U :=
    (contMDiffOn_regularized_sqrt hU hS hS0 hε).of_le (by simp)
  have hdF (z : M) (hz : z ∈ U) (w : TangentSpace I z) : ‖mvfderiv I F z w‖ ≤ ‖w‖ := by
    obtain ⟨ξ, hξ, hdξ⟩ := hgrad z hz
    have hpos : 0 < S z + ε ^ 2 := add_pos_of_nonneg_of_pos (hS0 z hz) (sq_pos_of_pos hε)
    have hspos : 0 < Real.sqrt (S z + ε ^ 2) := Real.sqrt_pos.mpr hpos
    have hnormξ : ‖ξ‖ ≤ Real.sqrt (S z + ε ^ 2) := by
      calc
        ‖ξ‖ = Real.sqrt (S z) := by rw [hξ, Real.sqrt_sq (norm_nonneg ξ)]
        _ ≤ Real.sqrt (S z + ε ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
    change ‖mvfderiv I (fun z => Real.sqrt (S z + ε ^ 2)) z w‖ ≤ ‖w‖
    rw [mvfderiv_regularized_sqrt ((hS.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt
      (by simp)) hpos w, hdξ]
    have he : 2 * inner ℝ ξ w / (2 * Real.sqrt (S z + ε ^ 2)) =
        inner ℝ ξ w / Real.sqrt (S z + ε ^ 2) := by ring
    rw [he, norm_div, Real.norm_of_nonneg hspos.le]
    apply (div_le_iff₀ hspos).mpr
    calc
      ‖inner ℝ ξ w‖ ≤ ‖ξ‖ * ‖w‖ := norm_inner_le_norm ξ w
      _ ≤ Real.sqrt (S z + ε ^ 2) * ‖w‖ := mul_le_mul_of_nonneg_right hnormξ (norm_nonneg w)
      _ = ‖w‖ * Real.sqrt (S z + ε ^ 2) := mul_comm _ _
  have hFx : F x = ε := by simp only [F, hSx, zero_add, Real.sqrt_sq hε.le]
  have hsupper : Real.sqrt (S y + ε ^ 2) ≤ Real.sqrt (S y) + ε := by
    have ha := Real.sqrt_nonneg (S y)
    have hb := Real.sqrt_nonneg (S y + ε ^ 2)
    have ha2 := Real.sq_sqrt (hS0 y hy)
    have hb2 := Real.sq_sqrt (add_nonneg (hS0 y hy) (sq_nonneg ε))
    nlinarith [mul_nonneg ha hε.le]
  have hgap : F y - F x ≤ r := by
    rw [hFx]
    change Real.sqrt (S y + ε ^ 2) - ε ≤ r
    linarith
  have hbound := local_potential_le_dist hU hF hdF x y hball hgap
  rw [hFx] at hbound
  have hmono : Real.sqrt (S y) ≤ Real.sqrt (S y + ε ^ 2) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  change Real.sqrt (S y + ε ^ 2) - ε ≤ dist x y at hbound
  linarith

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
