import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.PathGradient

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Bundle Set Manifold
open scoped Manifold ContDiff Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A directional gradient bound is also a bound in Riemannian distance. This applies
to the endpoints of continuous minimizing metric segments, with no regularity of those
segments assumed. -/
theorem scalar_variation_riemannianEDist
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    {S : M → ℝ} {K : ℝ} (hK : 0 < K)
    (hS : ContMDiff I (modelWithCornersSelf ℝ ℝ) 1 S)
    (hgrad : ∀ x (v : TangentSpace I x), g.inner x v v = 1 →
      (mvfderiv I S x v) ^ 2 ≤ K ^ 2) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    ∀ x y : M, ‖S y - S x‖ₑ ≤ ENNReal.ofReal K * riemannianEDist I x y := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  intro x y
  have hc : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.mpr hK).ne'
  apply (ENNReal.inv_mul_le_iff hc ENNReal.ofReal_ne_top).mp
  apply le_of_forall_gt
  intro r hr
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
  have hb := scalar_variation_pathELength g zero_le_one hK.le hS hγ hgrad
  have he : ‖S y - S x‖ₑ ≤ ENNReal.ofReal K * pathELength I γ 0 1 := by
    simpa only [hγ0, hγ1] using hb
  exact ((ENNReal.inv_mul_le_iff hc ENNReal.ofReal_ne_top).mpr he).trans_lt hlen

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
