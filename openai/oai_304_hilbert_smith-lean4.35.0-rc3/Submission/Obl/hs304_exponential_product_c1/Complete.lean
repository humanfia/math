import Submission.Obl.hs304_exponential_product_c1.FirstVariation
import Submission.Obl.hs304_exponential_product_c1.Assembly

namespace Submission.Obl.hs304_exponential_product_c1

namespace ExpChart

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [FiniteDimensional ℝ E]
variable {d : OneParameterSystem E G} (c : ExpChart d)

def toQuadraticChart : QuadraticChart E G where
  e := c.e
  radius := c.r
  bound := c.B
  radius_pos := c.r_pos
  bound_nonneg := c.B_nonneg
  source_ball := fun _ hv => c.mem_source hv
  zero_apply := c.e_zero
  neg_apply := fun _ hv => c.e_neg hv
  product_mem := fun v w hv hw => (c.prod v w hv hw).1
  product_error := fun v w hv hw => (c.prod v w hv hw).2

noncomputable def toRadialData : RadialData c.toQuadraticChart where
  exp v := d.curve v 1
  continuous_exp := d.continuous.comp (continuous_id.prodMk continuous_const)
  nat_smul v n := by rw [d.smul_time, d.curve_nat_mul]
  chart v hv := c.chart_eq v (c.mem_source hv)
  adjoint := d.conjugateCLM
  continuous_adjoint := d.continuous_conjugateCLM c.e c.chart_eq c.r c.r_pos c.ball_subset
  adjoint_one := d.conjugateCLM_one
  conjugate g v := d.curve_conjugateCLM g v 1

/-- Continuous radial exponential coordinates with the uniform quadratic
product estimate have continuously differentiable multiplication. -/
theorem exists_c1_product :
    ∃ s : ℝ, 0 < s ∧ s ≤ c.r ∧
      ContDiffOn ℝ (1 : WithTop ℕ∞) (fun p : E × E => c.mul p.1 p.2)
        (Metric.ball (0 : E) s ×ˢ Metric.ball (0 : E) s) := by
  obtain ⟨s, hs, _, Φ, hΦc, _, hΦd⟩ := c.toRadialData.exists_firstVariation
  exact c.exists_contDiffOn_mul_of_firstVariation s hs Φ hΦc hΦd

end ExpChart

end Submission.Obl.hs304_exponential_product_c1
