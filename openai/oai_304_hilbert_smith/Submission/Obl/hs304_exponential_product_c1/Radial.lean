import Submission.Obl.hs304_exponential_product_c1.Chart
import Submission.Obl.hs304_exponential_product_c1.Algebra

namespace Submission.Obl.hs304_exponential_product_c1

/-- The radial and adjoint data used in the first-variation argument. -/
structure RadialData {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] (q : QuadraticChart E G) where
  exp : E → G
  continuous_exp : Continuous exp
  nat_smul : ∀ (v : E) (n : ℕ), exp ((n : ℝ) • v) = (exp v) ^ n
  chart : ∀ v : E, ‖v‖ < q.radius → q.e v = exp v
  adjoint : G → E →L[ℝ] E
  continuous_adjoint : Continuous adjoint
  adjoint_one : adjoint 1 = ContinuousLinearMap.id ℝ E
  conjugate : ∀ (g : G) (v : E), exp (adjoint g v) = g * exp v * g⁻¹

namespace RadialData

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G]
variable {q : QuadraticChart E G} (d : RadialData q)

lemma exp_zero : d.exp 0 = 1 := by
  simpa using d.nat_smul (0 : E) 0

lemma exp_div_pow (v : E) {n : ℕ} (hn : n ≠ 0) :
    (d.exp ((n : ℝ)⁻¹ • v)) ^ n = d.exp v := by
  rw [← d.nat_smul, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

lemma exp_div_pow_index (v : E) (j : ℕ) (n : ℕ) :
    (d.exp ((n : ℝ)⁻¹ • v)) ^ j = d.exp (((j : ℝ) / n) • v) := by
  rw [← d.nat_smul, smul_smul, div_eq_mul_inv]

lemma continuous_radial_adjoint (x : E) :
    Continuous (fun t : ℝ => d.adjoint (d.exp (t • x))) :=
  d.continuous_adjoint.comp (d.continuous_exp.comp (continuous_id.smul continuous_const))

lemma continuous_radial_adjoint_joint :
    Continuous (fun p : E × ℝ => d.adjoint (d.exp (p.2 • p.1))) :=
  d.continuous_adjoint.comp (d.continuous_exp.comp (continuous_snd.smul continuous_fst))

end RadialData

end Submission.Obl.hs304_exponential_product_c1
