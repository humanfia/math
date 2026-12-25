import Submission.Obl.iharm_propagation_joint_limit.Weak

open MeasureTheory Filter Set Topology

namespace Submission.Obl.iharm_propagation_joint_limit

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

lemma ae_zero_of_weak_upper {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ν)) {f : X → ℝ} (hf : Continuous f)
    (hpos : ∀ x, 0 ≤ f x) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hint : ∀ᶠ n in atTop, (∫ x, f x ∂(μ n : Measure X)) ≤ a n) :
    ∀ᵐ x ∂(ν : Measure X), f x = 0 := by
  apply (integral_eq_zero_iff_of_nonneg hpos (continuous_integrable hf ν)).mp
  exact le_antisymm (le_of_tendsto_of_tendsto (weak_integral hμ hf) ha hint)
    (integral_nonneg hpos)

/-- The uniform contact-defect expansion and a lower moment bound force contact in the limit. -/
lemma ae_contact_of_moment {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ν)) {w v : X → ℝ}
    (hcont : Continuous (fun x => w x - v x)) (hle : ∀ x, w x ≤ v x)
    {J : ℕ → X → ℝ} {ε : ℕ → ℝ} {H : ℝ}
    (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (hint : ∀ᶠ n in atTop, Integrable (J n) (μ n : Measure X) ∧
      H ≤ ∫ x, J n x ∂(μ n : Measure X))
    (happrox : ∀ δ > 0, ∀ᶠ n in atTop, ∀ x,
      2 * ε n * J n x ≤ w x - v x + δ) :
    ∀ᵐ x ∂(ν : Measure X), w x = v x := by
  have hlow : 0 ≤ ∫ x, w x - v x ∂(ν : Measure X) := by
    apply weak_nonneg_of_uniform_lower hμ hcont
      (a := fun n => 2 * ε n * H) (F := fun n x => 2 * ε n * J n x)
    · simpa using (tendsto_const_nhds.mul hεlim).mul_const H
    · filter_upwards [hint] with n hn
      refine ⟨hn.1.const_mul _, ?_⟩
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hn.2 (mul_nonneg (by norm_num) (hε n).le)
    · exact happrox
  have hzero : (∫ x, w x - v x ∂(ν : Measure X)) = 0 :=
    le_antisymm (integral_nonpos (fun x => sub_nonpos.mpr (hle x))) hlow
  have hn : ∀ᵐ x ∂(ν : Measure X), -(w x - v x) = 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun x => neg_nonneg.mpr (sub_nonpos.mpr (hle x)))
      (continuous_integrable hcont.neg ν)).mp
    rw [integral_neg, hzero, neg_zero]
  filter_upwards [hn] with x hx
  linarith

end Submission.Obl.iharm_propagation_joint_limit
