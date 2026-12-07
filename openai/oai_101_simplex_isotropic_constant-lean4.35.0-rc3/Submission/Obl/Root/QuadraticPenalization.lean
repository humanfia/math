import Submission.Obl.Root.HessianMaximum
import Submission.Obl.Entropy__mollified_convex_sequence.Hessian

open Set Filter Metric
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.QuadraticPenalization

variable {E : Type*} [NormedAddCommGroup E]

/-- A quadratic penalty makes a continuous bounded-above function attain a maximum. -/
theorem exists_maximum [ProperSpace E] {f : E → ℝ} (hf : Continuous f)
    (hbounded : BddAbove (range f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, ∀ y, f y - ε * ‖y‖ ^ 2 ≤ f x - ε * ‖x‖ ^ 2 := by
  obtain ⟨M, hM⟩ := hbounded
  have hnorm : Tendsto (fun x : E => ε * ‖x‖ ^ 2) (cocompact E) atTop :=
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_norm_cocompact_atTop).const_mul_atTop hε
  apply (hf.sub (continuous_const.mul (continuous_norm.pow 2))).exists_forall_ge' 0
  filter_upwards [hnorm.eventually (eventually_ge_atTop (M - f 0))] with x hx
  have hb := hM (mem_range_self x)
  change f x - ε * ‖x‖ ^ 2 ≤ f 0 - ε * ‖(0 : E)‖ ^ 2
  simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero]
  linarith

/-- The penalty at maximizing points vanishes when its coefficient tends to zero. -/
theorem penalty_tendsto_zero {ι : Type*} {l : Filter ι} {f : E → ℝ}
    (hbounded : BddAbove (range f)) {ε : ι → ℝ} {x : ι → E}
    (hε : ∀ i, 0 ≤ ε i) (hlim : Tendsto ε l (𝓝 0))
    (hmax : ∀ i y, f y - ε i * ‖y‖ ^ 2 ≤ f (x i) - ε i * ‖x i‖ ^ 2) :
    Tendsto (fun i => ε i * ‖x i‖ ^ 2) l (𝓝 0) := by
  let S := sSup (range f)
  have hfS (y : E) : f y ≤ S := le_csSup hbounded (mem_range_self y)
  apply tendsto_order.mpr
  constructor
  · intro c hc
    exact Eventually.of_forall fun i => hc.trans_le (mul_nonneg (hε i) (sq_nonneg _))
  · intro c hc
    obtain ⟨z, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (range_nonempty f)
      (show S - c / 2 < sSup (range f) by dsimp [S]; linarith)
    have ht : Tendsto (fun i => ε i * ‖y‖ ^ 2) l (𝓝 0) := by simpa using hlim.mul_const (‖y‖ ^ 2)
    filter_upwards [ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < c / 2))] with i hi
    have hm := hmax i y
    have hs := hfS (x i)
    linarith

/-- The unpenalized values at these maximizers converge to the supremum. -/
theorem values_tendsto_sup {ι : Type*} {l : Filter ι} {f : E → ℝ}
    (hbounded : BddAbove (range f)) {ε : ι → ℝ} {x : ι → E}
    (hε : ∀ i, 0 ≤ ε i) (hlim : Tendsto ε l (𝓝 0))
    (hmax : ∀ i y, f y - ε i * ‖y‖ ^ 2 ≤ f (x i) - ε i * ‖x i‖ ^ 2) :
    Tendsto (fun i => f (x i)) l (𝓝 (sSup (range f))) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨z, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (range_nonempty f) hc
    have ht : Tendsto (fun i => ε i * ‖y‖ ^ 2) l (𝓝 0) := by simpa using hlim.mul_const (‖y‖ ^ 2)
    filter_upwards [ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < f y - c))] with i hi
    have hm := hmax i y
    nlinarith [mul_nonneg (hε i) (sq_nonneg ‖x i‖)]
  · intro c hc
    exact Eventually.of_forall fun i => (le_csSup hbounded (mem_range_self (x i))).trans_lt hc

/-- The same vanishing penalty controls errors with linear spatial growth. -/
theorem weighted_norm_tendsto_zero {ι : Type*} {l : Filter ι} {f : E → ℝ}
    (hbounded : BddAbove (range f)) {ε : ι → ℝ} {x : ι → E}
    (hε : ∀ i, 0 ≤ ε i) (hlim : Tendsto ε l (𝓝 0))
    (hmax : ∀ i y, f y - ε i * ‖y‖ ^ 2 ≤ f (x i) - ε i * ‖x i‖ ^ 2) :
    Tendsto (fun i => ε i * ‖x i‖ * (1 + ‖x i‖)) l (𝓝 0) := by
  have hp := penalty_tendsto_zero hbounded hε hlim hmax
  apply squeeze_zero (fun i => mul_nonneg (mul_nonneg (hε i) (norm_nonneg _)) (by positivity))
    (fun i => show ε i * ‖x i‖ * (1 + ‖x i‖) ≤ 2 * (ε i * ‖x i‖ ^ 2) + ε i from by
      nlinarith [mul_nonneg (hε i) (sq_nonneg (‖x i‖ - 1 / 2)), hε i])
  simpa using (hp.const_mul 2).add hlim

section Differential

variable {m : ℕ}
local notation "H" => EuclideanSpace ℝ (Fin m)

/-- The gradient of a function at a quadratically penalized maximum is explicit. -/
theorem gradient_at_maximum {f : H → ℝ} (hf : Differentiable ℝ f) {ε : ℝ} {x : H}
    (hmax : IsLocalMax (fun y => f y - ε * ‖y‖ ^ 2) x) :
    gradient f x = (2 * ε) • x := by
  have he := hmax.hasFDerivAt_eq_zero
    ((hf x).hasFDerivAt.sub ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul ε))
  apply (InnerProductSpace.toDual ℝ H).injective
  rw [map_smul, toDual_gradient, sub_eq_zero.mp he]
  ext v
  simp only [ContinuousLinearMap.smul_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  ring

/-- The Hessian is bounded above by twice the penalty coefficient at its maximum. -/
theorem hessian_at_maximum {f : H → ℝ} (hf : ContDiff ℝ 2 f) {ε : ℝ} {x : H}
    (hmax : IsLocalMax (fun y => f y - ε * ‖y‖ ^ 2) x) (v : H) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ 2 * ε * ‖v‖ ^ 2 := by
  have hm : IsLocalMax (fun y => f y + (-ε) * ‖y‖ ^ 2) x := by
    simpa only [neg_mul, ← sub_eq_add_neg] using hmax
  have hc : ContDiff ℝ 2 (fun y => f y + (-ε) * ‖y‖ ^ 2) :=
    hf.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hh := HessianMaximum.hessian_nonpos hc hm v
  rw [Submission.Obl.Entropy__mollified_convex_sequence.add_quadratic_hessian hf] at hh
  linarith

end Differential

end Submission.Obl.Root.QuadraticPenalization
