import Mathlib

open Set Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.BarrierPenalization

/-- A quadratic barrier dominates linear growth and forces a penalized maximum. -/
theorem exists_maximum {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    {A B c : ℝ} (hc : 0 < c)
    (hgrowth : ∀ x, f x ≤ A + B * ‖x‖) (hcoercive : ∀ x, c * ‖x‖ ^ 2 ≤ g x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, ∀ y, f y - ε * g y ≤ f x - ε * g x := by
  let H := |A - f 0 + ε * g 0| + 1
  have hH : 0 < H := by dsimp [H]; positivity
  have hd : 0 < ε * c := mul_pos hε hc
  apply (hf.sub (continuous_const.mul hg)).exists_forall_ge' 0
  filter_upwards [tendsto_norm_cocompact_atTop.eventually
    (eventually_ge_atTop (max 1 ((B + H) / (ε * c))))] with x hx
  have hx1 : 1 ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hx2 : B + H ≤ ε * c * ‖x‖ := by
    simpa only [mul_comm] using
      (div_le_iff₀ hd).mp ((le_max_right _ _).trans hx)
  have hp := mul_le_mul_of_nonneg_right hx2 (norm_nonneg x)
  have hc' := mul_le_mul_of_nonneg_left (hcoercive x) hε.le
  have hH' := mul_le_mul_of_nonneg_left hx1 hH.le
  have ha := le_abs_self (A - f 0 + ε * g 0)
  have hb := hgrowth x
  dsimp [H] at hH'
  change f x - ε * g x ≤ f 0 - ε * g 0
  nlinarith

/-- A quadratic estimate at penalized maxima first supplies a global bound on f. -/
theorem bounded_of_quadratic_at_maxima {E : Type*} [Nonempty E] {f g : E → ℝ}
    (hg : ∀ x, 0 ≤ g x) {ε : ℕ → ℝ} {x : ℕ → E}
    (hε : ∀ n, 0 ≤ ε n) (hε1 : ∀ n, ε n ≤ 1) (hlim : Tendsto ε atTop (𝓝 0))
    (hmax : ∀ n y, f y - ε n * g y ≤ f (x n) - ε n * g (x n))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hquad : ∀ n, f (x n) ^ 2 ≤ A + B * (ε n * g (x n))) :
    BddAbove (range f) := by
  let y₀ : E := Classical.choice inferInstance
  let D := A + B * (|f y₀| + g y₀)
  have hD : 0 ≤ D := add_nonneg hA (mul_nonneg hB (add_nonneg (abs_nonneg _) (hg _)))
  have hbound (n : ℕ) : f (x n) ≤ B + D + 1 := by
    have hm := hmax n y₀
    have hg0 := mul_le_mul_of_nonneg_right (hε1 n) (hg y₀)
    have hpen : ε n * g (x n) ≤ f (x n) + |f y₀| + g y₀ := by
      linarith [neg_le_abs (f y₀)]
    have hh : f (x n) ^ 2 ≤ D + B * f (x n) := by
      have hp := mul_le_mul_of_nonneg_left hpen hB
      dsimp [D]
      nlinarith [hquad n]
    by_contra hbad
    have hbig : B + D + 1 < f (x n) := lt_of_not_ge hbad
    have h1 : 1 < f (x n) := by linarith
    have h2 : D < f (x n) - B := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr h2.le)]
  refine ⟨B + D + 1, ?_⟩
  rintro _ ⟨y, rfl⟩
  have ht : Tendsto (fun n => f y - ε n * g y) atTop (𝓝 (f y)) := by
    simpa only [zero_mul, sub_zero] using tendsto_const_nhds.sub (hlim.mul_const (g y))
  apply le_of_tendsto ht
  exact Eventually.of_forall fun n => (hmax n y).trans
    ((sub_le_self _ (mul_nonneg (hε n) (hg _))).trans (hbound n))

/-- Any nonnegative fixed barrier has vanishing penalty at maximizers of bounded f. -/
theorem penalty_tendsto_zero {E ι : Type*} [Nonempty E] {l : Filter ι} {f g : E → ℝ}
    (hbounded : BddAbove (range f)) (hg : ∀ x, 0 ≤ g x) {ε : ι → ℝ} {x : ι → E}
    (hε : ∀ i, 0 ≤ ε i) (hlim : Tendsto ε l (𝓝 0))
    (hmax : ∀ i y, f y - ε i * g y ≤ f (x i) - ε i * g (x i)) :
    Tendsto (fun i => ε i * g (x i)) l (𝓝 0) := by
  let S := sSup (range f)
  have hfS (y : E) : f y ≤ S := le_csSup hbounded (mem_range_self y)
  apply tendsto_order.mpr
  constructor
  · intro c hc
    exact Eventually.of_forall fun i => hc.trans_le (mul_nonneg (hε i) (hg _))
  · intro c hc
    obtain ⟨z, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (range_nonempty f)
      (show S - c / 2 < sSup (range f) by dsimp [S]; linarith)
    have ht : Tendsto (fun i => ε i * g y) l (𝓝 0) := by simpa using hlim.mul_const (g y)
    filter_upwards [ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < c / 2))] with i hi
    have hm := hmax i y
    have hs := hfS (x i)
    linarith

/-- The unpenalized values converge to the supremum for any nonnegative barrier. -/
theorem values_tendsto_sup {E ι : Type*} [Nonempty E] {l : Filter ι} {f g : E → ℝ}
    (hbounded : BddAbove (range f)) (hg : ∀ x, 0 ≤ g x) {ε : ι → ℝ} {x : ι → E}
    (hε : ∀ i, 0 ≤ ε i) (hlim : Tendsto ε l (𝓝 0))
    (hmax : ∀ i y, f y - ε i * g y ≤ f (x i) - ε i * g (x i)) :
    Tendsto (fun i => f (x i)) l (𝓝 (sSup (range f))) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨z, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (range_nonempty f) hc
    have ht : Tendsto (fun i => ε i * g y) l (𝓝 0) := by simpa using hlim.mul_const (g y)
    filter_upwards [ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < f y - c))] with i hi
    have hm := hmax i y
    nlinarith [mul_nonneg (hε i) (hg (x i))]
  · intro c hc
    exact Eventually.of_forall fun i => (le_csSup hbounded (mem_range_self (x i))).trans_lt hc

end Submission.Obl.Root.BarrierPenalization
