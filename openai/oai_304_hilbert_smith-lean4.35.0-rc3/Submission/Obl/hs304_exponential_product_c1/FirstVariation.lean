import Submission.Obl.hs304_exponential_product_c1.Subdivision
import Submission.Obl.hs304_exponential_product_c1.Approximation

namespace Submission.Obl.hs304_exponential_product_c1

open Filter
open scoped Topology

namespace RadialData

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {q : QuadraticChart E G} (d : RadialData q)

/-- First variation on a ball, obtained from finite subdivision and compactness.
The uniform remainder also proves continuity of the derivative. -/
lemma firstVariation_on_ball {s : ℝ} (hs : 0 < s)
    (hsr : 8 * s ≤ q.radius) (hBs : q.bound * s ≤ 1 / 8)
    (hA : ∀ v : E, ‖v‖ < s →
      ‖d.adjoint (d.exp v) - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ∃ Φ : E → E →L[ℝ] E,
      ContinuousOn Φ (Metric.ball (0 : E) s) ∧
      (∀ x : E, ‖x‖ < s → ‖Φ x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) ∧
      (∀ x : E, ‖x‖ < s → HasFDerivAt (fun y => q.mul y (-x)) (Φ x) x) ∧
      (∀ x : E, ‖x‖ < s → ∀ h : E, ‖h‖ < s →
        ‖q.mul (x + h) (-x) - Φ x h‖ ≤ 16 * q.bound * ‖h‖ ^ 2) := by
  classical
  have hh0 : ‖(0 : E)‖ < s := by simpa using hs
  have happrox (x : E) (hx : ‖x‖ < s) :
      ∃ L : E →L[ℝ] E, ‖L - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 ∧
        ∀ h : E, ‖h‖ < s → ‖q.mul (x + h) (-x) - L h‖ ≤
          16 * q.bound * ‖h‖ ^ 2 := by
    apply exists_linear_quadratic_approximation
      (fun h => q.mul (x + h) (-x)) (fun n => d.subdivisionAverage x (n + 1))
      s (16 * q.bound) (4 * q.bound * ‖x‖)
    · intro n
      exact (d.subdivision_uniform_estimate hs hsr hBs hA hx hh0 (Nat.succ_pos n)).2
    · intro n h hh
      exact (d.subdivision_uniform_estimate hs hsr hBs hA hx hh (Nat.succ_pos n)).1
  have hex : ∀ x : E, ∃ L : E →L[ℝ] E, ‖x‖ < s →
      ‖L - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 ∧
      ∀ h : E, ‖h‖ < s → ‖q.mul (x + h) (-x) - L h‖ ≤
        16 * q.bound * ‖h‖ ^ 2 := by
    intro x
    by_cases hx : ‖x‖ < s
    · obtain ⟨L, hL⟩ := happrox x hx
      exact ⟨L, fun _ => hL⟩
    · exact ⟨ContinuousLinearMap.id ℝ E, fun hx' => (hx hx').elim⟩
  choose Φ hΦ using hex
  have hC : 0 ≤ 16 * q.bound := mul_nonneg (by norm_num) q.bound_nonneg
  have hcont : ContinuousOn Φ (Metric.ball (0 : E) s) := by
    apply continuousOn_linear_of_uniform_quadratic_remainder
      (Metric.ball (0 : E) s) (fun x h => q.mul (x + h) (-x)) Φ s
      (16 * q.bound) hs hC
    · intro h hh x hx
      have hxn : ‖x‖ < s := by simpa using hx
      have hxneg : ‖-x‖ < q.radius := by rw [norm_neg]; linarith
      have hxh : ‖x + h‖ < q.radius := by have := norm_add_le x h; linarith
      have hpair : Continuous (fun x : E => (x + h, -x)) :=
        (continuous_id.add_const h).prodMk continuous_id.neg
      exact ((q.continuousAt_mul hxh hxneg).comp (x := x)
        hpair.continuousAt).continuousWithinAt
    · intro x hx h hh
      exact (hΦ x (by simpa using hx)).2 h hh
  refine ⟨Φ, hcont, fun x hx => (hΦ x hx).1, ?_, fun x hx => (hΦ x hx).2⟩
  intro x hx
  apply hasFDerivAt_of_quadratic_remainder (fun y => q.mul y (-x)) (Φ x) x s
    (16 * q.bound) hs hC
  intro h hh
  have hxsrc : ‖x‖ < q.radius := by linarith
  simpa only [q.mul_neg_self hxsrc, sub_zero] using (hΦ x hx).2 h hh

include d in
/-- Every quantitative radial chart has a continuous first variation on a
positive ball. -/
theorem exists_firstVariation :
    ∃ s : ℝ, 0 < s ∧ s ≤ q.radius ∧ ∃ Φ : E → E →L[ℝ] E,
      ContinuousOn Φ (Metric.ball (0 : E) s) ∧
      (∀ x : E, ‖x‖ < s → ‖Φ x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) ∧
      (∀ x ∈ Metric.ball (0 : E) s,
        HasFDerivAt (fun y => q.mul y (-x)) (Φ x) x) := by
  have hr := q.radius_pos
  have hB := q.bound_nonneg
  have hc : Continuous (fun v : E =>
      ‖d.adjoint (d.exp v) - ContinuousLinearMap.id ℝ E‖) :=
    ((d.continuous_adjoint.comp d.continuous_exp).sub continuous_const).norm
  have hz : ‖d.adjoint (d.exp (0 : E)) - ContinuousLinearMap.id ℝ E‖ < (1 / 2 : ℝ) := by
    rw [d.exp_zero, d.adjoint_one, sub_self, norm_zero]
    norm_num
  have hsmall := hc.continuousAt.eventually_lt continuousAt_const hz
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.mp hsmall
  let s := min δ (min (q.radius / 8) (1 / (8 * (q.bound + 1))))
  have hs : 0 < s := by dsimp [s]; positivity
  have hsδ : s ≤ δ := min_le_left _ _
  have hsr8 : s ≤ q.radius / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hsr : 8 * s ≤ q.radius := by linarith
  have hsB : s ≤ 1 / (8 * (q.bound + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hBs : q.bound * s ≤ 1 / 8 := by
    have := (le_div_iff₀ (show 0 < 8 * (q.bound + 1) by positivity)).mp hsB
    nlinarith
  have hA : ∀ v : E, ‖v‖ < s →
      ‖d.adjoint (d.exp v) - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
    intro v hv
    exact (hδball (show dist v 0 < δ by simpa only [dist_zero_right] using hv.trans_le hsδ)).le
  obtain ⟨Φ, hΦc, hΦn, hΦd, _⟩ := d.firstVariation_on_ball hs hsr hBs hA
  exact ⟨s, hs, by linarith, Φ, hΦc, hΦn, fun x hx => hΦd x (by simpa using hx)⟩

end RadialData

end Submission.Obl.hs304_exponential_product_c1
