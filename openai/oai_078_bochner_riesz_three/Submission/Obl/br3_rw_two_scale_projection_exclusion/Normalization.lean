import Submission.Obl.br3_rw_two_scale_projection_exclusion.Averaging

namespace Submission.Obl.br3_rw_two_scale_projection_exclusion

open Finset

/-- Zero-weight tags contribute nothing, including to weighted scores. -/
theorem sum_positive_filter {K : Type*} (C : Finset K) (ω d : K → ℝ)
    (hω : ∀ k ∈ C, 0 ≤ ω k) :
    (∑ k ∈ C.filter (fun k => 0 < ω k), ω k * d k) = ∑ k ∈ C, ω k * d k := by
  classical
  apply sum_subset (filter_subset _ _)
  intro k hk hn
  have hzero : ω k = 0 := by
    apply le_antisymm _ (hω k hk)
    apply le_of_not_gt
    exact fun hpos => hn (mem_filter.mpr ⟨hk, hpos⟩)
  rw [hzero, zero_mul]

/-- Choose one original label fiber, normalize its original weight, and
remove its zero-weight tags without losing average retention. -/
theorem exists_positive_fiber {K I : Type*} [DecidableEq I]
    (C : Finset K) (ω d : K → ℝ) (f : K → I)
    (hω : ∀ k ∈ C, 0 ≤ ω k) (hprob : ∑ k ∈ C, ω k = 1)
    (hd : ∀ k ∈ C, d k ≤ 1) {q : ℝ} (hq : 0 < q)
    (hmean : q ≤ ∑ k ∈ C, ω k * d k) :
    ∃ i : I,
      let Ω := ∑ k ∈ C.filter (fun k => f k = i), ω k
      let D := (C.filter (fun k => f k = i)).filter (fun k => 0 < ω k)
      0 < Ω ∧ (∀ k ∈ D, k ∈ C ∧ f k = i ∧ 0 < ω k) ∧
        (∑ k ∈ D, ω k / Ω) = 1 ∧
        q / 2 ≤ ∑ k ∈ D, (ω k / Ω) * d k := by
  classical
  obtain ⟨i, hi, hΩ, hret⟩ := exists_fiber_retention C ω d f hω hprob hd hq hmean
  let C₀ := C.filter (fun k => f k = i)
  let D := C₀.filter (fun k => 0 < ω k)
  let Ω := ∑ k ∈ C₀, ω k
  have hω₀ : ∀ k ∈ C₀, 0 ≤ ω k := fun k hk => hω k (mem_filter.mp hk).1
  have hmass : (∑ k ∈ D, ω k) = Ω := by
    simpa only [mul_one] using sum_positive_filter C₀ ω (fun _ => 1) hω₀
  have hscore : (∑ k ∈ D, ω k * d k) = ∑ k ∈ C₀, ω k * d k :=
    sum_positive_filter C₀ ω d hω₀
  refine ⟨i, hΩ, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨hk₀, hpos⟩ := mem_filter.mp hk
    obtain ⟨hkC, hki⟩ := mem_filter.mp hk₀
    exact ⟨hkC, hki, hpos⟩
  · change (∑ k ∈ D, ω k / Ω) = 1
    rw [← sum_div, hmass, div_self hΩ.ne']
  · change q / 2 ≤ ∑ k ∈ D, (ω k / Ω) * d k
    calc
      q / 2 ≤ (∑ k ∈ D, ω k * d k) / Ω := by
        apply (le_div_iff₀ hΩ).mpr
        rw [hscore]
        exact hret.le
      _ = ∑ k ∈ D, (ω k / Ω) * d k := by
        rw [sum_div]
        apply sum_congr rfl
        intro k hk
        ring

end Submission.Obl.br3_rw_two_scale_projection_exclusion
