import Submission.SieveMoebiusTauberianLimit

namespace Submission.SieveMoebiusSecondProfile

open Complex Filter MeasureTheory Metric Set
open scoped Topology
open Submission.SieveMoebiusPrimitives
open Submission.SieveMoebiusTauberianLimit
open Submission.SieveMoebiusTimeProfile

theorem intervalIntegrable_coprimeMoebiusTimeProfile
    (modulus : ℕ) (first second : ℝ) :
    IntervalIntegrable (coprimeMoebiusTimeProfile modulus) volume first second := by
  rw [intervalIntegrable_iff]
  by_cases hOrder : first ≤ second
  · rw [uIoc_of_le hOrder]
    exact integrableOn_coprimeMoebiusTimeProfile_Ioc modulus first second
  · rw [uIoc_of_ge (le_of_not_ge hOrder)]
    exact integrableOn_coprimeMoebiusTimeProfile_Ioc modulus second first

lemma newmanPrimitive_eq_intervalIntegral_max
    (modulus : ℕ) (time : ℝ) :
    newmanPrimitive (coprimeMoebiusTimeProfile modulus) time =
      ∫ u in (0 : ℝ)..max time 0, coprimeMoebiusTimeProfile modulus u := by
  by_cases hTime : 0 ≤ time
  · rw [max_eq_left hTime, newmanPrimitive,
      intervalIntegral.integral_of_le hTime]
  · have hNonpositive : time ≤ 0 := le_of_not_ge hTime
    have hEmpty : Ioc (0 : ℝ) time = ∅ := Ioc_eq_empty (not_lt.mpr hNonpositive)
    rw [max_eq_right hNonpositive, newmanPrimitive]
    simp [hEmpty]

theorem continuous_newmanPrimitive_coprimeMoebiusTimeProfile
    (modulus : ℕ) :
    Continuous (newmanPrimitive (coprimeMoebiusTimeProfile modulus)) := by
  have hIntervalPrimitive : Continuous (fun time : ℝ =>
      ∫ u in (0 : ℝ)..time, coprimeMoebiusTimeProfile modulus u) :=
    intervalIntegral.continuous_primitive
      (intervalIntegrable_coprimeMoebiusTimeProfile modulus) 0
  have hEq : newmanPrimitive (coprimeMoebiusTimeProfile modulus) =
      fun time : ℝ =>
        ∫ u in (0 : ℝ)..max time 0, coprimeMoebiusTimeProfile modulus u := by
    funext time
    exact newmanPrimitive_eq_intervalIntegral_max modulus time
  rw [hEq]
  exact hIntervalPrimitive.comp (continuous_id.max continuous_const)

theorem norm_newmanPrimitive_le_time
    (modulus : ℕ) {time : ℝ} (hTime : 0 ≤ time) :
    ‖newmanPrimitive (coprimeMoebiusTimeProfile modulus) time‖ ≤ time := by
  rw [newmanPrimitive]
  calc
    ‖∫ u in Ioc (0 : ℝ) time, coprimeMoebiusTimeProfile modulus u‖ ≤
        ∫ u in Ioc (0 : ℝ) time, ‖coprimeMoebiusTimeProfile modulus u‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _u in Ioc (0 : ℝ) time, (1 : ℝ) := by
      apply integral_mono_ae
      · exact (integrableOn_coprimeMoebiusTimeProfile_Ioc modulus 0 time).norm
      · exact integrableOn_const (measure_Ioc_lt_top.ne)
      · filter_upwards with u
        exact norm_coprimeMoebiusTimeProfile_le_one modulus u
    _ = time := by simp [hTime]

theorem exists_uniform_bound_newmanPrimitive
    (modulus : ℕ) [NeZero modulus] :
    ∃ bound : ℝ, 0 < bound ∧ ∀ time : ℝ, 0 ≤ time →
      ‖newmanPrimitive (coprimeMoebiusTimeProfile modulus) time‖ ≤ bound := by
  have hEventually : ∀ᶠ time : ℝ in atTop,
      dist (newmanPrimitive (coprimeMoebiusTimeProfile modulus) time) 0 < 1 :=
    (Metric.tendsto_nhds.mp
      (tendsto_newmanPrimitive_coprimeMoebiusTimeProfile_zero modulus)) 1 one_pos
  obtain ⟨threshold, hThreshold⟩ := eventually_atTop.1 hEventually
  let bound : ℝ := max 1 (max threshold 0)
  refine ⟨bound, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro time hTime
  by_cases hLarge : threshold ≤ time
  · have hSmall := hThreshold time hLarge
    rw [dist_zero_right] at hSmall
    exact hSmall.le.trans (le_max_left _ _)
  · have hTimeThreshold : time ≤ max threshold 0 := by
      exact le_max_of_le_left (le_of_not_ge hLarge)
    exact (norm_newmanPrimitive_le_time modulus hTime).trans
      (hTimeThreshold.trans (le_max_right _ _))

end Submission.SieveMoebiusSecondProfile
