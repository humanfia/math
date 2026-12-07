import Submission.ReducedFractions

open Set Filter MeasureTheory

open scoped ENNReal MeasureTheory Topology

namespace Submission.PositiveMeasure

noncomputable section

def HasUniformBlockSecondMoment (ε : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ S : Finset ℕ,
    (∀ q ∈ S, N ≤ q) ∧
    2 ≤ ∑ q ∈ S, volume.real (ReducedFractions.paperEvent ε q) ∧
    (∑ q ∈ S, ∑ r ∈ S,
      volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε r)) ≤ C

theorem volume_paperEvent_limsup_pos {ε : ℕ → ℝ}
    (hsecond : HasUniformBlockSecondMoment ε) :
    0 < volume (limsup (ReducedFractions.paperEvent ε) atTop) := by
  obtain ⟨C, hC, hblocks⟩ := hsecond
  let c : ℝ≥0∞ := ENNReal.ofReal (4 / C)
  have hc : 0 < c := by
    rw [ENNReal.ofReal_pos]
    positivity
  apply SecondMoment.measure_limsup_pos_of_forall_exists_finset
    volume (ReducedFractions.paperEvent ε)
    (fun q => by
      rw [ReducedFractions.paperEvent_eq_approximationEvent]
      exact SecondMoment.measurableSet_approximationEvent ε q) hc
  intro N
  obtain ⟨S, hSN, hfirst, hdouble⟩ := hblocks N
  refine ⟨S, hSN, ?_⟩
  have hineq := SecondMoment.finite_family_second_moment volume
    (ReducedFractions.paperEvent ε) S (fun q => by
      rw [ReducedFractions.paperEvent_eq_approximationEvent]
      exact SecondMoment.measurableSet_approximationEvent ε q)
  let first : ℝ := ∑ q ∈ S, volume.real (ReducedFractions.paperEvent ε q)
  let unionMeasure : ℝ := volume.real (⋃ q ∈ S, ReducedFractions.paperEvent ε q)
  let double : ℝ := ∑ q ∈ S, ∑ r ∈ S,
    volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε r)
  have hineq' : first ^ 2 ≤ unionMeasure * double := by
    simpa only [first, unionMeasure, double] using hineq
  have hunion_nonneg : 0 ≤ unionMeasure := measureReal_nonneg
  have hfirst' : 2 ≤ first := by simpa only [first] using hfirst
  have hdouble' : double ≤ C := by simpa only [double] using hdouble
  have hfirst_sq : 4 ≤ first ^ 2 := by nlinarith
  have htoC : unionMeasure * double ≤ unionMeasure * C :=
    mul_le_mul_of_nonneg_left hdouble' hunion_nonneg
  have hreal : 4 / C ≤ unionMeasure := by
    rw [div_le_iff₀ hC]
    exact hfirst_sq.trans (hineq'.trans htoC)
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top volume _)).2
  simpa only [c, unionMeasure, measureReal_def] using hreal

theorem volume_addWellApproximable_pos_of_uniform_second_moment {ε : ℕ → ℝ}
    (hsecond : HasUniformBlockSecondMoment ε) :
    0 < volume (addWellApproximable UnitAddCircle ε) := by
  rw [Helpers.addWellApproximable_eq_limsup_approximationEvent]
  have hevents : ReducedFractions.paperEvent ε = Helpers.approximationEvent ε := by
    funext q
    exact ReducedFractions.paperEvent_eq_approximationEvent ε q
  rw [← hevents]
  exact volume_paperEvent_limsup_pos hsecond

lemma smallRadius_le {ε : ℕ → ℝ} (hε : ∀ q, 0 ≤ ε q) (q : ℕ) :
    ReducedFractions.smallRadius ε q ≤ ε q := by
  by_cases hsmall : ReducedFractions.ψ ε q ≤ 1 / 2
  · rw [ReducedFractions.smallRadius, if_pos hsmall]
  · rw [ReducedFractions.smallRadius, if_neg hsmall]
    exact hε q

lemma largeRadius_le {ε : ℕ → ℝ} (hε : ∀ q, 0 ≤ ε q) (q : ℕ) :
    ReducedFractions.largeRadius ε q ≤ ε q := by
  by_cases hlarge : 1 / 2 < ReducedFractions.ψ ε q
  · rw [ReducedFractions.largeRadius, if_pos hlarge]
  · rw [ReducedFractions.largeRadius, if_neg hlarge]
    exact hε q

theorem volume_addWellApproximable_pos_of_split {ε : ℕ → ℝ}
    (hε : ∀ q, 0 ≤ ε q)
    (hdiverges : ¬Summable fun q : ℕ => q.totient * ε q)
    (hlarge :
      (¬Summable fun q : ℕ => q.totient * ReducedFractions.largeRadius ε q) →
        0 < volume (addWellApproximable UnitAddCircle
          (ReducedFractions.largeRadius ε)))
    (hsmall :
      (¬Summable fun q : ℕ => q.totient * ReducedFractions.smallRadius ε q) →
        HasUniformBlockSecondMoment (ReducedFractions.smallRadius ε)) :
    0 < volume (addWellApproximable UnitAddCircle ε) := by
  rcases ReducedFractions.notSummable_small_or_large hdiverges with hsmall' | hlarge'
  · exact (volume_addWellApproximable_pos_of_uniform_second_moment (hsmall hsmall')).trans_le
      (measure_mono (Helpers.addWellApproximable_mono (smallRadius_le hε)))
  · exact (hlarge hlarge').trans_le
      (measure_mono (Helpers.addWellApproximable_mono (largeRadius_le hε)))

end

end Submission.PositiveMeasure
