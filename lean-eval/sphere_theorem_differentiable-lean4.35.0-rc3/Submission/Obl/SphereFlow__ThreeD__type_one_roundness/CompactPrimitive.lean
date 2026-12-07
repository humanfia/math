import Mathlib

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set MeasureTheory
open scoped ContDiff Topology

/-- A smooth test function of integral zero has a smooth primitive supported in the
same closed interval. This is the test-function step in the weak regularity argument. -/
theorem exists_compact_primitive_of_integral_zero
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ ∞ f) (hsupp : Function.support f ⊆ Icc a b)
    (hzero : ∫ x : ℝ, f x = 0) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ Icc a b ∧
      ∀ x, HasDerivAt F (f x) x := by
  let F : ℝ → ℝ := fun x => ∫ t in a..x, f t
  have hder : ∀ x, HasDerivAt F (f x) x := by
    intro x
    exact intervalIntegral.integral_hasDerivAt_right
      (hf.continuous.intervalIntegrable a x)
      hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun x => (hder x).differentiableAt, ?_⟩
    have he : deriv F = f := funext (fun x => (hder x).deriv)
    simpa only [he] using hf
  have hleft : ∀ x < a, F x = 0 := by
    intro x hx
    dsimp [F]
    rw [intervalIntegral.integral_of_ge hx.le, integral_Ioc_eq_integral_Ioo]
    have hz : ∫ t in Ioo x a, f t = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      by_contra hn
      have hm := hsupp hn
      linarith [ht.2, hm.1]
    simp only [hz, neg_zero]
  have hright : ∀ x, b < x → F x = 0 := by
    intro x hx
    dsimp [F]
    rw [intervalIntegral.integral_of_le (hab.trans hx.le), ← integral_Icc_eq_integral_Ioc]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact hzero
    · intro t ht
      by_contra hn
      have hm := hsupp hn
      exact ht ⟨hm.1, hm.2.trans hx.le⟩
  have htsupp : tsupport F ⊆ Icc a b := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra hn
    simp only [mem_Icc, not_and_or, not_le] at hn
    rcases hn with hn | hn
    · exact hx (hleft x hn)
    · exact hx (hright x hn)
  exact ⟨F, hF, isCompact_Icc.of_isClosed_subset isClosed_closure htsupp, htsupp, hder⟩


/-- The compact primitive also remains supported in any open interval containing
the support of its derivative. -/
theorem exists_compact_primitive_on_interval
    {f : ℝ → ℝ} {a b : ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ Ioo a b) (hzero : ∫ x : ℝ, f x = 0) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ Ioo a b ∧
      ∀ x, HasDerivAt F (f x) x := by
  by_cases he : (tsupport f).Nonempty
  · obtain ⟨c, hc', hmin⟩ := hc.exists_isMinOn he continuousOn_id
    obtain ⟨d, hd', hmax⟩ := hc.exists_isMaxOn he continuousOn_id
    have hcd : c ≤ d := hmin hd'
    have hbound : tsupport f ⊆ Icc c d := by
      intro x hx
      exact ⟨hmin hx, hmax hx⟩
    obtain ⟨F, hF, hFc, hFs, hFder⟩ := exists_compact_primitive_of_integral_zero hcd hf
      (subset_tsupport f |>.trans hbound) hzero
    refine ⟨F, hF, hFc, hFs.trans ?_, hFder⟩
    intro x hx
    exact ⟨(hsupp hc').1.trans_le hx.1, hx.2.trans_lt (hsupp hd').2⟩
  · have hzero' : f = 0 := by
      funext x
      by_contra hx
      exact he ⟨x, subset_tsupport f hx⟩
    refine ⟨(fun _ : ℝ => (0 : ℝ)), contDiff_const, ?_, ?_, ?_⟩
    · simp [HasCompactSupport]
    · simp
    · intro x
      rw [hzero']
      exact hasDerivAt_const x (0 : ℝ)

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
