import Submission.Port.RealIrreducible
import Submission.Obl.marked_parabolic_fatou_reflection.Germ
import Submission.LeanPool.RiemannMappingTheorem.DerivInj

open Complex Filter Topology Set Metric
open scoped ComplexConjugate

namespace Submission.Obl.continued_equator_contains_critical_tail

open marked_parabolic_fatou_reflection normalized_fatou_coordinates_five

lemma translate_nat {f : ℂ → ℂ} (h : ∀ w, f (w + 1) = f w + 1) (w : ℂ) (n : ℕ) :
    f (w + n) = f w + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [← add_assoc, h, ih]
    ring

/-- An entire univalent map commuting with unit translation is a translation. -/
theorem entire_translation {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hi : Function.Injective f) (hs : ∀ w, f (w + 1) = f w + 1) :
    ∃ b : ℂ, ∀ w, f w = w + b := by
  classical
  have hopen : IsOpenMap f := by
    rcases (show AnalyticOnNhd ℂ f univ from fun w _ => hf.analyticAt w).is_constant_or_isOpenMap
      with ⟨v, hv⟩ | ho
    · have he : (0 : ℂ) = 1 := hi ((hv 0).trans (hv 1).symm)
      exact (zero_ne_one he).elim
    · exact ho
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((hopen (ball (0 : ℂ) 1) isOpen_ball).mem_nhds
      (mem_image_of_mem f (mem_ball_self (by norm_num : (0 : ℝ) < 1))))
  have hlow (w : ℂ) (hw : 1 ≤ ‖w‖) : ε ≤ ‖f w - f 0‖ := by
    by_contra he
    have hm : f w ∈ ball (f 0) ε := by simpa only [mem_ball, dist_eq_norm] using lt_of_not_ge he
    obtain ⟨v, hv, heq⟩ := hball hm
    have hvw := hi heq
    subst v
    have := mem_ball_zero_iff.mp hv
    linarith
  let q : ℂ → ℂ := fun w => (f w⁻¹ - f 0)⁻¹
  have hqd : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ q w := by
    intro w hw
    apply (((hf w⁻¹).comp w (differentiableAt_inv hw)).sub_const (f 0)).inv
    exact sub_ne_zero.mpr (hi.ne (inv_ne_zero hw))
  have hqb : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖q w - q 0‖ ≤ ε⁻¹ := by
    filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)))] with w hw hnorm
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hnorm
    have hinv : 1 ≤ ‖w⁻¹‖ := by
      rw [norm_inv]
      exact one_le_inv₀ (norm_pos_iff.mpr hw) |>.mpr hw1.le
    simpa only [q, inv_zero, sub_self, sub_zero, norm_inv] using
      inv_anti₀ hε (hlow w⁻¹ hinv)
  have hql := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    ((show ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 from self_mem_nhdsWithin).mono fun w hw => hqd w hw) ⟨ε⁻¹, hqb⟩
  have hn : Tendsto (fun n : ℕ => (n : ℂ)) atTop (cocompact ℂ) := by
    apply tendsto_cocompact_of_norm
    simpa only [Complex.norm_natCast] using (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hni := inv_cocompact_nhdsNE.comp hn
  have hnq : ∀ n : ℕ, q ((n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    intro n
    have he := translate_nat hs 0 n
    simpa only [zero_add, q, inv_inv, add_sub_cancel_left] using congrArg (fun v => (v - f 0)⁻¹) he
  have hqzero : limUnder (𝓝[≠] (0 : ℂ)) q = 0 := by
    have he := hql.comp hni
    change Tendsto (fun n : ℕ => q ((n : ℂ)⁻¹)) atTop _ at he
    simp only [hnq] at he
    exact tendsto_nhds_unique he (hni.mono_right nhdsWithin_le_nhds)
  have hqc : ContinuousAt q 0 := by
    rw [← continuousWithinAt_compl_self]
    change Tendsto q (𝓝[≠] 0) (𝓝 (q 0))
    simpa only [q, inv_zero, sub_self, hqzero] using hql
  have hqa : AnalyticAt ℂ q 0 :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      ((show ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 from self_mem_nhdsWithin).mono fun w hw => hqd w hw) hqc
  have hqi : Function.Injective q := by
    intro v w he
    apply inv_injective
    apply hi
    exact sub_left_inj.mp (inv_injective he)
  have hqall : Differentiable ℂ q := by
    intro w
    by_cases hw : w = 0
    · subst w; exact hqa.differentiableAt
    · exact hqd w hw
  have hd : deriv q 0 ≠ 0 := deriv_ne_zero_of_inj isOpen_univ hqall.differentiableOn
    hqi.injOn (mem_univ 0)
  obtain ⟨A, b, hA, hlim⟩ := reciprocal_germ_asymptote hqa (by simp [q]) hd
  have hlim' : Tendsto (fun w => f w - A * w) (cocompact ℂ) (𝓝 (b + f 0)) := by
    convert hlim.add_const (f 0) using 1
    ext w
    simp only [q, inv_inv]
    ring
  have heq : ∀ w, f w - A * w = b + f 0 := by
    intro w
    exact (hf.sub (differentiable_id.const_mul A)).apply_eq_of_tendsto_cocompact w hlim'
  have hA1 : A = 1 := by
    have h0 := heq 0
    have h1 := heq 1
    have hshift := hs 0
    simp only [zero_add] at hshift
    rw [hshift] at h1
    linear_combination h0 - h1
  exact ⟨b + f 0, fun w => by have he := heq w; rw [hA1, one_mul] at he; linear_combination he⟩

end Submission.Obl.continued_equator_contains_critical_tail
