import Submission.Obl.br3_endpoint_expansion.PowerCutoff

namespace Submission.Obl.br3_endpoint_expansion

open MeasureTheory Set
open scoped Interval Topology

lemma smoothTransition_add_reflection (t : ℝ) :
    Real.smoothTransition t + Real.smoothTransition (1 - t) = 1 := by
  unfold Real.smoothTransition
  rw [show 1 - (1 - t) = t by ring,
    add_comm (expNegInvGlue (1 - t)) (expNegInvGlue t), ← add_div]
  exact div_self (Real.smoothTransition.pos_denom t).ne'

noncomputable def endpointCut (t : ℝ) : ℝ :=
  1 - Real.smoothTransition (t - 1 / 2)

lemma endpointCut_zero {t : ℝ} (ht : (3 / 2 : ℝ) ≤ t) : endpointCut t = 0 := by
  rw [endpointCut, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

lemma endpointCut_add_reflection (t : ℝ) : endpointCut t + endpointCut (2 - t) = 1 := by
  have hs := smoothTransition_add_reflection (t - 1 / 2)
  unfold endpointCut
  rw [show 2 - t - 1 / 2 = 1 - (t - 1 / 2) by ring]
  linarith

lemma contDiff_endpointCut : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) endpointCut := by
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

noncomputable def endpointFactor (β : ℝ) (t : ℝ) : ℂ :=
  (((2 - t) ^ β : ℝ) : ℂ) * (endpointCut t : ℂ)

lemma endpointFactor_zero (β : ℝ) {t : ℝ} (ht : (3 / 2 : ℝ) ≤ t) :
    endpointFactor β t = 0 := by
  simp [endpointFactor, endpointCut_zero ht]

lemma contDiff_endpointFactor (β : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (endpointFactor β) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t < 2
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp t
      ((Real.contDiffAt_rpow_const_of_ne (by linarith : 2 - t ≠ 0)).comp t
        (contDiffAt_const.sub contDiffAt_id))).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp t contDiff_endpointCut.contDiffAt)
  · have ht' : (3 / 2 : ℝ) < t := by linarith
    have heq : endpointFactor β =ᶠ[𝓝 t] (fun _ => (0 : ℂ)) :=
      Filter.mem_of_superset (Ioi_mem_nhds ht')
        (fun s hs => endpointFactor_zero β hs.le)
    exact contDiffAt_const.congr_of_eventuallyEq heq

noncomputable def endpointWeight (β : ℝ) (t : ℝ) : ℂ :=
  ((t ^ β : ℝ) : ℂ) * endpointFactor β t

lemma continuous_endpointWeight {β : ℝ} (hβ : 0 ≤ β) :
    Continuous (endpointWeight β) :=
  (Complex.continuous_ofReal.comp (Real.continuous_rpow_const hβ)).mul
    (contDiff_endpointFactor β).continuous

lemma endpointWeight_add_reflection (β : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    endpointWeight β t + endpointWeight β (2 - t) = (((t * (2 - t)) ^ β : ℝ) : ℂ) := by
  have hp := Real.mul_rpow (z := β) ht.1 (sub_nonneg.mpr ht.2)
  dsimp [endpointWeight, endpointFactor]
  rw [show 2 - (2 - t) = t by ring, hp]
  push_cast
  have hs := endpointCut_add_reflection t
  have hsc : (endpointCut t : ℂ) + (endpointCut (2 - t) : ℂ) = 1 := by exact_mod_cast hs
  linear_combination ((t ^ β : ℝ) : ℂ) * (((2 - t) ^ β : ℝ) : ℂ) * hsc

theorem endpoint_decomposition {β : ℝ} (hβ : 0 ≤ β) (q : ℂ) :
    (∫ z in (-1 : ℝ)..1, (((1 - z ^ 2) ^ β : ℝ) : ℂ) * Complex.exp (q * (z : ℂ))) =
      Complex.exp q * (∫ t in (0 : ℝ)..2, endpointWeight β t * Complex.exp ((-q) * (t : ℂ))) +
      Complex.exp (-q) * (∫ t in (0 : ℝ)..2, endpointWeight β t * Complex.exp (q * (t : ℂ))) := by
  have hW := continuous_endpointWeight hβ
  have hA : IntervalIntegrable
      (fun t : ℝ => endpointWeight β t * Complex.exp (q * ((1 - t : ℝ) : ℂ))) volume 0 2 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hB : IntervalIntegrable
      (fun t : ℝ => endpointWeight β (2 - t) * Complex.exp (q * ((1 - t : ℝ) : ℂ))) volume 0 2 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hAi : (∫ t in (0 : ℝ)..2, endpointWeight β t * Complex.exp (q * ((1 - t : ℝ) : ℂ))) =
      Complex.exp q * (∫ t in (0 : ℝ)..2, endpointWeight β t * Complex.exp ((-q) * (t : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [show q * ((1 - t : ℝ) : ℂ) = q + (-q) * (t : ℂ) by push_cast; ring,
      Complex.exp_add]
    ring
  have hBi : (∫ t in (0 : ℝ)..2, endpointWeight β (2 - t) * Complex.exp (q * ((1 - t : ℝ) : ℂ))) =
      Complex.exp (-q) * (∫ t in (0 : ℝ)..2, endpointWeight β t * Complex.exp (q * (t : ℂ))) := by
    calc
      _ = ∫ t in (0 : ℝ)..2, Complex.exp (-q) *
          (endpointWeight β (2 - t) * Complex.exp (q * ((2 - t : ℝ) : ℂ))) := by
        apply intervalIntegral.integral_congr
        intro t _
        dsimp only
        rw [show q * ((1 - t : ℝ) : ℂ) = -q + q * ((2 - t : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add]
        ring
      _ = Complex.exp (-q) * (∫ t in (0 : ℝ)..2,
          endpointWeight β (2 - t) * Complex.exp (q * ((2 - t : ℝ) : ℂ))) :=
        intervalIntegral.integral_const_mul _ _
      _ = _ := by
        congr 1
        simpa using intervalIntegral.integral_comp_sub_left
          (fun t : ℝ => endpointWeight β t * Complex.exp (q * (t : ℂ))) 2 (a := 0) (b := 2)
  calc
    _ = ∫ t in (0 : ℝ)..2, (((1 - (1 - t) ^ 2) ^ β : ℝ) : ℂ) *
        Complex.exp (q * ((1 - t : ℝ) : ℂ)) := by
      convert (intervalIntegral.integral_comp_sub_left
        (fun z : ℝ => (((1 - z ^ 2) ^ β : ℝ) : ℂ) * Complex.exp (q * (z : ℂ)))
        1 (a := 0) (b := 2)).symm using 1 <;> norm_num
    _ = ∫ t in (0 : ℝ)..2, (endpointWeight β t + endpointWeight β (2 - t)) *
        Complex.exp (q * ((1 - t : ℝ) : ℂ)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [endpointWeight_add_reflection β (by simpa using ht)]
      rw [show 1 - (1 - t) ^ 2 = t * (2 - t) by ring]
    _ = (∫ t in (0 : ℝ)..2, endpointWeight β t * Complex.exp (q * ((1 - t : ℝ) : ℂ))) +
        (∫ t in (0 : ℝ)..2, endpointWeight β (2 - t) * Complex.exp (q * ((1 - t : ℝ) : ℂ))) := by
      simp_rw [add_mul]
      exact intervalIntegral.integral_add hA hB
    _ = _ := by rw [hAi, hBi]

end Submission.Obl.br3_endpoint_expansion
