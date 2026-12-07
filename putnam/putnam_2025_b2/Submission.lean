import ChallengeDeps
import Submission.Helpers

open Set Real MeasureTheory Interval

namespace Submission

theorem putnam_2025_b2
    (f : ℝ → ℝ)
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_mono : StrictMonoOn f (Icc 0 1))
    (hf_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) :
    (∫ x in (0:ℝ)..1, x * f x) / (∫ x in (0:ℝ)..1, f x) <
    (∫ x in (0:ℝ)..1, x * (f x) ^ 2) / (∫ x in (0:ℝ)..1, (f x) ^ 2) := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hf1pos : 0 < f 1 := by
    have h : f 0 < f 1 := hf_mono h0I h1I zero_lt_one
    have h0 : 0 ≤ f 0 := hf_nonneg 0 h0I
    linarith
  have hf2_cont : ContinuousOn (fun x : ℝ => (f x) ^ 2) (Icc (0:ℝ) 1) := hf_cont.pow 2
  have hxf_cont : ContinuousOn (fun x : ℝ => x * f x) (Icc (0:ℝ) 1) :=
    continuous_id.continuousOn.mul hf_cont
  have hxf2_cont : ContinuousOn (fun x : ℝ => x * (f x) ^ 2) (Icc (0:ℝ) 1) :=
    continuous_id.continuousOn.mul hf2_cont
  have hf_int : IntervalIntegrable f volume (0:ℝ) 1 :=
    hf_cont.intervalIntegrable_of_Icc zero_le_one
  have hf2_int : IntervalIntegrable (fun x : ℝ => (f x) ^ 2) volume (0:ℝ) 1 :=
    hf2_cont.intervalIntegrable_of_Icc zero_le_one
  have hxf_int : IntervalIntegrable (fun x : ℝ => x * f x) volume (0:ℝ) 1 :=
    hxf_cont.intervalIntegrable_of_Icc zero_le_one
  have hxf2_int : IntervalIntegrable (fun x : ℝ => x * (f x) ^ 2) volume (0:ℝ) 1 :=
    hxf2_cont.intervalIntegrable_of_Icc zero_le_one
  -- Positivity of the two denominators and of the numerator `∫ x f x`.
  have hApos : 0 < ∫ x in (0:ℝ)..1, f x :=
    intervalIntegral.integral_pos zero_lt_one hf_cont
      (fun x hx => hf_nonneg x ⟨hx.1.le, hx.2⟩) ⟨1, h1I, hf1pos⟩
  have hCpos : 0 < ∫ x in (0:ℝ)..1, (f x) ^ 2 :=
    intervalIntegral.integral_pos zero_lt_one hf2_cont
      (fun x _ => sq_nonneg (f x)) ⟨1, h1I, by simpa using pow_pos hf1pos 2⟩
  have hBpos : 0 < ∫ x in (0:ℝ)..1, x * f x :=
    intervalIntegral.integral_pos zero_lt_one hxf_cont
      (fun x hx => mul_nonneg hx.1.le (hf_nonneg x ⟨hx.1.le, hx.2⟩))
      ⟨1, h1I, by simpa using hf1pos⟩
  -- `∫ x f x < ∫ f x`, so the weighted mean `c` lies in `[0,1)`.
  have hBA : (∫ x in (0:ℝ)..1, x * f x) < ∫ x in (0:ℝ)..1, f x := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one hxf_cont hf_cont ?_ ?_
    · intro x hx
      have hfx : 0 ≤ f x := hf_nonneg x ⟨hx.1.le, hx.2⟩
      nlinarith [hx.2]
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hpos : 0 < f (1 / 2) := by
        have h : f 0 < f (1 / 2) :=
          hf_mono h0I ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) < 1 / 2)
        have h0 : 0 ≤ f 0 := hf_nonneg 0 h0I
        linarith
      nlinarith
  set c : ℝ := (∫ x in (0:ℝ)..1, x * f x) / (∫ x in (0:ℝ)..1, f x) with hc
  have hcpos : 0 < c := by
    rw [hc]; exact div_pos hBpos hApos
  have hclt1 : c < 1 := by
    rw [hc]; exact (div_lt_one hApos).mpr hBA
  have hcIcc : c ∈ Icc (0 : ℝ) 1 := ⟨hcpos.le, hclt1.le⟩
  -- The key integral is strictly positive.
  have hkey : 0 < ∫ x in (0:ℝ)..1, (x - c) * f x * (f x - f c) := by
    refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨1, h1I, ?_⟩
    · exact ((continuous_id.continuousOn.sub continuousOn_const).mul hf_cont).mul
        (hf_cont.sub continuousOn_const)
    · intro x hx
      have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      have hfx : 0 ≤ f x := hf_nonneg x hxI
      rcases le_total x c with hxc | hcx
      · exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxc) hfx)
          (sub_nonpos.mpr (hf_mono.monotoneOn hxI hcIcc hxc))
      · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hcx) hfx)
          (sub_nonneg.mpr (hf_mono.monotoneOn hcIcc hxI hcx))
    · have hfc1 : f c < f 1 := hf_mono hcIcc h1I hclt1
      have h1c : (0 : ℝ) < 1 - c := by linarith
      have h2 : 0 < f 1 - f c := by linarith
      exact mul_pos (mul_pos h1c hf1pos) h2
  -- Expanding the key integral.
  have hcf_int : IntervalIntegrable (fun x : ℝ => (x - c) * f x) volume (0:ℝ) 1 :=
    ((continuous_id.continuousOn.sub continuousOn_const).mul hf_cont).intervalIntegrable_of_Icc
      zero_le_one
  have hcf2_int : IntervalIntegrable (fun x : ℝ => (x - c) * (f x) ^ 2) volume (0:ℝ) 1 :=
    ((continuous_id.continuousOn.sub continuousOn_const).mul hf2_cont).intervalIntegrable_of_Icc
      zero_le_one
  have hdec : ∫ x in (0:ℝ)..1, (x - c) * f x * (f x - f c)
      = (∫ x in (0:ℝ)..1, x * (f x) ^ 2) - c * (∫ x in (0:ℝ)..1, (f x) ^ 2) := by
    have step1 : ∫ x in (0:ℝ)..1, (x - c) * f x * (f x - f c)
        = ∫ x in (0:ℝ)..1, ((x - c) * (f x) ^ 2 - f c * ((x - c) * f x)) :=
      intervalIntegral.integral_congr (fun x _ => by ring)
    have step2 : ∫ x in (0:ℝ)..1, (x - c) * (f x) ^ 2
        = (∫ x in (0:ℝ)..1, x * (f x) ^ 2) - c * (∫ x in (0:ℝ)..1, (f x) ^ 2) := by
      have h : ∫ x in (0:ℝ)..1, (x - c) * (f x) ^ 2
          = ∫ x in (0:ℝ)..1, (x * (f x) ^ 2 - c * (f x) ^ 2) :=
        intervalIntegral.integral_congr (fun x _ => by ring)
      rw [h, intervalIntegral.integral_sub hxf2_int (hf2_int.const_mul c),
        intervalIntegral.integral_const_mul]
    have step3 : ∫ x in (0:ℝ)..1, (x - c) * f x = 0 := by
      have h : ∫ x in (0:ℝ)..1, (x - c) * f x = ∫ x in (0:ℝ)..1, (x * f x - c * f x) :=
        intervalIntegral.integral_congr (fun x _ => by ring)
      rw [h, intervalIntegral.integral_sub hxf_int (hf_int.const_mul c),
        intervalIntegral.integral_const_mul]
      have hAne : (∫ x in (0:ℝ)..1, f x) ≠ 0 := ne_of_gt hApos
      have hcA : c * (∫ x in (0:ℝ)..1, f x) = ∫ x in (0:ℝ)..1, x * f x := by
        rw [hc, div_mul_cancel₀ _ hAne]
      linarith
    rw [step1, intervalIntegral.integral_sub hcf2_int (hcf_int.const_mul (f c)),
      intervalIntegral.integral_const_mul, step2, step3]
    ring
  -- Conclude by clearing denominators.
  have hDC : c * (∫ x in (0:ℝ)..1, (f x) ^ 2) < ∫ x in (0:ℝ)..1, x * (f x) ^ 2 := by
    have h := hdec ▸ hkey
    linarith
  have hBC : (∫ x in (0:ℝ)..1, x * f x) * (∫ x in (0:ℝ)..1, (f x) ^ 2)
      < (∫ x in (0:ℝ)..1, x * (f x) ^ 2) * (∫ x in (0:ℝ)..1, f x) := by
    have h1 : ((∫ x in (0:ℝ)..1, x * f x) / (∫ x in (0:ℝ)..1, f x))
        * (∫ x in (0:ℝ)..1, (f x) ^ 2) < ∫ x in (0:ℝ)..1, x * (f x) ^ 2 := by
      rw [hc] at hDC
      exact hDC
    have h2 : (∫ x in (0:ℝ)..1, x * f x) * (∫ x in (0:ℝ)..1, (f x) ^ 2)
        / (∫ x in (0:ℝ)..1, f x) < ∫ x in (0:ℝ)..1, x * (f x) ^ 2 := by
      rwa [div_mul_eq_mul_div] at h1
    rwa [div_lt_iff₀ hApos] at h2
  rw [hc, div_lt_div_iff₀ hApos hCpos]
  exact hBC

end Submission
