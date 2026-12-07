import Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse

namespace Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain

open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse

noncomputable def paramP (n : ℕ) (s : ℝ) : ℝ :=
  if s ≤ 1/2 then 1 - 1/(1+((n : ℝ)-2)*s^2) else 1-4/((n : ℝ)-2+8*s)

noncomputable def eta (n : ℕ) (a b p : ℝ) : ℝ :=
  b - (1+((n : ℝ)-2)*b)/(n : ℝ) +
    (1-p)*(1+((n : ℝ)-2)*b)^2/((n : ℝ)*(1+2*((n : ℝ)-1)*a))

set_option maxHeartbeats 800000 in
lemma parameter_estimates {n : ℕ} (hn : 4 ≤ n) {s : ℝ} (hs : 0 < s) :
    paramP n s < 1 ∧
    0 < eta n (paramA n s) (paramB s) (paramP n s) ∧
    0 ≤ (1-paramP n s)*(2*paramA n s-paramP n s-2*paramB s*(1-paramP n s)) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : 0 < (n : ℝ)-1 := by linarith
  have hn2 : 0 < (n : ℝ)-2 := by linarith
  have hd : 0 < 1+((n : ℝ)-2)*s^2 := by positivity
  have hu : 0 < 1+((n : ℝ)-2)*s := by positivity
  have hw : 0 < 1+(n : ℝ)*s := by positivity
  by_cases hb : s ≤ 1/2
  · simp only [paramA, paramB, paramP, ite_eq_left hb]
    have hk : 1 + 2*((n : ℝ)-1)*
        ((2*s+((n : ℝ)-2)*s^2)/(2*(1+((n : ℝ)-2)*s^2))) =
        (1+((n : ℝ)-2)*s)*(1+(n : ℝ)*s)/(1+((n : ℝ)-2)*s^2) := by
      field_simp
      ring
    have he : eta n ((2*s+((n : ℝ)-2)*s^2)/(2*(1+((n : ℝ)-2)*s^2)))
        s (1-1/(1+((n : ℝ)-2)*s^2)) = 2*s^2/(1+(n : ℝ)*s) := by
      unfold eta
      rw [hk]
      field_simp
      ring
    have hc : 2*((2*s+((n : ℝ)-2)*s^2)/(2*(1+((n : ℝ)-2)*s^2))) -
        (1-1/(1+((n : ℝ)-2)*s^2))-2*s*(1-(1-1/(1+((n : ℝ)-2)*s^2))) = 0 := by
      field_simp
      ring
    refine ⟨?_, ?_, ?_⟩
    · have := one_div_pos.mpr hd
      linarith
    · rw [he]
      positivity
    · rw [hc, mul_zero]
  · have hs' : 1/2 < s := lt_of_not_ge hb
    have hd' : 0 < (n : ℝ)-2+8*s := by positivity
    have hk : 0 < 1+2*((n : ℝ)-1)*s := by positivity
    simp only [paramA, paramB, paramP, ite_eq_right hb]
    have he : eta n s (1/2) (1-4/((n : ℝ)-2+8*s)) =
        (n : ℝ)/((1+2*((n : ℝ)-1)*s)*((n : ℝ)-2+8*s)) := by
      unfold eta
      field_simp
      ring
    refine ⟨?_, ?_, ?_⟩
    · have := div_pos (by norm_num : (0 : ℝ) < 4) hd'
      linarith
    · rw [he]
      positivity
    · have h₁ : 0 ≤ 1-(1-4/((n : ℝ)-2+8*s)) := by
        have := div_pos (by norm_num : (0 : ℝ) < 4) hd'
        linarith
      have h₂ : 0 ≤ 2*s-(1-4/((n : ℝ)-2+8*s))-2*(1/2)*(1-(1-4/((n : ℝ)-2+8*s))) := by
        linarith
      exact mul_nonneg h₁ h₂

end Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain
