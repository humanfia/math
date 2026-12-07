import Submission.Port.RealIrreducible
import Mathlib

/-! Taylor remainder bounds with their factorial constants. -/

open Set Filter Topology

namespace Submission.Obl.localized_attachment_neutral_data

theorem norm_first_taylor_remainder {f f₁ f₂ : ℝ → ℂ} {M : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ t) t)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖f₂ t‖ ≤ M) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖f t - f 0 - t • f₁ 0‖ ≤ M * t ^ 2 / 2 := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, ‖f₁ t - f₁ 0‖ ≤ M * t := by
    have hh := norm_image_sub_le_of_norm_deriv_right_le_segment
      (fun t ht => (hf₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf₁ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => hM t (Ico_subset_Icc_self ht))
    simpa only [sub_zero] using hh
  have hR : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u => f u - f 0 - u • f₁ 0) (f₁ t - f₁ 0) t := by
    intro t ht
    convert! ((hf t ht).sub_const (f 0)).sub
      ((hasDerivAt_id t).smul_const (f₁ 0)) using 1 <;> simp
  have hB : ∀ t : ℝ, HasDerivAt (fun u : ℝ => M * u ^ 2 / 2) (M * t) t := by
    intro t
    convert! (((hasDerivAt_id t).pow 2).const_mul M).div_const 2 using 1 <;>
      simp only [id] <;> ring
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (hR t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hR t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp) hB (fun t ht => hd t (Ico_subset_Icc_self ht))

theorem norm_second_taylor_remainder {f f₁ f₂ f₃ : ℝ → ℂ} {M : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ t) t)
    (hf₂ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ t) t)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖f₃ t‖ ≤ M) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖f t - f 0 - t • f₁ 0 - (t ^ 2 / 2) • f₂ 0‖ ≤ M * t ^ 3 / 6 := by
  have hd := norm_first_taylor_remainder hf₁ hf₂ hM
  have hR : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u => f u - f 0 - u • f₁ 0 - (u ^ 2 / 2) • f₂ 0)
        (f₁ t - f₁ 0 - t • f₂ 0) t := by
    intro t ht
    have hs : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
      convert! ((hasDerivAt_id t).pow 2).div_const 2 using 1 <;> simp only [id] <;> ring
    convert! (((hf t ht).sub_const (f 0)).sub
      ((hasDerivAt_id t).smul_const (f₁ 0))).sub (hs.smul_const (f₂ 0)) using 1 <;> simp
  have hB : ∀ t : ℝ, HasDerivAt (fun u : ℝ => M * u ^ 3 / 6) (M * t ^ 2 / 2) t := by
    intro t
    convert! (((hasDerivAt_id t).pow 3).const_mul M).div_const 6 using 1 <;>
      simp only [id] <;> ring
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (hR t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hR t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp) hB (fun t ht => hd t (Ico_subset_Icc_self ht))

/-- The sharp third-derivative bound for the trapezoid defect. -/
theorem norm_derivative_trapezoid {f f₁ f₂ f₃ : ℝ → ℂ} {M : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ t) t)
    (hf₂ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ t) t)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖f₃ t‖ ≤ M) :
    ‖f₁ 1 + f₁ 0 - 2 • (f 1 - f 0)‖ ≤ M / 6 := by
  have hD : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u => u • f₂ u - f₁ u + f₁ 0) (t • f₃ t) t := by
    intro t ht
    convert! ((((hasDerivAt_id t).smul (hf₂ t ht)).sub (hf₁ t ht)).add_const (f₁ 0))
      using 1 <;> simp
  have hB : ∀ t : ℝ, HasDerivAt (fun u : ℝ => M * u ^ 2 / 2) (M * t) t := by
    intro t
    convert! (((hasDerivAt_id t).pow 2).const_mul M).div_const 2 using 1 <;>
      simp only [id] <;> ring
  have hDnorm : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖t • f₂ t - f₁ t + f₁ 0‖ ≤ M * t ^ 2 / 2 := by
    apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hD t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp) hB
    intro t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, mul_comm M t]
    exact mul_le_mul_of_nonneg_left (hM t (Ico_subset_Icc_self ht)) ht.1
  have hE : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u => u • (f₁ u + f₁ 0) - (2 : ℝ) • (f u - f 0))
        (t • f₂ t - f₁ t + f₁ 0) t := by
    intro t ht
    convert! (((hasDerivAt_id t).smul ((hf₁ t ht).add_const (f₁ 0))).sub
      (((hf t ht).sub_const (f 0)).const_smul (2 : ℝ))) using 1 <;> simp only [id, one_smul, two_smul] <;> abel
  have hC : ∀ t : ℝ, HasDerivAt (fun u : ℝ => M * u ^ 3 / 6) (M * t ^ 2 / 2) t := by
    intro t
    convert! (((hasDerivAt_id t).pow 3).const_mul M).div_const 6 using 1 <;>
      simp only [id] <;> ring
  have hh := image_norm_le_of_norm_deriv_right_le_deriv_boundary (x := 1)
    (fun t ht => (hE t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hE t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp) hC (fun t ht => hDnorm t (Ico_subset_Icc_self ht))
    (by norm_num)
  simpa only [one_smul, one_pow, mul_one, two_smul] using hh

end Submission.Obl.localized_attachment_neutral_data
