import Submission.Obl.br3_isotropic_uniform_rate_gap.StripSelection
import Submission.Obl.br3_isotropic_uniform_rate_gap.NestedGrid

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset
open scoped Classical

/-- Choose actual bounded velocities to represent occupied grid bins. -/
theorem exists_velocity_representatives {T : Type*} [Fintype T]
    (V : T → ℂ) (hV : ∀ t, ‖V t‖ ≤ 2) (M : ℕ) :
    ∃ rep : (Fin 2 → ℤ) → ℂ, (∀ b, ‖rep b‖ ≤ 2) ∧
      ∀ t k, (M : ℝ) * |complexVector (V t) k -
        complexVector (rep (vectorPrefix M 1 (complexVector (V t)))) k| ≤ 1 := by
  classical
  let bin := fun t => vectorPrefix M 1 (complexVector (V t))
  have hchoose (b : Fin 2 → ℤ) : ∃ z : ℂ, ‖z‖ ≤ 2 ∧
      ∀ t, bin t = b → ∀ k, (M : ℝ) * |complexVector (V t) k - complexVector z k| ≤ 1 := by
    by_cases hb : b ∈ univ.image bin
    · obtain ⟨t₀, ht₀, hbin⟩ := mem_image.mp hb
      refine ⟨V t₀, hV t₀, ?_⟩
      intro t ht k
      have hh : ⌊(M : ℝ) * complexVector (V t) k⌋ =
          ⌊(M : ℝ) * complexVector (V t₀) k⌋ := by
        simpa only [bin, vectorPrefix, scalarPrefix, pow_one] using
          congrFun (ht.trans hbin.symm) k
      have hdist := Int.abs_sub_lt_one_of_floor_eq_floor hh
      have hMabs : |(M : ℝ)| = (M : ℝ) := abs_of_nonneg (Nat.cast_nonneg M)
      have heq : (M : ℝ) * |complexVector (V t) k - complexVector (V t₀) k| =
          |(M : ℝ) * complexVector (V t) k - (M : ℝ) * complexVector (V t₀) k| := by
        calc
          _ = |(M : ℝ) * (complexVector (V t) k - complexVector (V t₀) k)| := by
            rw [abs_mul, hMabs]
          _ = _ := by congr 1; ring
      rw [heq]
      exact hdist.le
    · refine ⟨0, by norm_num, ?_⟩
      intro t ht
      exact False.elim (hb (ht ▸ mem_image_of_mem bin (mem_univ t)))
  choose rep hrep herror using hchoose
  exact ⟨rep, hrep, fun t k => herror (bin t) t rfl k⟩

/-- Coordinate bin prediction gives a uniform norm prediction. -/
theorem velocity_rep_norm_error {M : ℕ} (hM : 0 < M) {v z : ℂ}
    (herr : ∀ k : Fin 2, (M : ℝ) * |complexVector v k - complexVector z k| ≤ 1) :
    ‖v - z‖ ≤ 2 / (M : ℝ) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  apply (le_div_iff₀ hMr).mpr
  have hn := Complex.norm_le_abs_re_add_abs_im (v - z)
  have h₀ := herr 0
  have h₁ := herr 1
  change (M : ℝ) * |v.re - z.re| ≤ 1 at h₀
  change (M : ℝ) * |v.im - z.im| ≤ 1 at h₁
  have hh := mul_le_mul_of_nonneg_left hn hMr.le
  simp only [Complex.sub_re, Complex.sub_im] at hh
  nlinarith only [hh, h₀, h₁]

/-- A strip for the representative velocities contains the actual velocities
after adding their norm prediction error to its half-width. -/
theorem strip_of_representative {v v₀ z r : ℂ} {d a : ℝ}
    (hr : ‖r‖ = 1) (herr : ‖v - v₀‖ ≤ a) (hstrip : |((v₀ - z) * r).im| ≤ d) :
    |((v - z) * r).im| ≤ d + a := by
  have heq : (v - z) * r = (v₀ - z) * r + (v - v₀) * r := by ring
  rw [heq, Complex.add_im]
  calc
    _ ≤ |((v₀ - z) * r).im| + |((v - v₀) * r).im| := abs_add_le _ _
    _ ≤ d + ‖(v - v₀) * r‖ := add_le_add hstrip (Complex.abs_im_le_norm _)
    _ ≤ d + a := by simpa only [norm_mul, hr, mul_one] using add_le_add le_rfl herr

end Submission.Obl.br3_isotropic_uniform_rate_gap
