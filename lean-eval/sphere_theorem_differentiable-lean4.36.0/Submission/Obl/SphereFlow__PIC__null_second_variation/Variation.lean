import Submission.Obl.SphereFlow__PIC__null_second_variation.Algebra

/-!
# Proposition 8: nonnegativity of the second variation at a null frame

Let `R` be an algebraic tensor with nonnegative isotropic curvature on orthonormal four-frames,
`e` an orthonormal frame where the isotropic expression vanishes, and `w` four vectors orthogonal
to `e`. Along the Cayley families through `e` and through `(e₁, -e₀, e₃, -e₂)`, both with
velocity `2 w`, the isotropic expression is nonnegative and vanishes at `0`. The sum of the two
second-order coefficients is `8 Hform R e w`, which is therefore nonnegative.
-/

namespace Submission.Obl.SphereFlow__PIC__null_second_variation

open Finset

variable {n : ℕ}

lemma Q2_smul (R : Fin n → Fin n → Fin n → Fin n → ℝ) (x y : Fin 4 → Fin n → ℝ) (c : ℝ) :
    Q2 R x (fun a => c • y a) = c ^ 2 * Q2 R x y := by
  simp only [Q2, Q2t, Rm_smul1, Rm_smul2, Rm_smul3, Rm_smul4]
  ring

/-- Proposition 8: at a null frame of a PIC tensor the second variation form is nonnegative. -/
theorem Hform_nonneg {R : Fin n → Fin n → Fin n → Fin n → ℝ} (hR : Alg R)
    (hPIC : ∀ e : Fin 4 → Fin n → ℝ, ON e → 0 ≤ isoF R e)
    {e w : Fin 4 → Fin n → ℝ} (he : ON e) (hnull : isoF R e = 0)
    (hw : ∀ a b, ∑ i, w a i * e b i = 0) : 0 ≤ Hform R e w := by
  have h1 := Exp2.isoF_rule R (X := cay e w) (x := e) (y := fun a => (2 : ℝ) • w a)
    (z := fun a => ∑ b, (-2 * gram w a b) • e b) (fun a i => cay_exp2 e w a i)
  have h2 := Exp2.isoF_rule R (X := cay (rot e) w) (x := rot e) (y := fun a => (2 : ℝ) • w a)
    (z := fun a => ∑ b, (-2 * gram w a b) • rot e b) (fun a i => cay_exp2 (rot e) w a i)
  have hc0 : isoF R e + isoF R (rot e) = 0 := by rw [isoF_rot hR, hnull]; ring
  have hc2 : Df R e (fun a => ∑ b, (-2 * gram w a b) • e b) + Q2 R e (fun a => (2 : ℝ) • w a) +
      (Df R (rot e) (fun a => ∑ b, (-2 * gram w a b) • rot e b) +
        Q2 R (rot e) (fun a => (2 : ℝ) • w a)) = 8 * Hform R e w := by
    have hA := Q2_rot_add hR e w
    have hB := Df_rot_add hR e (fun a b => -2 * gram w a b)
    rw [Q2_smul, Q2_smul]
    linear_combination hB + 4 * hA + (2 * ∑ a, -2 * gram w a a) * hnull
  have hφ : ∀ s, 0 ≤ isoF R (cay e w s) + isoF R (cay (rot e) w s) := fun s =>
    add_nonneg (hPIC _ (cay_ON e w he hw s))
      (hPIC _ (cay_ON (rot e) w (rot_ON he) (rot_perp hw) s))
  have := Exp2.nonneg_c2 ((h1.add h2).congr (fun s => rfl) hc0 rfl hc2) hφ
  linarith

end Submission.Obl.SphereFlow__PIC__null_second_variation
