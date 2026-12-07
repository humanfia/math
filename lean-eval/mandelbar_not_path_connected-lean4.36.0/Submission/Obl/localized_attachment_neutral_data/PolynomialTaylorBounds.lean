import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.SharpTaylor

open Set Polynomial

namespace Submission.Obl.localized_attachment_neutral_data

private lemma polynomial_segment_derivative (P : ℂ[X]) (a d : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => P.eval (a + (u : ℂ) * d))
      (P.derivative.eval (a + (t : ℂ) * d) * d) t := by
  simpa only [Function.comp_def, id, one_mul] using
    ((P.hasDerivAt (a + (t : ℂ) * d)).comp (t : ℂ)
      (((hasDerivAt_id (t : ℂ)).mul_const d).const_add a)).comp_ofReal

lemma polynomial_first_taylor_bound {P : ℂ[X]} {S : Set ℂ} {a b : ℂ} {M : ℝ}
    (hS : Convex ℝ S) (ha : a ∈ S) (hb : b ∈ S)
    (hM : ∀ z ∈ S, ‖P.derivative.derivative.eval z‖ ≤ M) :
    ‖P.eval b - P.eval a - P.derivative.eval a * (b - a)‖ ≤
      M * ‖b - a‖ ^ 2 / 2 := by
  let d := b - a
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + (t : ℂ) * d ∈ S := by
    intro t ht
    simpa only [Complex.real_smul, d] using hS.add_smul_sub_mem ha hb ht
  have hh := norm_first_taylor_remainder
    (f := fun t : ℝ => P.eval (a + (t : ℂ) * d))
    (f₁ := fun t : ℝ => P.derivative.eval (a + (t : ℂ) * d) * d)
    (f₂ := fun t : ℝ => P.derivative.derivative.eval (a + (t : ℂ) * d) * d ^ 2)
    (M := M * ‖d‖ ^ 2)
    (fun t _ => polynomial_segment_derivative P a d t)
    (fun t _ => by
      convert! (polynomial_segment_derivative P.derivative a d t).mul_const d using 1 <;> ring)
    (fun t ht => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (hM _ (hseg t ht)) (sq_nonneg _))
    1 (by norm_num)
  simpa [d] using hh

lemma polynomial_second_taylor_bound {P : ℂ[X]} {S : Set ℂ} {a b : ℂ} {M : ℝ}
    (hS : Convex ℝ S) (ha : a ∈ S) (hb : b ∈ S)
    (hM : ∀ z ∈ S, ‖P.derivative.derivative.derivative.eval z‖ ≤ M) :
    ‖P.eval b - P.eval a - P.derivative.eval a * (b - a) -
      P.derivative.derivative.eval a / 2 * (b - a) ^ 2‖ ≤
      M * ‖b - a‖ ^ 3 / 6 := by
  let d := b - a
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + (t : ℂ) * d ∈ S := by
    intro t ht
    simpa only [Complex.real_smul, d] using hS.add_smul_sub_mem ha hb ht
  have hh := norm_second_taylor_remainder
    (f := fun t : ℝ => P.eval (a + (t : ℂ) * d))
    (f₁ := fun t : ℝ => P.derivative.eval (a + (t : ℂ) * d) * d)
    (f₂ := fun t : ℝ => P.derivative.derivative.eval (a + (t : ℂ) * d) * d ^ 2)
    (f₃ := fun t : ℝ => P.derivative.derivative.derivative.eval (a + (t : ℂ) * d) * d ^ 3)
    (M := M * ‖d‖ ^ 3)
    (fun t _ => polynomial_segment_derivative P a d t)
    (fun t _ => by
      convert! (polynomial_segment_derivative P.derivative a d t).mul_const d using 1 <;> ring)
    (fun t _ => by
      convert! (polynomial_segment_derivative P.derivative.derivative a d t).mul_const (d ^ 2)
        using 1 <;> ring)
    (fun t ht => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (hM _ (hseg t ht)) (by positivity))
    1 (by norm_num)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero,
    one_smul, one_pow, mul_one, Complex.real_smul, Complex.ofReal_div] at hh
  push_cast at hh
  convert hh using 1 <;> dsimp only [d] <;> congr 1 <;> ring

/-- A midpoint Taylor estimate for the derivative trapezoid defect. -/
theorem polynomial_secant_trapezoid_bound {P : ℂ[X]} {S : Set ℂ}
    {p q : ℂ} {M : ℝ} (hS : Convex ℝ S) (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q)
    (hM : ∀ z ∈ S, ‖P.derivative.derivative.derivative.eval z‖ ≤ M) :
    ‖P.derivative.eval p + P.derivative.eval q -
      2 * ((P.eval p - P.eval q) / (p - q))‖ ≤ M / 3 * ‖p - q‖ ^ 2 := by
  let m : ℂ := (p + q) / 2
  have hm : m ∈ S := by
    convert hS.add_smul_sub_mem hq hp (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) using 1
    simp only [Complex.real_smul]
    norm_num
    dsimp [m]
    ring
  have hpm : p - m = (p - q) / 2 := by dsimp [m]; ring
  have hqm : q - m = -((p - q) / 2) := by dsimp [m]; ring
  have hnpm : ‖p - m‖ = ‖p - q‖ / 2 := by rw [hpm, norm_div, Complex.norm_ofNat]
  have hnqm : ‖q - m‖ = ‖p - q‖ / 2 := by rw [hqm, norm_neg, norm_div, Complex.norm_ofNat]
  have hp₁ := polynomial_first_taylor_bound (P := P.derivative) hS hm hp hM
  have hq₁ := polynomial_first_taylor_bound (P := P.derivative) hS hm hq hM
  have hp₂ := polynomial_second_taylor_bound hS hm hp hM
  have hq₂ := polynomial_second_taylor_bound hS hm hq hM
  rw [hnpm] at hp₁ hp₂
  rw [hnqm] at hq₁ hq₂
  have ha : ‖P.derivative.eval p + P.derivative.eval q - 2 * P.derivative.eval m‖ ≤
      M * ‖p - q‖ ^ 2 / 4 := by
    calc
      _ = ‖(P.derivative.eval p - P.derivative.eval m -
              P.derivative.derivative.eval m * (p - m)) +
            (P.derivative.eval q - P.derivative.eval m -
              P.derivative.derivative.eval m * (q - m))‖ := by
        congr 1
        rw [hpm, hqm]
        ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hp₁ hq₁)
      _ = _ := by ring
  have hb : ‖P.eval p - P.eval q - P.derivative.eval m * (p - q)‖ ≤
      M * ‖p - q‖ ^ 3 / 24 := by
    calc
      _ = ‖(P.eval p - P.eval m - P.derivative.eval m * (p - m) -
              P.derivative.derivative.eval m / 2 * (p - m) ^ 2) -
            (P.eval q - P.eval m - P.derivative.eval m * (q - m) -
              P.derivative.derivative.eval m / 2 * (q - m) ^ 2)‖ := by
        congr 1
        rw [hpm, hqm]
        ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hp₂ hq₂)
      _ = _ := by ring
  have hd : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hdn : 0 < ‖p - q‖ := norm_pos_iff.mpr hd
  have hc : ‖(P.eval p - P.eval q) / (p - q) - P.derivative.eval m‖ ≤
      M * ‖p - q‖ ^ 2 / 24 := by
    calc
      _ = ‖(P.eval p - P.eval q - P.derivative.eval m * (p - q)) / (p - q)‖ := by
        congr 1
        field_simp
      _ = ‖P.eval p - P.eval q - P.derivative.eval m * (p - q)‖ / ‖p - q‖ := norm_div _ _
      _ ≤ (M * ‖p - q‖ ^ 3 / 24) / ‖p - q‖ := div_le_div_of_nonneg_right hb hdn.le
      _ = _ := by field_simp
  calc
    _ = ‖(P.derivative.eval p + P.derivative.eval q - 2 * P.derivative.eval m) -
        2 * ((P.eval p - P.eval q) / (p - q) - P.derivative.eval m)‖ := by congr 1; ring
    _ ≤ ‖P.derivative.eval p + P.derivative.eval q - 2 * P.derivative.eval m‖ +
        2 * ‖(P.eval p - P.eval q) / (p - q) - P.derivative.eval m‖ := by
      simpa only [norm_mul, Complex.norm_ofNat] using norm_sub_le
        (P.derivative.eval p + P.derivative.eval q - 2 * P.derivative.eval m)
        (2 * ((P.eval p - P.eval q) / (p - q) - P.derivative.eval m))
    _ ≤ M * ‖p - q‖ ^ 2 / 4 + 2 * (M * ‖p - q‖ ^ 2 / 24) := by linarith
    _ = _ := by ring

/-- The sharp derivative trapezoid estimate, with constant one sixth. -/
theorem polynomial_secant_trapezoid_bound_sharp {P : ℂ[X]} {S : Set ℂ}
    {p q : ℂ} {M : ℝ} (hS : Convex ℝ S) (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q)
    (hM : ∀ z ∈ S, ‖P.derivative.derivative.derivative.eval z‖ ≤ M) :
    ‖P.derivative.eval p + P.derivative.eval q -
      2 * ((P.eval p - P.eval q) / (p - q))‖ ≤ M / 6 * ‖p - q‖ ^ 2 := by
  let d := p - q
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, q + (t : ℂ) * d ∈ S := by
    intro t ht
    simpa only [Complex.real_smul, d] using hS.add_smul_sub_mem hq hp ht
  have hh := norm_derivative_trapezoid
    (f := fun t : ℝ => P.eval (q + (t : ℂ) * d))
    (f₁ := fun t : ℝ => P.derivative.eval (q + (t : ℂ) * d) * d)
    (f₂ := fun t : ℝ => P.derivative.derivative.eval (q + (t : ℂ) * d) * d ^ 2)
    (f₃ := fun t : ℝ => P.derivative.derivative.derivative.eval (q + (t : ℂ) * d) * d ^ 3)
    (M := M * ‖d‖ ^ 3)
    (fun t _ => polynomial_segment_derivative P q d t)
    (fun t _ => by
      convert! (polynomial_segment_derivative P.derivative q d t).mul_const d using 1 <;> ring)
    (fun t _ => by
      convert! (polynomial_segment_derivative P.derivative.derivative q d t).mul_const (d ^ 2)
        using 1 <;> ring)
    (fun t ht => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (hM _ (hseg t ht)) (by positivity))
  have hd : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hdn : 0 < ‖p - q‖ := norm_pos_iff.mpr hd
  have hh' : ‖P.derivative.eval p * (p - q) + P.derivative.eval q * (p - q) -
      2 * (P.eval p - P.eval q)‖ ≤ M * ‖p - q‖ ^ 3 / 6 := by
    simpa [d, two_smul, two_mul] using hh
  have he : (P.derivative.eval p + P.derivative.eval q -
      2 * ((P.eval p - P.eval q) / (p - q))) * (p - q) =
      P.derivative.eval p * (p - q) + P.derivative.eval q * (p - q) -
        2 * (P.eval p - P.eval q) := by field_simp
  rw [← he, norm_mul] at hh'
  calc
    _ ≤ (M * ‖p - q‖ ^ 3 / 6) / ‖p - q‖ := (le_div_iff₀ hdn).mpr hh'
    _ = _ := by field_simp

end Submission.Obl.localized_attachment_neutral_data
