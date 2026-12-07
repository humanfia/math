import Submission.Obl.Root.Resolvent

set_option autoImplicit false

namespace Submission.Obl.Root

open Finset

lemma geometric_square_hasSum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun s : ℕ => (s : ℝ)^2*q^s) (q*(1+q)/(1-q)^3) := by
  have hqn : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have h0 := hasSum_geometric_of_lt_one hq0 hq1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hqn
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hqn
  let K := ∑' s : ℕ, (s : ℝ)^2*q^s
  have htail := ((h2.hasSum.add (h1.mul_left 2)).add h0).mul_left q
  have hterm : (fun s : ℕ => q*((s : ℝ)^2*q^s+2*((s : ℝ)*q^s)+q^s)) =
      (fun s : ℕ => ((s+1 : ℕ) : ℝ)^2*q^(s+1)) := by
    funext s
    push_cast
    rw [pow_succ]
    ring
  rw [hterm] at htail
  have hshift : K = q*(K+2*(q/(1-q)^2)+(1-q)⁻¹) := by
    simpa only [K, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add,
      htail.tsum_eq] using h2.tsum_eq_zero_add
  have hK : K*(1-q) = q*(2*(q/(1-q)^2)+(1-q)⁻¹) := by linarith [hshift]
  have hp : 1-q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  have hvalue : K = q*(1+q)/(1-q)^3 := by
    calc
      _ = (q*(2*(q/(1-q)^2)+(1-q)⁻¹))/(1-q) := (eq_div_iff hp).mpr hK
      _ = _ := by field_simp; ring
  exact hvalue ▸ h2.hasSum

lemma geometric_second_moment (t : ℕ) :
    HasSum (fun s : ℕ => kill t*survive t^s*(s : ℝ)^2) (2*(t : ℝ)^2+(t : ℝ)) := by
  have h := (geometric_square_hasSum (survive_nonneg t) (survive_lt_one t)).mul_left (kill t)
  have hv : kill t*(survive t*(1+survive t)/(1-survive t)^3) =
      2*(t : ℝ)^2+(t : ℝ) := by
    have ht : (t : ℝ)+1 ≠ 0 := ne_of_gt (by positivity)
    dsimp [kill, survive]
    field_simp
    <;> ring
  rw [hv] at h
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

lemma survive_pow_le_half (t : ℕ) (ht : 1 ≤ t) : survive t^t ≤ 1/2 := by
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast ht
  have htne : (t : ℝ) ≠ 0 := ne_of_gt ht0
  have hBern := one_add_mul_le_pow (a := (t : ℝ)⁻¹) (by linarith [inv_nonneg.mpr ht0.le]) t
  have hb : 2 ≤ (1+(t : ℝ)⁻¹)^t := by
    simpa only [mul_inv_cancel₀ htne, one_add_one_eq_two] using hBern
  have hbase : (1+(t : ℝ)⁻¹)*survive t = 1 := by
    have ht1 : (t : ℝ)+1 ≠ 0 := ne_of_gt (by positivity)
    unfold survive kill
    field_simp
    <;> ring
  have hprod : (1+(t : ℝ)⁻¹)^t*survive t^t = 1 := by
    rw [← mul_pow, hbase, one_pow]
  have h := mul_le_mul_of_nonneg_right hb (pow_nonneg (survive_nonneg t) t)
  nlinarith

end Submission.Obl.Root
