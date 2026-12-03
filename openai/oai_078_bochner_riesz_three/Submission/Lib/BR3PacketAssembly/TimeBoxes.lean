/-
Adapted from: here:o033
Time-box estimates developed by session x0111; definitions match o060 x0229 Systems.lean.
-/

import Mathlib

/-!
Dyadic time boxes and natural packet scales. The definitions match LOT o060
x0229, Systems.lean: the final time box is closed at time one. The estimates
here supply the uniform nearby-time hypothesis for the common-box Bessel API.
-/

open Set

namespace Submission.Lib.BR3PacketAssembly.TimeBoxes

open scoped Classical

noncomputable def exponent (e t : ℝ) : ℕ := ⌈t * Real.logb 2 (1 / e)⌉₊
noncomputable def box (n : ℕ) (x : ℝ) : ℤ := min ⌊x * (2 : ℝ) ^ n⌋ ((2 : ℤ) ^ n - 1)
noncomputable def center (n : ℕ) (k : ℤ) : ℝ := ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ n

/-- This includes the endpoint x=1 in the last box. -/
theorem box_bounds (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ box n x ∧ box n x < (2 : ℤ) ^ n ∧
      (box n x : ℝ) ≤ x * (2 : ℝ) ^ n ∧
      x * (2 : ℝ) ^ n ≤ (box n x : ℝ) + 1 := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hNi : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hfloor : 0 ≤ ⌊x * (2 : ℝ) ^ n⌋ := Int.floor_nonneg.mpr (mul_nonneg hx.1 hN.le)
  have hk0 : 0 ≤ box n x := le_min hfloor (by omega)
  have hklast : box n x ≤ (2 : ℤ) ^ n - 1 := min_le_right _ _
  refine ⟨hk0, by omega, ?_, ?_⟩
  · calc
      (box n x : ℝ) ≤ (⌊x * (2 : ℝ) ^ n⌋ : ℝ) := by
        exact Int.cast_le.mpr (min_le_left _ _)
      _ ≤ _ := Int.floor_le _
  · by_cases hlast : ⌊x * (2 : ℝ) ^ n⌋ ≤ (2 : ℤ) ^ n - 1
    · rw [box, min_eq_left hlast]
      exact (Int.lt_floor_add_one _).le
    · rw [box, min_eq_right (le_of_not_ge hlast)]
      have hxN := mul_le_mul_of_nonneg_right hx.2 hN.le
      push_cast
      nlinarith

theorem center_mem (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    center n (box n x) ∈ Icc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨hk0, hkN, _, _⟩ := box_bounds n hx
  have hk0' : (0 : ℝ) ≤ box n x := by exact_mod_cast hk0
  have hkN' : (box n x : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (show box n x + 1 ≤ (2 : ℤ) ^ n by omega)
  unfold center
  constructor
  · exact div_nonneg (by linarith) hN.le
  · apply (div_le_one hN).mpr
    linarith

theorem dist_center_le (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |x - center n (box n x)| ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ n := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨_, _, hlo, hhi⟩ := box_bounds n hx
  have hnum : |x * (2 : ℝ) ^ n - ((box n x : ℝ) + 1 / 2)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have heq : x - center n (box n x) =
      (x * (2 : ℝ) ^ n - ((box n x : ℝ) + 1 / 2)) / (2 : ℝ) ^ n := by
    unfold center
    field_simp
  rw [heq, abs_div, abs_of_pos hN]
  exact div_le_div_of_nonneg_right hnum hN.le

/-- The rounded dyadic boxes are no wider than the prescribed natural time scale. -/
theorem width_le {e : ℝ} (he : 0 < e) (t : ℝ) :
    1 / (2 : ℝ) ^ exponent e t ≤ e ^ t := by
  have hN : (1 / e) ^ t ≤ (2 : ℝ) ^ exponent e t := by
    calc
      (1 / e) ^ t = ((2 : ℝ) ^ Real.logb 2 (1 / e)) ^ t := by
        rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
          (one_div_pos.mpr he)]
      _ = (2 : ℝ) ^ (t * Real.logb 2 (1 / e)) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      _ ≤ (2 : ℝ) ^ (exponent e t : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  have h := one_div_le_one_div_of_le (Real.rpow_pos_of_pos (one_div_pos.mpr he) t) hN
  simpa only [one_div, Real.inv_rpow he.le, inv_inv] using h

noncomputable def velocityScale (lam e t : ℝ) : ℝ := lam ^ (-(1 : ℝ) / 2) * e ^ (-(t / 2))
noncomputable def positionScale (lam e t : ℝ) : ℝ := lam ^ (-(1 : ℝ) / 2) * e ^ (t / 2)

theorem natural_scale_facts {lam e t : ℝ} (hlam : 0 < lam) (he : 0 < e)
    (hPlanck : t * Real.log (1 / e) ≤ Real.log lam) :
    0 < velocityScale lam e t ∧ 0 < positionScale lam e t ∧
      lam * velocityScale lam e t ^ 2 = e ^ (-t) ∧
      (lam * velocityScale lam e t)⁻¹ = positionScale lam e t ∧
      velocityScale lam e t ≤ 1 := by
  have hr : lam * (lam ^ (-(1 : ℝ) / 2)) ^ 2 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ hlam.ne'
  have heps : (e ^ (-(t / 2))) ^ 2 = e ^ (-t) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]
    congr 1
    ring
  have hcancel : e ^ (-(t / 2)) * e ^ (t / 2) = 1 := by
    rw [← Real.rpow_add he]
    simp
  have hv : 0 < velocityScale lam e t := by unfold velocityScale; positivity
  have hp : 0 < positionScale lam e t := by unfold positionScale; positivity
  refine ⟨hv, hp, ?_, ?_, ?_⟩
  · unfold velocityScale
    rw [mul_pow]
    calc
      _ = (lam * (lam ^ (-(1 : ℝ) / 2)) ^ 2) * (e ^ (-(t / 2))) ^ 2 := by ring
      _ = _ := by rw [hr, one_mul, heps]
  · apply inv_eq_of_mul_eq_one_right
    unfold velocityScale positionScale
    calc
      _ = (lam * (lam ^ (-(1 : ℝ) / 2)) ^ 2) *
          (e ^ (-(t / 2)) * e ^ (t / 2)) := by ring
      _ = 1 := by rw [hr, hcancel, mul_one]
  · unfold velocityScale
    rw [Real.rpow_def_of_pos hlam, Real.rpow_def_of_pos he, ← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    rw [one_div, Real.log_inv] at hPlanck
    nlinarith

/-- The time-box hypothesis required by moving-time Bessel is automatic for
the packet scales, including the closed final box. -/
theorem natural_time_factor_le {lam e t x : ℝ} (hlam : 0 < lam) (he : 0 < e)
    (hx : x ∈ Icc (0 : ℝ) 1) (hPlanck : t * Real.log (1 / e) ≤ Real.log lam) :
    |(lam * velocityScale lam e t ^ 2) * (x - center (exponent e t) (box (exponent e t) x))| ≤ 1 := by
  have hscale := (natural_scale_facts hlam he hPlanck).2.2.1
  rw [hscale, abs_mul, abs_of_pos (Real.rpow_pos_of_pos he _)]
  calc
    _ ≤ e ^ (-t) * (1 / (2 : ℝ) ^ exponent e t) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos he _).le
      exact (dist_center_le _ hx).trans (div_le_div_of_nonneg_right (by norm_num)
        (by positivity))
    _ ≤ e ^ (-t) * e ^ t := mul_le_mul_of_nonneg_left (width_le he t)
      (Real.rpow_pos_of_pos he _).le
    _ = 1 := by rw [← Real.rpow_add he]; simp

/-- The number of possible dyadic time boxes costs at most one fixed
factor beyond the expected e^(-t). -/
theorem box_count_bound {e t : ℝ} (he : 0 < e) (he1 : e ≤ 1) (ht : 0 ≤ t) :
    (2 : ℝ) ^ exponent e t ≤ 2 * e ^ (-t) := by
  have hlogb : 0 ≤ Real.logb 2 (1 / e) := by
    unfold Real.logb
    exact div_nonneg (Real.log_nonneg ((one_le_div he).mpr he1))
      (Real.log_pos (by norm_num)).le
  have hceil : (exponent e t : ℝ) < t * Real.logb 2 (1 / e) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg ht hlogb)
  have hbase : (2 : ℝ) ^ (t * Real.logb 2 (1 / e)) = e ^ (-t) := by
    rw [mul_comm t (Real.logb 2 (1 / e)), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
        (one_div_pos.mpr he), one_div, Real.inv_rpow he.le, Real.rpow_neg he.le]
  calc
    (2 : ℝ) ^ exponent e t = (2 : ℝ) ^ (exponent e t : ℝ) :=
      (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ (t * Real.logb 2 (1 / e) + 1) :=
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hceil).le
    _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one, hbase]; ring

/-- The preliminary-growth time count has precisely depth t and a fixed
logarithmic rounding cost. -/
theorem log_box_count_bound {e t : ℝ} (he : 0 < e) (he1 : e ≤ 1) (ht : 0 ≤ t) :
    Real.log ((2 : ℝ) ^ exponent e t) ≤ t * Real.log (1 / e) + Real.log 2 := by
  have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ exponent e t)
    (box_count_bound he he1 ht)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.rpow_pos_of_pos he _).ne',
    Real.log_rpow he] at h
  rw [one_div, Real.log_inv]
  nlinarith only [h]

/-- The center label remembers the exact integer time box. -/
theorem center_injective (n : ℕ) : Function.Injective (center n) := by
  intro k l hkl
  have hN : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hnum := (div_left_inj' hN).mp hkl
  have hcast : (k : ℝ) = l := add_right_cancel hnum
  exact_mod_cast hcast

theorem abs_center_sub (n : ℕ) (k l : ℤ) :
    |center n k - center n l| = |(k : ℝ) - l| / (2 : ℝ) ^ n := by
  have hsub : center n k - center n l = ((k : ℝ) - l) / (2 : ℝ) ^ n := by
    unfold center
    ring
  rw [hsub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]

/-- A single parity of the dyadic centers has the exact separation required
by positive transport. This charges only a two-color finite selection. -/
theorem center_separated_same_parity {e t : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (ht : 0 ≤ t) {k l : ℤ} (hne : k ≠ l) (hparity : k % 2 = l % 2) :
    e ^ t ≤ |center (exponent e t) k - center (exponent e t) l| := by
  have hgap : (2 : ℤ) ≤ |k - l| := by
    by_cases hkl : k ≤ l
    · rw [abs_of_nonpos (sub_nonpos.mpr hkl)]
      omega
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hkl))]
      omega
  have hgapR : (2 : ℝ) ≤ |(k : ℝ) - l| := by exact_mod_cast hgap
  have hN : (0 : ℝ) < 2 ^ exponent e t := by positivity
  have hprod : e ^ t * (2 : ℝ) ^ exponent e t ≤ 2 := by
    calc
      _ ≤ e ^ t * (2 * e ^ (-t)) :=
        mul_le_mul_of_nonneg_left (box_count_bound he he1 ht) (Real.rpow_pos_of_pos he _).le
      _ = 2 * (e ^ t * e ^ (-t)) := by ring
      _ = 2 := by rw [← Real.rpow_add he]; simp
  calc
    _ ≤ 2 / (2 : ℝ) ^ exponent e t := (le_div_iff₀ hN).mpr hprod
    _ ≤ _ := by
      rw [abs_center_sub]
      exact div_le_div_of_nonneg_right hgapR hN.le

end Submission.Lib.BR3PacketAssembly.TimeBoxes
