-- Adapted from this LOT tree, obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- session x0227, branch x0227, commit 813bd77, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/TimeBoxes.lean.
-- Only the namespace and the module paths were changed (and, where noted, the class bounds).
import Mathlib
import Submission.Obl.br3_strong_of_restricted_measurable

namespace Submission.Obl.br3_packet_preliminary_rate.TimeBoxes

open Set

noncomputable def index (n : ℕ) (x : ℝ) : ℤ := min ⌊x * 2 ^ n⌋ (2 ^ n - 1)

noncomputable def center (n : ℕ) (k : ℤ) : ℝ := ((k : ℝ) + 1 / 2) / 2 ^ n

/-- The final dyadic box includes the endpoint one. -/
theorem index_bounds (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ index n x ∧ index n x < (2 : ℤ) ^ n ∧
    (index n x : ℝ) ≤ x * 2 ^ n ∧ x * 2 ^ n ≤ (index n x : ℝ) + 1 := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hNi : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hf0 : 0 ≤ ⌊x * 2 ^ n⌋ := Int.floor_nonneg.mpr (mul_nonneg hx.1 hN.le)
  have hk0 : 0 ≤ index n x := le_min hf0 (by omega)
  have hklt : index n x < (2 : ℤ) ^ n := (min_le_right _ _).trans_lt (by omega)
  have hkfloor : (index n x : ℝ) ≤ (⌊x * (2 : ℝ) ^ n⌋ : ℝ) := by
    dsimp only [index]
    exact_mod_cast (min_le_left ⌊x * (2 : ℝ) ^ n⌋ ((2 : ℤ) ^ n - 1))
  have hkx : (index n x : ℝ) ≤ x * 2 ^ n := hkfloor.trans (Int.floor_le _)
  refine ⟨hk0, hklt, hkx, ?_⟩
  by_cases hf : ⌊x * (2 : ℝ) ^ n⌋ ≤ (2 : ℤ) ^ n - 1
  · simpa only [index, min_eq_left hf] using (Int.lt_floor_add_one (x * (2 : ℝ) ^ n)).le
  · have heq : index n x = (2 : ℤ) ^ n - 1 := min_eq_right (le_of_lt (lt_of_not_ge hf))
    rw [heq]
    push_cast
    nlinarith [hx.2]

theorem center_mem (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    center n (index n x) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hk0, hklt, _, _⟩ := index_bounds n hx
  have hk0' : (0 : ℝ) ≤ index n x := by exact_mod_cast hk0
  have hk1 : (index n x : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (show index n x + 1 ≤ (2 : ℤ) ^ n by omega)
  constructor
  · dsimp [center]
    positivity
  · dsimp [center]
    rw [div_le_one (by positivity)]
    linarith

theorem abs_sub_center_le (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |x - center n (index n x)| ≤ ((2 : ℝ) ^ n)⁻¹ := by
  obtain ⟨_, _, hlo, hhi⟩ := index_bounds n hx
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  rw [abs_le]
  constructor
  · dsimp [center]
    apply (le_of_mul_le_mul_right _ hN)
    field_simp
    linarith
  · dsimp [center]
    apply (le_of_mul_le_mul_right _ hN)
    field_simp
    linarith

/-- The ceil defining a natural time-box depth makes its length no larger
than the prescribed real power. -/
theorem length_le_rpow {ε t : ℝ} (hε : 0 < ε) :
    ((2 : ℝ) ^ ⌈t * Real.logb 2 (1 / ε)⌉₊)⁻¹ ≤ ε ^ t := by
  have hbase : (1 / ε) ^ t ≤ (2 : ℝ) ^ ⌈t * Real.logb 2 (1 / ε)⌉₊ := by
    have h := Submission.Obl.br3_strong_of_restricted_measurable.le_two_pow_ceil_logb
      (lam := (1 / ε) ^ t) (Real.rpow_pos_of_pos (by positivity) t)
    simpa only [Real.logb_rpow_eq_mul_logb_of_pos (by positivity : 0 < 1 / ε)] using h
  have hi := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) t) hbase
  simpa only [one_div, inv_inv, Real.inv_rpow hε.le] using hi

end Submission.Obl.br3_packet_preliminary_rate.TimeBoxes
