import Mathlib

open EuclideanGeometry Topology Filter Complex

/--
Prove that there are exactly three right triangles (up to orientation and translation) with integer side lengths and area equal to twice their perimeter.
-/
theorem putnam_1965_b3
: {(a, b, c) : ℤ × ℤ × ℤ | a > 0 ∧ a ≤ b ∧ c > 0 ∧ a^2 + b^2 = c^2 ∧ a*b/(2 : ℚ) = 2*(a + b + c)}.ncard = 3 :=
by
  let T : Set (ℤ × ℤ × ℤ) :=
    {((9 : ℤ), (40 : ℤ), (41 : ℤ)),
      ((10 : ℤ), (24 : ℤ), (26 : ℤ)),
      ((12 : ℤ), (16 : ℤ), (20 : ℤ))}
  have hset :
      {(a, b, c) : ℤ × ℤ × ℤ |
        a > 0 ∧ a ≤ b ∧ c > 0 ∧ a^2 + b^2 = c^2 ∧
          a*b/(2 : ℚ) = 2*(a + b + c)} = T := by
    ext x
    constructor
    · intro hx
      rcases x with ⟨a, b, c⟩
      rcases hx with ⟨ha_pos, hab, hc_pos, hpyth, harea⟩
      have harea_int : a * b = 4 * (a + b + c) := by
        have harea_cast : ((a * b : ℤ) : ℚ) = 4 * (((a + b + c : ℤ) : ℚ)) := by
          nlinarith [show (((a * b : ℤ) : ℚ) / 2) =
            2 * (((a + b + c : ℤ) : ℚ)) by simpa [Rat.divInt_eq_div] using harea]
        exact_mod_cast harea_cast
      have hsum_ne : a + b + c ≠ 0 := by omega
      have hprod : (a + b - c) * (a + b + c) = 2 * (a * b) := by
        nlinarith [hpyth]
      have hlinear : a + b - c = 8 := by
        have hprod8 : (a + b - c) * (a + b + c) = 8 * (a + b + c) := by
          nlinarith [hprod, harea_int]
        exact mul_left_cancel₀ hsum_ne (by nlinarith [hprod8])
      have hfactor : (a - 8) * (b - 8) = 32 := by
        nlinarith [harea_int, hlinear]
      have ha_lower : 9 ≤ a := by
        have ha_one : 1 ≤ a := by omega
        by_contra hle
        have ha_le_eight : a ≤ 8 := by omega
        interval_cases a <;> norm_num at hfactor <;> omega
      have ha_upper : a ≤ 13 := by
        by_contra hle
        have ha_ge_fourteen : 14 ≤ a := by omega
        nlinarith [hfactor, ha_ge_fourteen, hab]
      interval_cases a
      · norm_num at hfactor hlinear
        have hb : b = 40 := by omega
        have hc : c = 41 := by omega
        simp [T, hb, hc]
      · norm_num at hfactor hlinear
        have hb : b = 24 := by omega
        have hc : c = 26 := by omega
        simp [T, hb, hc]
      · norm_num at hfactor
        omega
      · norm_num at hfactor hlinear
        have hb : b = 16 := by omega
        have hc : c = 20 := by omega
        simp [T, hb, hc]
      · norm_num at hfactor
        omega
    · intro hx
      simp [T] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num
  have hTcard : T.ncard = 3 := by
    rw [Set.ncard_eq_three]
    refine ⟨((9 : ℤ), (40 : ℤ), (41 : ℤ)),
      ((10 : ℤ), (24 : ℤ), (26 : ℤ)),
      ((12 : ℤ), (16 : ℤ), (20 : ℤ)), ?_, ?_, ?_, ?_⟩
    · norm_num
    · norm_num
    · norm_num
    · simp [T]
  rw [hset]
  exact hTcard
