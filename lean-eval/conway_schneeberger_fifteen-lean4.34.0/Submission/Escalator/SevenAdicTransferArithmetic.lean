import Submission.Escalator.SevenAdicGenusArithmetic

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem

namespace Submission.Escalator

private theorem exists_signed_sum_dvd_three (x y z : ℤ)
    (hresidue : (x ^ 2 + y ^ 2 + 7 * z ^ 2) % 3 = 0 ∨
      (x ^ 2 + y ^ 2 + 7 * z ^ 2) % 3 = 2) :
    ∃ X Y Z : ℤ, X ^ 2 = x ^ 2 ∧ Y ^ 2 = y ^ 2 ∧ Z ^ 2 = z ^ 2 ∧
      3 ∣ X + Y + Z := by
  have hxLt := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 3)
  have hyLt := Int.emod_lt_of_pos y (by norm_num : (0 : ℤ) < 3)
  have hzLt := Int.emod_lt_of_pos z (by norm_num : (0 : ℤ) < 3)
  have hxNonneg := Int.emod_nonneg x (by norm_num : (3 : ℤ) ≠ 0)
  have hyNonneg := Int.emod_nonneg y (by norm_num : (3 : ℤ) ≠ 0)
  have hzNonneg := Int.emod_nonneg z (by norm_num : (3 : ℤ) ≠ 0)
  have hxMod : x ≡ x % 3 [ZMOD 3] := by simp [Int.ModEq]
  have hyMod : y ≡ y % 3 [ZMOD 3] := by simp [Int.ModEq]
  have hzMod : z ≡ z % 3 [ZMOD 3] := by simp [Int.ModEq]
  interval_cases hx : x % 3 <;> interval_cases hy : y % 3 <;>
    interval_cases hz : z % 3
  all_goals norm_num [Int.add_emod, Int.mul_emod, pow_two, hx, hy, hz] at hresidue
  all_goals first
    | exact ⟨x, y, z, rfl, rfl, rfl, by
        apply Int.modEq_zero_iff_dvd.mp
        have h := (hxMod.add hyMod).add hzMod
        norm_num [Int.ModEq] at h ⊢
        exact h⟩
    | exact ⟨-x, y, z, by ring, rfl, rfl, by
        apply Int.modEq_zero_iff_dvd.mp
        have h := (hxMod.neg.add hyMod).add hzMod
        norm_num [Int.ModEq] at h ⊢
        exact h⟩
    | exact ⟨x, -y, z, rfl, by ring, rfl, by
        apply Int.modEq_zero_iff_dvd.mp
        have h := (hxMod.add hyMod.neg).add hzMod
        norm_num [Int.ModEq] at h ⊢
        exact h⟩
    | exact ⟨x, y, -z, rfl, rfl, by ring, by
        apply Int.modEq_zero_iff_dvd.mp
        have h := (hxMod.add hyMod).add hzMod.neg
        norm_num [Int.ModEq] at h ⊢
        exact h⟩

theorem sevenAdic_represents_of_F_of_mod_three {m : ℕ}
    (hF : Represents determinantSevenFForm (m : ℤ))
    (hm : m % 3 = 0 ∨ m % 3 = 2) :
    Represents sevenAdicTernaryForm (m : ℤ) := by
  obtain ⟨x, hx⟩ := hF
  rw [evalQ_determinantSevenFForm] at hx
  have hmod := congrArg (fun value : ℤ => value % 3) hx
  have hresidue : (x 0 ^ 2 + x 1 ^ 2 + 7 * x 2 ^ 2) % 3 = 0 ∨
      (x 0 ^ 2 + x 1 ^ 2 + 7 * x 2 ^ 2) % 3 = 2 := by
    rcases hm with hm | hm
    · left
      calc
        (x 0 ^ 2 + x 1 ^ 2 + 7 * x 2 ^ 2) % 3 = ((m : ℕ) : ℤ) % 3 := hmod
        _ = ((m % 3 : ℕ) : ℤ) := (Int.natCast_emod m 3).symm
        _ = 0 := by rw [hm]; rfl
    · right
      calc
        (x 0 ^ 2 + x 1 ^ 2 + 7 * x 2 ^ 2) % 3 = ((m : ℕ) : ℤ) % 3 := hmod
        _ = ((m % 3 : ℕ) : ℤ) := (Int.natCast_emod m 3).symm
        _ = 2 := by rw [hm]; rfl
  obtain ⟨X, Y, Z, hX, hY, hZ, hsumDiv⟩ :=
    exists_signed_sum_dvd_three (x 0) (x 1) (x 2) hresidue
  obtain ⟨q, hsum⟩ := hsumDiv
  have hsum' : X + Y + Z = 3 * q := by simpa using hsum
  have hYvalue : Y = 3 * q - X - Z := by linarith only [hsum']
  refine ⟨![-q - 2 * Z, q - X, q - Z], ?_⟩
  rw [evalQ_sevenAdicTernaryForm]
  simp
  have hrepresented : X ^ 2 + Y ^ 2 + 7 * Z ^ 2 = (m : ℤ) := by
    rw [hX, hY, hZ]
    exact hx
  rw [← hrepresented, hYvalue]
  ring

private theorem parity_transfer_selector (x y z : ℤ)
    (hresidue : (x ^ 2 + y ^ 2 + 7 * z ^ 2) % 4 = 0 ∨
      (x ^ 2 + y ^ 2 + 7 * z ^ 2) % 4 = 1) :
    2 ∣ z - y ∨ 2 ∣ z - x := by
  have hxLt := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 4)
  have hyLt := Int.emod_lt_of_pos y (by norm_num : (0 : ℤ) < 4)
  have hzLt := Int.emod_lt_of_pos z (by norm_num : (0 : ℤ) < 4)
  have hxNonneg := Int.emod_nonneg x (by norm_num : (4 : ℤ) ≠ 0)
  have hyNonneg := Int.emod_nonneg y (by norm_num : (4 : ℤ) ≠ 0)
  have hzNonneg := Int.emod_nonneg z (by norm_num : (4 : ℤ) ≠ 0)
  have hxModFour : x ≡ x % 4 [ZMOD 4] := by simp [Int.ModEq]
  have hyModFour : y ≡ y % 4 [ZMOD 4] := by simp [Int.ModEq]
  have hzModFour : z ≡ z % 4 [ZMOD 4] := by simp [Int.ModEq]
  have hxMod : x ≡ x % 4 [ZMOD 2] :=
    Int.ModEq.of_dvd (by norm_num : (2 : ℤ) ∣ 4) hxModFour
  have hyMod : y ≡ y % 4 [ZMOD 2] :=
    Int.ModEq.of_dvd (by norm_num : (2 : ℤ) ∣ 4) hyModFour
  have hzMod : z ≡ z % 4 [ZMOD 2] :=
    Int.ModEq.of_dvd (by norm_num : (2 : ℤ) ∣ 4) hzModFour
  interval_cases hx : x % 4 <;> interval_cases hy : y % 4 <;>
    interval_cases hz : z % 4
  all_goals norm_num [Int.add_emod, Int.mul_emod, pow_two, hx, hy, hz] at hresidue
  all_goals first
    | left
      apply Int.modEq_zero_iff_dvd.mp
      have h := hzMod.sub hyMod
      norm_num [Int.ModEq] at h ⊢
      exact h
    | right
      apply Int.modEq_zero_iff_dvd.mp
      have h := hzMod.sub hxMod
      norm_num [Int.ModEq] at h ⊢
      exact h

theorem sevenAdic_represents_of_F_of_mod_four {m : ℕ}
    (hF : Represents determinantSevenFForm (m : ℤ))
    (hm : m % 4 = 0 ∨ m % 4 = 1) :
    Represents sevenAdicTernaryForm (m : ℤ) := by
  obtain ⟨x, hx⟩ := hF
  rw [evalQ_determinantSevenFForm] at hx
  have hmod := congrArg (fun value : ℤ => value % 4) hx
  have hresidue : (x 0 ^ 2 + x 1 ^ 2 + 7 * x 2 ^ 2) % 4 = 0 ∨
      (x 0 ^ 2 + x 1 ^ 2 + 7 * x 2 ^ 2) % 4 = 1 := by
    rcases hm with hm | hm
    · left
      calc
        (x 0 ^ 2 + x 1 ^ 2 + 7 * x 2 ^ 2) % 4 = ((m : ℕ) : ℤ) % 4 := hmod
        _ = ((m % 4 : ℕ) : ℤ) := (Int.natCast_emod m 4).symm
        _ = 0 := by rw [hm]; rfl
    · right
      calc
        (x 0 ^ 2 + x 1 ^ 2 + 7 * x 2 ^ 2) % 4 = ((m : ℕ) : ℤ) % 4 := hmod
        _ = ((m % 4 : ℕ) : ℤ) := (Int.natCast_emod m 4).symm
        _ = 1 := by rw [hm]; rfl
  rcases parity_transfer_selector (x 0) (x 1) (x 2) hresidue with hy | hxz
  · obtain ⟨q, hq⟩ := hy
    have hY : x 1 = x 2 - 2 * q := by linarith only [hq]
    refine ⟨![x 0, 2 * x 2 - q, q], ?_⟩
    rw [evalQ_sevenAdicTernaryForm]
    simp
    rw [← hx, hY]
    ring
  · obtain ⟨q, hq⟩ := hxz
    have hX : x 0 = x 2 - 2 * q := by linarith only [hq]
    refine ⟨![x 1, 2 * x 2 - q, q], ?_⟩
    rw [evalQ_sevenAdicTernaryForm]
    simp
    rw [← hx, hX]
    ring

end Submission.Escalator
