import Mathlib

set_option maxHeartbeats 800000

private theorem putnam_2018_a1_divisor_cases {X : ℕ}
    (hXmem : X ∈ Nat.divisors (2 ^ 2 * 1009 ^ 2)) (hxmod : X % 3 = 1) :
    X = 1 ∨ X = 4 ∨ X = 1009 ∨ X = 4036 ∨ X = 1018081 ∨ X = 4072324 := by
  have hp2 : Nat.Prime 2 := by norm_num
  have hp1009 : Nat.Prime 1009 := by norm_num
  have h2set :
      (Finset.map
          { toFun := fun x : ℕ => 2 ^ x
            inj' := Nat.pow_right_injective (by norm_num : 2 ≤ 2) }
          (Finset.range 3)) = ({1, 2, 4} : Finset ℕ) := by
    decide
  have h1009set :
      (Finset.map
          { toFun := fun x : ℕ => 1009 ^ x
            inj' := Nat.pow_right_injective (by norm_num : 2 ≤ 1009) }
          (Finset.range 3)) = ({1, 1009, 1018081} : Finset ℕ) := by
    decide
  rw [Nat.divisors_mul, Nat.divisors_prime_pow hp2, Nat.divisors_prime_pow hp1009] at hXmem
  rw [h2set, h1009set] at hXmem
  norm_num [Finset.mem_mul] at hXmem
  omega

-- {⟨673, 1358114⟩, ⟨674, 340033⟩, ⟨1009, 2018⟩, ⟨2018, 1009⟩, ⟨340033, 674⟩, ⟨1358114, 673⟩}
/--
Find all ordered pairs $(a,b)$ of positive integers for which $\frac{1}{a} + \frac{1}{b} = \frac{3}{2018}$.
-/
theorem putnam_2018_a1
  (a b : ℤ)
  (h : 0 < a ∧ 0 < b) :
  ((1 : ℚ) / a + (1 : ℚ) / b = (3 : ℚ) / 2018) ↔ (⟨a, b⟩ ∈ (({⟨673, 1358114⟩, ⟨674, 340033⟩, ⟨1009, 2018⟩, ⟨2018, 1009⟩, ⟨340033, 674⟩, ⟨1358114, 673⟩}) : Set (ℤ × ℤ) )) := by
  constructor
  · intro heq
    rcases h with ⟨ha, hb⟩
    have hqa : (a : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt ha)
    have hqb : (b : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hb)
    have h2018 : (2018 : ℚ) ≠ 0 := by norm_num
    field_simp [hqa, hqb, h2018] at heq
    have hz0 : (b + a) * 2018 = a * b * 3 := by exact_mod_cast heq
    have hz : 3 * a * b = 2018 * (a + b) := by nlinarith
    have hxpos : 0 < 3 * a - 2018 := by
      have hxprod : (3 * a - 2018) * b = 2018 * a := by nlinarith
      have hprodpos : 0 < (3 * a - 2018) * b := by nlinarith [hxprod, ha]
      exact pos_of_mul_pos_left hprodpos (le_of_lt hb)
    have hypos : 0 < 3 * b - 2018 := by
      have hyprod : (3 * b - 2018) * a = 2018 * b := by nlinarith
      have hprodpos : 0 < (3 * b - 2018) * a := by nlinarith [hyprod, hb]
      exact pos_of_mul_pos_left hprodpos (le_of_lt ha)
    let X : ℕ := (3 * a - 2018).toNat
    let Y : ℕ := (3 * b - 2018).toNat
    have hxcast : (X : ℤ) = 3 * a - 2018 := by
      dsimp [X]
      exact Int.toNat_of_nonneg (le_of_lt hxpos)
    have hycast : (Y : ℤ) = 3 * b - 2018 := by
      dsimp [Y]
      exact Int.toNat_of_nonneg (le_of_lt hypos)
    have hxyZ : (3 * a - 2018) * (3 * b - 2018) = (4072324 : ℤ) := by
      nlinarith
    have hXYcast : ((X * Y : ℕ) : ℤ) = (4072324 : ℤ) := by
      rw [Nat.cast_mul, hxcast, hycast, hxyZ]
    have hXY : X * Y = 4072324 := by exact_mod_cast hXYcast
    have hXmem : X ∈ Nat.divisors (2 ^ 2 * 1009 ^ 2) := by
      rw [Nat.mem_divisors]
      constructor
      · exact ⟨Y, by rw [hXY]; norm_num⟩
      · norm_num
    have hxmod : X % 3 = 1 := by omega
    have hXcases := putnam_2018_a1_divisor_cases hXmem hxmod
    rcases hXcases with hX | hX | hX | hX | hX | hX
    · have hab : a = 673 ∧ b = 1358114 := by
        rw [hX] at hXY hxcast
        norm_num at hXY hxcast
        constructor <;> omega
      rcases hab with ⟨rfl, rfl⟩
      norm_num
    · have hab : a = 674 ∧ b = 340033 := by
        rw [hX] at hXY hxcast
        norm_num at hXY hxcast
        constructor <;> omega
      rcases hab with ⟨rfl, rfl⟩
      norm_num
    · have hab : a = 1009 ∧ b = 2018 := by
        rw [hX] at hXY hxcast
        norm_num at hXY hxcast
        constructor <;> omega
      rcases hab with ⟨rfl, rfl⟩
      norm_num
    · have hab : a = 2018 ∧ b = 1009 := by
        rw [hX] at hXY hxcast
        norm_num at hXY hxcast
        constructor <;> omega
      rcases hab with ⟨rfl, rfl⟩
      norm_num
    · have hab : a = 340033 ∧ b = 674 := by
        rw [hX] at hXY hxcast
        norm_num at hXY hxcast
        constructor <;> omega
      rcases hab with ⟨rfl, rfl⟩
      norm_num
    · have hab : a = 1358114 ∧ b = 673 := by
        rw [hX] at hXY hxcast
        norm_num at hXY hxcast
        constructor <;> omega
      rcases hab with ⟨rfl, rfl⟩
      norm_num
  · intro hmem
    norm_num at hmem ⊢
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
