import ChallengeDeps

namespace Submission.ThreeSquares

def IsThreeSquareException (n : Nat) : Prop :=
  ∃ a b : Nat, n = 4 ^ a * (8 * b + 7)

def ThreeSquareSufficiency : Prop :=
  ∀ n : Nat, ¬IsThreeSquareException n →
    ∃ x y z : Int, x ^ 2 + y ^ 2 + z ^ 2 = (n : Int)

theorem not_exception_of_mod_four_mod_eight {n : Nat}
    (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
    ¬IsThreeSquareException n := by
  rintro ⟨a, b, rfl⟩
  cases a with
  | zero => norm_num at h8
  | succ a =>
      apply h4
      simp [pow_succ, Nat.mul_mod]

theorem two_pow_sq (a : Nat) : ((2 : Int) ^ a) ^ 2 = (4 : Int) ^ a := by
  simp [pow_two, ← mul_pow]

theorem exists_weighted_two (hthree : ThreeSquareSufficiency) (m : Nat) :
    ∃ x y z t : Int, x ^ 2 + y ^ 2 + z ^ 2 + 2 * t ^ 2 = (m : Int) := by
  by_cases hm : IsThreeSquareException m
  · obtain ⟨a, b, rfl⟩ := hm
    have hbase : ¬IsThreeSquareException (8 * b + 5) :=
      not_exception_of_mod_four_mod_eight (by omega) (by omega)
    obtain ⟨x, y, z, hxyz⟩ := hthree (8 * b + 5) hbase
    let s : Int := (2 : Int) ^ a
    refine ⟨s * x, s * y, s * z, s, ?_⟩
    rw [show (↑(4 ^ a * (8 * b + 7)) : Int) =
        s ^ 2 * (8 * (b : Int) + 7) by
      push_cast
      simp [s, pow_two, ← mul_pow]]
    calc
      (s * x) ^ 2 + (s * y) ^ 2 + (s * z) ^ 2 + 2 * s ^ 2 =
          s ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 + 2) := by ring
      _ = s ^ 2 * (↑(8 * b + 5) + 2) := by rw [hxyz]
      _ = s ^ 2 * (8 * (b : Int) + 7) := by push_cast; ring
  · obtain ⟨x, y, z, hxyz⟩ := hthree m hm
    exact ⟨x, y, z, 0, by norm_num [hxyz]⟩

theorem exists_weighted_three (hthree : ThreeSquareSufficiency) (m : Nat) :
    ∃ x y z t : Int, x ^ 2 + y ^ 2 + z ^ 2 + 3 * t ^ 2 = (m : Int) := by
  by_cases hm : IsThreeSquareException m
  · obtain ⟨a, b, rfl⟩ := hm
    by_cases hb : b % 4 = 3
    · have hb3 : 3 ≤ b := by omega
      have hbase : ¬IsThreeSquareException (8 * (b - 1) + 3) :=
        not_exception_of_mod_four_mod_eight (by omega) (by omega)
      obtain ⟨x, y, z, hxyz⟩ := hthree (8 * (b - 1) + 3) hbase
      let s : Int := (2 : Int) ^ a
      refine ⟨s * x, s * y, s * z, 2 * s, ?_⟩
      rw [show (↑(4 ^ a * (8 * b + 7)) : Int) =
          s ^ 2 * (8 * (b : Int) + 7) by
        push_cast
        simp [s, pow_two, ← mul_pow]]
      calc
        (s * x) ^ 2 + (s * y) ^ 2 + (s * z) ^ 2 + 3 * (2 * s) ^ 2 =
            s ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 + 12) := by ring
        _ = s ^ 2 * (↑(8 * (b - 1) + 3) + 12) := by rw [hxyz]
        _ = s ^ 2 * ((8 * (b : Int) - 5) + 12) := by
          rw [show (↑(8 * (b - 1) + 3) : Int) =
            8 * (b : Int) - 5 by omega]
        _ = s ^ 2 * (8 * (b : Int) + 7) := by ring
    · have hbase : ¬IsThreeSquareException (2 * b + 1) :=
        not_exception_of_mod_four_mod_eight (by omega) (by omega)
      obtain ⟨x, y, z, hxyz⟩ := hthree (2 * b + 1) hbase
      let s : Int := (2 : Int) ^ a
      refine ⟨2 * s * x, 2 * s * y, 2 * s * z, s, ?_⟩
      rw [show (↑(4 ^ a * (8 * b + 7)) : Int) =
          s ^ 2 * (8 * (b : Int) + 7) by
        push_cast
        simp [s, pow_two, ← mul_pow]]
      calc
        (2 * s * x) ^ 2 + (2 * s * y) ^ 2 + (2 * s * z) ^ 2 + 3 * s ^ 2 =
            s ^ 2 * (4 * (x ^ 2 + y ^ 2 + z ^ 2) + 3) := by ring
        _ = s ^ 2 * (4 * ↑(2 * b + 1) + 3) := by rw [hxyz]
        _ = s ^ 2 * (8 * (b : Int) + 7) := by push_cast; ring
  · obtain ⟨x, y, z, hxyz⟩ := hthree m hm
    exact ⟨x, y, z, 0, by norm_num [hxyz]⟩

theorem exists_weighted_five (hthree : ThreeSquareSufficiency) (m : Nat) :
    ∃ x y z t : Int, x ^ 2 + y ^ 2 + z ^ 2 + 5 * t ^ 2 = (m : Int) := by
  by_cases hm : IsThreeSquareException m
  · obtain ⟨a, b, rfl⟩ := hm
    have hbase : ¬IsThreeSquareException (8 * b + 2) :=
      not_exception_of_mod_four_mod_eight (by omega) (by omega)
    obtain ⟨x, y, z, hxyz⟩ := hthree (8 * b + 2) hbase
    let s : Int := (2 : Int) ^ a
    refine ⟨s * x, s * y, s * z, s, ?_⟩
    rw [show (↑(4 ^ a * (8 * b + 7)) : Int) =
        s ^ 2 * (8 * (b : Int) + 7) by
      push_cast
      simp [s, pow_two, ← mul_pow]]
    calc
      (s * x) ^ 2 + (s * y) ^ 2 + (s * z) ^ 2 + 5 * s ^ 2 =
          s ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 + 5) := by ring
      _ = s ^ 2 * (↑(8 * b + 2) + 5) := by rw [hxyz]
      _ = s ^ 2 * (8 * (b : Int) + 7) := by push_cast; ring
  · obtain ⟨x, y, z, hxyz⟩ := hthree m hm
    exact ⟨x, y, z, 0, by norm_num [hxyz]⟩

theorem exists_weighted_six (hthree : ThreeSquareSufficiency) (m : Nat) :
    ∃ x y z t : Int, x ^ 2 + y ^ 2 + z ^ 2 + 6 * t ^ 2 = (m : Int) := by
  by_cases hm : IsThreeSquareException m
  · obtain ⟨a, b, rfl⟩ := hm
    have hbase : ¬IsThreeSquareException (8 * b + 1) :=
      not_exception_of_mod_four_mod_eight (by omega) (by omega)
    obtain ⟨x, y, z, hxyz⟩ := hthree (8 * b + 1) hbase
    let s : Int := (2 : Int) ^ a
    refine ⟨s * x, s * y, s * z, s, ?_⟩
    rw [show (↑(4 ^ a * (8 * b + 7)) : Int) =
        s ^ 2 * (8 * (b : Int) + 7) by
      push_cast
      simp [s, pow_two, ← mul_pow]]
    calc
      (s * x) ^ 2 + (s * y) ^ 2 + (s * z) ^ 2 + 6 * s ^ 2 =
          s ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 + 6) := by ring
      _ = s ^ 2 * (↑(8 * b + 1) + 6) := by rw [hxyz]
      _ = s ^ 2 * (8 * (b : Int) + 7) := by push_cast; ring
  · obtain ⟨x, y, z, hxyz⟩ := hthree m hm
    exact ⟨x, y, z, 0, by norm_num [hxyz]⟩

theorem exists_weighted_seven (hthree : ThreeSquareSufficiency) (m : Nat) :
    ∃ x y z t : Int, x ^ 2 + y ^ 2 + z ^ 2 + 7 * t ^ 2 = (m : Int) := by
  by_cases hm : IsThreeSquareException m
  · obtain ⟨a, b, rfl⟩ := hm
    by_cases hb : b ≤ 2
    · have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      let s : Int := (2 : Int) ^ a
      rcases hb_cases with rfl | rfl | rfl
      · exact ⟨0, 0, 0, s, by
          push_cast
          simp only [show s ^ 2 = (4 : Int) ^ a by exact two_pow_sq a]
          ring⟩
      · exact ⟨2 * s, 2 * s, 0, s, by
          calc
            (2 * s) ^ 2 + (2 * s) ^ 2 + 0 ^ 2 + 7 * s ^ 2 =
                15 * s ^ 2 := by ring
            _ = 15 * (4 : Int) ^ a := by rw [two_pow_sq]
            _ = (↑(4 ^ a * (8 * 1 + 7)) : Int) := by push_cast; ring⟩
      · exact ⟨4 * s, 0, 0, s, by
          calc
            (4 * s) ^ 2 + 0 ^ 2 + 0 ^ 2 + 7 * s ^ 2 =
                23 * s ^ 2 := by ring
            _ = 23 * (4 : Int) ^ a := by rw [two_pow_sq]
            _ = (↑(4 ^ a * (8 * 2 + 7)) : Int) := by push_cast; ring⟩
    · have hb3 : 3 ≤ b := by omega
      have hbase : ¬IsThreeSquareException (8 * (b - 3) + 3) :=
        not_exception_of_mod_four_mod_eight (by omega) (by omega)
      obtain ⟨x, y, z, hxyz⟩ := hthree (8 * (b - 3) + 3) hbase
      let s : Int := (2 : Int) ^ a
      refine ⟨s * x, s * y, s * z, 2 * s, ?_⟩
      rw [show (↑(4 ^ a * (8 * b + 7)) : Int) =
          s ^ 2 * (8 * (b : Int) + 7) by
        push_cast
        simp [s, pow_two, ← mul_pow]]
      calc
        (s * x) ^ 2 + (s * y) ^ 2 + (s * z) ^ 2 + 7 * (2 * s) ^ 2 =
            s ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 + 28) := by ring
        _ = s ^ 2 * (↑(8 * (b - 3) + 3) + 28) := by rw [hxyz]
        _ = s ^ 2 * ((8 * (b : Int) - 21) + 28) := by
          rw [show (↑(8 * (b - 3) + 3) : Int) =
            8 * (b : Int) - 21 by omega]
        _ = s ^ 2 * (8 * (b : Int) + 7) := by ring
  · obtain ⟨x, y, z, hxyz⟩ := hthree m hm
    exact ⟨x, y, z, 0, by norm_num [hxyz]⟩

end Submission.ThreeSquares
