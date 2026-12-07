import ChallengeDeps

namespace Submission.Scale

/-- Every sufficiently large natural number lies in one of the overlapping
intervals `[9 * a^3, 12 * a^3]`, with a center not divisible by three. -/
theorem exists_admissible_scale (n : ℕ) (hn : 9 * 22 ^ 3 ≤ n) :
    ∃ a : ℕ, 20 ≤ a ∧ a % 3 ≠ 0 ∧ 9 * a ^ 3 ≤ n ∧ n ≤ 12 * a ^ 3 := by
  let P : ℕ → Prop := fun c ↦ n < 9 * c ^ 3
  have hP : ∃ c : ℕ, P c := by
    refine ⟨n + 1, ?_⟩
    dsimp [P]
    have hpow : n + 1 ≤ (n + 1) ^ 3 :=
      Nat.le_self_pow (by norm_num) (n + 1)
    omega
  let c := Nat.find hP
  have hc : n < 9 * c ^ 3 := Nat.find_spec hP
  have hcpos : 0 < c := by
    by_contra h
    have : c = 0 := by omega
    simp [this] at hc
  let b := c - 1
  have hbc : b < c := by
    dsimp [b]
    omega
  have hb : 9 * b ^ 3 ≤ n := by
    have hminimal := Nat.find_min hP hbc
    dsimp [P] at hminimal
    omega
  have hc23 : 23 ≤ c := by
    by_contra h
    have hc22 : c ≤ 22 := by omega
    have hpow : c ^ 3 ≤ 22 ^ 3 := Nat.pow_le_pow_left hc22 3
    omega
  have hb22 : 22 ≤ b := by
    dsimp [b]
    omega
  let a := if b % 3 = 0 then b - 1 else b
  have hab : a ≤ b := by
    dsimp [a]
    split <;> omega
  have ha20 : 20 ≤ a := by
    dsimp [a]
    split <;> omega
  have hamod : a % 3 ≠ 0 := by
    dsimp [a]
    split <;> omega
  have hac : c ≤ a + 2 := by
    dsimp [a, b]
    split <;> omega
  have halower : 9 * a ^ 3 ≤ n := by
    have hpow : a ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hab 3
    omega
  have hinterval : 9 * (a + 2) ^ 3 ≤ 12 * a ^ 3 := by
    obtain ⟨d, ha⟩ := Nat.exists_eq_add_of_le ha20
    rw [ha]
    have hidentity :
        12 * (20 + d) ^ 3 =
          9 * (20 + d + 2) ^ 3 +
            3 * (d ^ 3 + 42 * d ^ 2 + 444 * d + 56) := by
      ring
    rw [hidentity]
    omega
  have hcupper : 9 * c ^ 3 ≤ 12 * a ^ 3 := by
    have hpow : c ^ 3 ≤ (a + 2) ^ 3 := Nat.pow_le_pow_left hac 3
    omega
  exact ⟨a, ha20, hamod, halower, by omega⟩

end Submission.Scale
