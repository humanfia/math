import Submission.OffsetReduction

namespace Submission.OffsetScale

open Submission.OffsetReduction

private theorem lowerEndpoint_mono {a b : ℕ} (hab : a ≤ b) :
    lowerEndpoint a ≤ lowerEndpoint b := by
  have hab' : a + 1 ≤ b + 1 := by omega
  have hpow : a ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hab 3
  have hpow' : (a + 1) ^ 3 ≤ (b + 1) ^ 3 :=
    Nat.pow_le_pow_left hab' 3
  dsimp [lowerEndpoint]
  omega

private theorem endpoints_overlap (a : ℕ) (ha : 18 ≤ a) :
    lowerEndpoint (a + 2) ≤ upperEndpoint a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  have hidentity :
      upperEndpoint (18 + d) =
        lowerEndpoint (18 + d + 2) +
          3 * (d ^ 3 + 39 * d ^ 2 + 385 * d + 84) := by
    simp only [lowerEndpoint, upperEndpoint]
    ring
  rw [hidentity]
  omega

/-- The offset construction has the same asymptotic `4/3` interval overlap as
the symmetric construction.  Skipping one index ensures that its odd center
is not divisible by three. -/
theorem exists_admissible_offset_scale
    (n : ℕ) (hn : lowerEndpoint 20 ≤ n) :
    ∃ a : ℕ,
      19 ≤ a ∧ (2 * a + 1) % 3 ≠ 0 ∧
        lowerEndpoint a ≤ n ∧ n ≤ upperEndpoint a := by
  let P : ℕ → Prop := fun c ↦ n < lowerEndpoint c
  have hP : ∃ c : ℕ, P c := by
    refine ⟨n + 1, ?_⟩
    dsimp [P, lowerEndpoint]
    have hpow : n + 1 ≤ (n + 1) ^ 3 :=
      Nat.le_self_pow (by norm_num) (n + 1)
    omega
  let c := Nat.find hP
  have hc : n < lowerEndpoint c := Nat.find_spec hP
  have hcpos : 0 < c := by
    by_contra h
    have : c = 0 := by omega
    simp [this, lowerEndpoint] at hc
    norm_num [lowerEndpoint] at hn
    omega
  let b := c - 1
  have hbc : b < c := by
    dsimp [b]
    omega
  have hb : lowerEndpoint b ≤ n := by
    have hminimal := Nat.find_min hP hbc
    dsimp [P] at hminimal
    omega
  have hc21 : 21 ≤ c := by
    by_contra h
    have hc20 : c ≤ 20 := by omega
    have hmono : lowerEndpoint c ≤ lowerEndpoint 20 :=
      lowerEndpoint_mono hc20
    omega
  have hb20 : 20 ≤ b := by
    dsimp [b]
    omega
  let a := if (2 * b + 1) % 3 = 0 then b - 1 else b
  have hab : a ≤ b := by
    dsimp [a]
    split <;> omega
  have ha19 : 19 ≤ a := by
    dsimp [a]
    split <;> omega
  have hamod : (2 * a + 1) % 3 ≠ 0 := by
    dsimp [a]
    split <;> omega
  have hac : c ≤ a + 2 := by
    dsimp [a, b]
    split <;> omega
  have halower : lowerEndpoint a ≤ n :=
    (lowerEndpoint_mono hab).trans hb
  have hcupper : lowerEndpoint c ≤ upperEndpoint a := by
    have hmono : lowerEndpoint c ≤ lowerEndpoint (a + 2) :=
      lowerEndpoint_mono hac
    exact hmono.trans (endpoints_overlap a (by omega))
  exact ⟨a, ha19, hamod, halower, by omega⟩

end Submission.OffsetScale
