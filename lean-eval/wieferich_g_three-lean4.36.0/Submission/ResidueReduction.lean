import Submission.Helpers
import Submission.ThreeSquareNat

namespace Submission.ResidueReduction

open LeanEval.NumberTheory

/-- A bounded three-cube cover of the residue classes needed by the centered
six-cube identity.  The final inequality records the sharper size estimate
available from the dyadic construction.  The shifted formulation avoids
truncated subtraction. -/
def HasBoundedCubeCover (a : ℕ) : Prop :=
  ∀ n : ℕ, ∃ x y z : ℕ,
    x < a ∧ y < a ∧ z < a ∧
      Nat.ModEq (24 * a)
        (x ^ 3 + y ^ 3 + z ^ 3 + 6 * a ^ 3 + 6 * a) n ∧
      2 * (x ^ 3 + y ^ 3 + z ^ 3) + 12 * a ≤ a ^ 3

/-- The sole arithmetic input still needed for the large-number construction:
a bounded cover modulo `24a` turns the quotient into `1 mod 4`, so Legendre's
three-square theorem supplies the three centered offsets. -/
theorem nine_cubes_of_scale_and_cover
    (n a : ℕ) (ha : 20 ≤ a)
    (hnlower : 13 * a ^ 3 ≤ 2 * n) (hnupper : n ≤ 12 * a ^ 3)
    (hcover : HasBoundedCubeCover a) :
    IsSumOfCubes 9 n := by
  obtain ⟨d, rfl⟩ :=
    Nat.exists_eq_add_of_le (show 1 ≤ a by omega)
  obtain ⟨x, y, z, hx, hy, hz, hmod, hsmall⟩ := hcover n
  let s := x ^ 3 + y ^ 3 + z ^ 3
  let base := s + 6 * (1 + d) ^ 3 + 6 * (1 + d)
  have hxd : x ≤ d := by omega
  have hyd : y ≤ d := by omega
  have hzd : z ≤ d := by omega
  have hxpow : x ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left hxd 3
  have hypow : y ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left hyd 3
  have hzpow : z ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left hzd 3
  have hbase13 : 2 * base ≤ 13 * (1 + d) ^ 3 := by
    dsimp [base, s] at hsmall ⊢
    omega
  have hbasen : base ≤ n := by omega
  have hmod' : Nat.ModEq (24 * (1 + d)) base n := by
    simpa only [base, s, add_assoc] using hmod
  have hdvd : 24 * (1 + d) ∣ n - base :=
    (Nat.modEq_iff_dvd' hbasen).mp hmod'
  obtain ⟨k, hk⟩ := hdvd
  have hnbase : n = base + 24 * (1 + d) * k := by omega
  let m := 4 * k + 1
  have hn :
      n = s + (6 * (1 + d) ^ 3 + 6 * (1 + d) * m) := by
    rw [hnbase]
    dsimp [base, m]
    ring
  have hmle : m ≤ (1 + d) ^ 2 := by
    by_contra hm
    have hm' : (1 + d) ^ 2 + 1 ≤ m := by omega
    have hmul :
        6 * (1 + d) * ((1 + d) ^ 2 + 1) ≤ 6 * (1 + d) * m :=
      Nat.mul_le_mul_left _ hm'
    rw [hn] at hnupper
    have hlarge :
        12 * (1 + d) ^ 3 + 6 * (1 + d) ≤
          6 * (1 + d) ^ 3 + 6 * (1 + d) * m := by
      calc
        12 * (1 + d) ^ 3 + 6 * (1 + d) =
            6 * (1 + d) ^ 3 +
              6 * (1 + d) * ((1 + d) ^ 2 + 1) := by ring
        _ ≤ 6 * (1 + d) ^ 3 + 6 * (1 + d) * m :=
          Nat.add_le_add_left hmul _
    have hterm :
        6 * (1 + d) ^ 3 + 6 * (1 + d) * m ≤
          s + (6 * (1 + d) ^ 3 + 6 * (1 + d) * m) := by
      omega
    have himpossible :
        12 * (1 + d) ^ 3 + 6 * (1 + d) ≤ 12 * (1 + d) ^ 3 :=
      hlarge.trans (hterm.trans hnupper)
    omega
  have hm4 : m % 4 = 1 := by
    simp [m]
  have hthree :=
    Submission.ThreeSquareNat.exists_nat_three_squares_of_mod_four_one m hm4
  have hcubes :=
    Submission.Helpers.nine_cubes_of_three_square_decomposition
      (1 + d) x y z m hmle hthree
  rw [hn]
  simpa only [s] using hcubes

end Submission.ResidueReduction
