import Submission.Helpers
import Submission.ThreeTriangularNat

namespace Submission.OffsetReduction

open LeanEval.NumberTheory

def lowerEndpoint (a : ℕ) : ℕ :=
  3 * ((a + 1) ^ 3 + a ^ 3) + 3 * a ^ 3

def upperEndpoint (a : ℕ) : ℕ :=
  3 * ((a + 1) ^ 3 + a ^ 3) + 3 * (2 * a + 1) * a * (a + 1)

/-- The local input for the offset-pair construction.  The witnesses occupy
only the lower half of the odd modulus, which is exactly the bound needed for
the overlap of `lowerEndpoint` and `upperEndpoint`. -/
def HasHalfCubeCover (a : ℕ) : Prop :=
  ∀ n : ℕ, ∃ x y z : ℕ,
    x ≤ a ∧ y ≤ a ∧ z ≤ a ∧
      Nat.ModEq (6 * (2 * a + 1))
        (x ^ 3 + y ^ 3 + z ^ 3 +
          3 * ((a + 1) ^ 3 + a ^ 3)) n

theorem nine_cubes_of_offset_scale_and_cover
    (n a : ℕ)
    (hnlower : lowerEndpoint a ≤ n)
    (hnupper : n ≤ upperEndpoint a)
    (hcover : HasHalfCubeCover a) :
    IsSumOfCubes 9 n := by
  obtain ⟨x, y, z, hx, hy, hz, hmod⟩ := hcover n
  let s := x ^ 3 + y ^ 3 + z ^ 3
  let core := 3 * ((a + 1) ^ 3 + a ^ 3)
  let base := s + core
  have hxpow : x ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left hx 3
  have hypow : y ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left hy 3
  have hzpow : z ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left hz 3
  have hbase_lower : base ≤ lowerEndpoint a := by
    dsimp [base, s, core, lowerEndpoint]
    omega
  have hbasen : base ≤ n := hbase_lower.trans hnlower
  have hmod' : Nat.ModEq (6 * (2 * a + 1)) base n := by
    simpa only [base, s, core, Nat.add_assoc] using hmod
  have hdvd : 6 * (2 * a + 1) ∣ n - base :=
    (Nat.modEq_iff_dvd' hbasen).mp hmod'
  obtain ⟨m, hm⟩ := hdvd
  have hn :
      n = s + (core + 6 * (2 * a + 1) * m) := by
    dsimp [base] at hm
    omega
  have hmle : 2 * m ≤ a * (a + 1) := by
    by_contra h
    have hm' : a * (a + 1) + 1 ≤ 2 * m := by omega
    have hmul :
        3 * (2 * a + 1) * (a * (a + 1) + 1) ≤
          3 * (2 * a + 1) * (2 * m) :=
      Nat.mul_le_mul_left _ hm'
    rw [hn] at hnupper
    have hterm :
        core + 3 * (2 * a + 1) * (a * (a + 1) + 1) ≤
          core + 6 * (2 * a + 1) * m := by
      apply Nat.add_le_add_left
      calc
        3 * (2 * a + 1) * (a * (a + 1) + 1) ≤
            3 * (2 * a + 1) * (2 * m) := hmul
        _ = 6 * (2 * a + 1) * m := by ring
    have htoSum :
        core + 6 * (2 * a + 1) * m ≤
          s + (core + 6 * (2 * a + 1) * m) := by
      omega
    have himpossible :
        core + 3 * (2 * a + 1) * (a * (a + 1) + 1) ≤
          core + 3 * (2 * a + 1) * a * (a + 1) := by
      exact hterm.trans (htoSum.trans (by
        simpa only [upperEndpoint] using hnupper))
    have hexpand :
        3 * (2 * a + 1) * (a * (a + 1) + 1) =
          3 * (2 * a + 1) * a * (a + 1) + 3 * (2 * a + 1) := by
      ring
    rw [hexpand] at himpossible
    omega
  have hm8 : 8 * m + 3 ≤ (2 * a + 1) ^ 2 + 2 := by
    have hmul4 := Nat.mul_le_mul_left 4 hmle
    calc
      8 * m + 3 = 4 * (2 * m) + 3 := by ring
      _ ≤ 4 * (a * (a + 1)) + 3 := Nat.add_le_add_right hmul4 3
      _ = (2 * a + 1) ^ 2 + 2 := by ring
  obtain ⟨p, q, r, hodd⟩ :=
    Submission.ThreeTriangularNat.exists_three_odd_squares m
  have hp2 : (2 * p + 1) ^ 2 ≤ 8 * m + 3 := by omega
  have hq2 : (2 * q + 1) ^ 2 ≤ 8 * m + 3 := by omega
  have hr2 : (2 * r + 1) ^ 2 ≤ 8 * m + 3 := by omega
  have hoffset_le (v : ℕ)
      (hv2 : (2 * v + 1) ^ 2 ≤ 8 * m + 3) :
      v ≤ a := by
    by_contra hv
    have hav : a + 1 ≤ v := by omega
    have hpow :
        (2 * (a + 1) + 1) ^ 2 ≤ (2 * v + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have himpossible := hpow.trans (hv2.trans hm8)
    ring_nf at himpossible
    omega
  have hp : p ≤ a := hoffset_le p hp2
  have hq : q ≤ a := hoffset_le q hq2
  have hr : r ≤ a := hoffset_le r hr2
  have hcubes :=
    Submission.Helpers.nine_cubes_from_three_odd_squares
      a x y z p q r m hp hq hr hodd
  rw [hn]
  simpa only [s, core] using hcubes

end Submission.OffsetReduction
