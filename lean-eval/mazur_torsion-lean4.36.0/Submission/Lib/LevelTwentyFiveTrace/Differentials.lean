import Submission.Lib.LevelTwentyFiveChart
namespace Submission.Lib.LevelTwentyFiveTrace
open Polynomial
inductive CuspFiber where
  | zero
  | infinity
  deriving DecidableEq
namespace CuspFiber
variable {R : Type*} [CommRing R]
def branchDivisor (u : R) : R :=
  11 * u ^ 8 + 56 * u ^ 7 + 132 * u ^ 6 + 178 * u ^ 5 + 155 * u ^ 4 + 92 * u ^ 3
      + 37 * u ^ 2 + 9 * u + 1
def shift (i : CuspFiber) (u : R) : R :=
  match i with
  | .zero => 4 * u ^ 5 + 15 * u ^ 4 + 30 * u ^ 3 + 30 * u ^ 2 + 15 * u + 3
  | .infinity => -2 * u ^ 5 + 5 * u ^ 4 + 10 * u ^ 3 + 10 * u ^ 2 + 5 * u + 1
def q0 (i : CuspFiber) (u : R) : R :=
  match i with
  | .zero => 89 * u ^ 17 - 694 * u ^ 16 - 13619 * u ^ 15 - 84270 * u ^ 14 - 307135 * u ^ 13
      - 770611 * u ^ 12 - 1429464 * u ^ 11 - 2040994 * u ^ 10 - 2299530 * u ^ 9 - 2075390 * u ^ 8
      - 1511512 * u ^ 7 - 888478 * u ^ 6 - 418298 * u ^ 5 - 154980 * u ^ 4 - 43740 * u ^ 3
      - 8868 * u ^ 2 - 1152 * u - 72
  | .infinity => 23 * u ^ 17 + 142 * u ^ 16 - 208 * u ^ 15 - 5890 * u ^ 14 - 28570 * u ^ 13 - 77377 * u ^ 12
      - 141123 * u ^ 11 - 190083 * u ^ 10 - 198835 * u ^ 9 - 165980 * u ^ 8 - 112034 * u ^ 7
      - 61346 * u ^ 6 - 27086 * u ^ 5 - 9485 * u ^ 4 - 2555 * u ^ 3 - 501 * u ^ 2
      - 64 * u - 4
def q1 (i : CuspFiber) (u : R) : R :=
  match i with
  | .zero => -210 * u ^ 12 - 1790 * u ^ 11 - 7540 * u ^ 10 - 20425 * u ^ 9 - 39025 * u ^ 8
      - 54640 * u ^ 7 - 56910 * u ^ 6 - 44485 * u ^ 5 - 26100 * u ^ 4 - 11300 * u ^ 3
      - 3440 * u ^ 2 - 660 * u - 60
  | .infinity => -35 * u ^ 12 + 385 * u ^ 11 + 2885 * u ^ 10 + 8950 * u ^ 9 + 16600 * u ^ 8 + 21310 * u ^ 7
      + 20040 * u ^ 6 + 14215 * u ^ 5 + 7650 * u ^ 4 + 3075 * u ^ 3 + 885 * u ^ 2
      + 165 * u + 15
def q2 (i : CuspFiber) (u : R) : R :=
  match i with
  | .zero => -5 * u ^ 7 + 30 * u ^ 6 + 155 * u ^ 5 + 300 * u ^ 4 + 275 * u ^ 3 + 165 * u ^ 2
      + 60 * u + 10
  | .infinity => -65 * u ^ 7 - 310 * u ^ 6 - 685 * u ^ 5 - 850 * u ^ 4 - 675 * u ^ 3 - 355 * u ^ 2
      - 120 * u - 20
def q3 (i : CuspFiber) (u : R) : R :=
  match i with
  | .zero => 10 * u ^ 2 + 15 * u + 15
  | .infinity => 15 * u ^ 2 + 10 * u + 10
def quotient (i : CuspFiber) (u w : R) : R :=
  q0 i u + q1 i u * w + q2 i u * w ^ 2 + q3 i u * w ^ 3
def coordinate {K : Type*} [Field K] (i : CuspFiber) (u z : K) : K :=
  5 * (match i with
    | .zero => (u + 1) ^ 6 / (u * z - (u + 1))
    | .infinity => u ^ 4 * (u + 1) / z) + shift i u
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem coordinate_equation {K : Type*} [Field K] (i : CuspFiber) {u z : K}
    (hu : u ≠ 0) (hu' : u + 1 ≠ 0) (he :
      let h := 1 + u⁻¹
      let a := z ^ 2 - (h ^ 3 + h + 1) * z + h
      let b := (h ^ 2 - h + 1) * z - h
      h ^ 3 * z * a ^ 2 + ((1 - h ^ 5) * z - h) * a * b - h * z * (z - h) * b ^ 2 = 0) :
    (coordinate i u z) ^ 5 = branchDivisor u * quotient i u (coordinate i u z) := by
  dsimp only at he
  have hden : z ≠ 0 ∧ u * z - (u + 1) ≠ 0 := by
    have hh : 1 + u⁻¹ ≠ 0 := by
      intro h
      apply hu'
      field_simp [hu] at h
      linear_combination h
    constructor
    · rintro rfl
      have h : (1 + u⁻¹) ^ 3 = 0 := by
        linear_combination he
      exact pow_ne_zero _ hh h
    · intro h
      have hz : z = 1 + u⁻¹ := by
        field_simp
        linear_combination h
      rw [hz] at he
      have h : (1 + u⁻¹) ^ 13 = 0 := by
        generalize 1 + u⁻¹ = v at he ⊢
        linear_combination he
      exact pow_ne_zero _ hh h
  obtain ⟨hz, hr⟩ := hden
  field_simp [hu] at he
  cases i <;> dsimp [coordinate, shift, quotient, branchDivisor, q0, q1, q2, q3]
  · field_simp [hr]
    linear_combination (3125 * u ^ 3 * (u + 1) ^ 17) * he
  · field_simp [hz]
    linear_combination (3125 * u ^ 13 * (u + 1) ^ 2) * he
theorem map_branchDivisor {S : Type*} [CommRing S] (f : R →+* S) (u : R) :
    f (branchDivisor u) = branchDivisor (f u) := by simp [branchDivisor, map_ofNat]
theorem map_quotient {S : Type*} [CommRing S] (f : R →+* S) (i : CuspFiber) (u w : R) :
    f (quotient i u w) = quotient i (f u) (f w) := by
  cases i <;> simp [map_ofNat, quotient, q0, q1, q2, q3, map_ofNat]
noncomputable def equation (i : CuspFiber) (u : R) : R[X] :=
  X ^ 5 - C (branchDivisor u) * quotient i (C u) X
theorem equation_monic (i : CuspFiber) (u : R) : (equation i u).Monic := by
  have h0 : q0 i (C u) = C (q0 i u) := by cases i <;> simp [map_ofNat, q0]
  have h1 : q1 i (C u) = C (q1 i u) := by cases i <;> simp [map_ofNat, q1]
  have h2 : q2 i (C u) = C (q2 i u) := by cases i <;> simp [map_ofNat, q2]
  have h3 : q3 i (C u) = C (q3 i u) := by cases i <;> simp [map_ofNat, q3]
  unfold equation quotient
  rw [h0, h1, h2, h3]
  monicity!
theorem eval₂_equation {S : Type*} [CommRing S] (f : R →+* S) (i : CuspFiber) (u : R) (w : S) :
    (equation i u).eval₂ f w = w ^ 5 - branchDivisor (f u) * quotient i (f u) w := by
  change (eval₂RingHom f w) (X ^ 5 - C (branchDivisor u) * quotient i (C u) X) = _
  rw [map_sub, map_mul, map_pow, map_quotient]
  simp only [coe_eval₂RingHom, eval₂_X, eval₂_C, map_branchDivisor]
theorem branchDivisor_degree : (branchDivisor (X : ℚ[X])).natDegree = 8 := by
  unfold branchDivisor
  compute_degree!
theorem branchDivisor_squarefree : Squarefree (branchDivisor (X : ℚ[X])) := by
  apply Polynomial.Separable.squarefree
  let a : ℚ[X] := 240064 * X ^ 6 + 1092608 * X ^ 5 + 2200000 * X ^ 4 +
    2396160 * X ^ 3 + 1529440 * X ^ 2 + 586688 * X + 116356
  let b : ℚ[X] := -30008 * X ^ 7 - 155672 * X ^ 6 - 366872 * X ^ 5 -
    485230 * X ^ 4 - 399740 * X ^ 3 - 217276 * X ^ 2 - 75814 * X - 12859
  refine ⟨C (1 / 625) * a, C (1 / 625) * b, ?_⟩
  have hd : a * branchDivisor X + b * derivative (branchDivisor X) = 625 := by
    simp only [branchDivisor, a, b, derivative_add, derivative_mul, derivative_pow, derivative_X,
      derivative_ofNat, derivative_one]
    norm_num
    simp only [C_ofNat]
    ring
  rw [mul_assoc, mul_assoc, ← mul_add, hd]
  change C (1 / 625 : ℚ) * C 625 = _
  rw [← map_mul]
  norm_num
theorem unit_constant_on_fiber (x : ZMod 3) :
    ∃ i : CuspFiber, branchDivisor x * q0 i x ≠ 0 := by
  fin_cases x
  · exact ⟨.infinity, by decide⟩
  · exact ⟨.infinity, by decide⟩
  · exact ⟨.zero, by decide⟩
end CuspFiber
end Submission.Lib.LevelTwentyFiveTrace
