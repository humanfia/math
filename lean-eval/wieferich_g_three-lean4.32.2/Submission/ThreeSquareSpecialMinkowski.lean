import Submission.Minkowski
import Mathlib.Analysis.Real.Pi.Bounds

namespace Submission.ThreeSquareTheorem.Special

noncomputable section

def specialMatrix (m q : Nat) (b c : Int) : Matrix (Fin 3) (Fin 3) Real :=
  !![(q : Real), (b : Real), (c : Real);
    Real.sqrt (2 * q), (2 * b : Real) / Real.sqrt (2 * q),
      (q + b : Int) / Real.sqrt (2 * q);
    0, 2 * Real.sqrt m / Real.sqrt (2 * q),
      Real.sqrt m / Real.sqrt (2 * q)]

theorem specialMatrix_det {m q : Nat} {b c : Int}
    (hm : 0 < m) (hq : 0 < q)
    (hc : 2 * c = (q : Int) + b + m) :
    (specialMatrix m q b c).det = (m : Real) * Real.sqrt m := by
  rw [Matrix.det_fin_three]
  simp [specialMatrix]
  have hs : Real.sqrt (2 * (q : Real)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have htwo : (Real.sqrt (2 : Real)) ^ 2 = 2 := by
    rw [Real.sq_sqrt]
    positivity
  have hqsq : (Real.sqrt (q : Real)) ^ 2 = q := by
    rw [Real.sq_sqrt]
    positivity
  have hcR : 2 * (c : Real) = (q : Real) + b + m := by
    exact_mod_cast hc
  field_simp [hs]
  rw [htwo, hqsq]
  nlinarith

theorem specialMatrix_det_ne_zero {m q : Nat} {b c : Int}
    (hm : 0 < m) (hq : 0 < q)
    (hc : 2 * c = (q : Int) + b + m) :
    (specialMatrix m q b c).det ≠ 0 := by
  rw [specialMatrix_det hm hq hc]
  positivity

theorem special_volume_bound {m q : Nat} {b c : Int}
    (hm : 0 < m) (hq : 0 < q)
    (hc : 2 * c = (q : Int) + b + m) :
    |(specialMatrix m q b c).det| * 8 <
      (Real.sqrt (2 * (m : Real))) ^ 3 * (Real.pi * 4 / 3) := by
  rw [specialMatrix_det hm hq hc, abs_of_pos (by positivity)]
  have hpi := Real.pi_gt_three
  have hmreal : (0 : Real) < m := by positivity
  have hsqrtm : 0 < Real.sqrt (m : Real) := Real.sqrt_pos.2 hmreal
  have hsqrt2m : Real.sqrt (m : Real) < Real.sqrt (2 * m : Real) := by
    exact Real.sqrt_lt_sqrt (le_of_lt hmreal) (by linarith)
  have hsqrt2mpos : 0 < Real.sqrt (2 * m : Real) :=
    Real.sqrt_pos.2 (by positivity)
  have hsqrtSq : (Real.sqrt (2 * m : Real)) ^ 2 = 2 * m := by
    rw [Real.sq_sqrt]
    positivity
  have hfirst :
      (m : Real) * Real.sqrt m * 8 <
        (m : Real) * Real.sqrt (2 * m : Real) * 8 := by
    nlinarith
  have hmiddle :
      (m : Real) * Real.sqrt (2 * m : Real) * 8 =
        4 * (Real.sqrt (2 * m : Real)) ^ 3 := by
    rw [pow_succ, hsqrtSq]
    ring
  have hs3pos : 0 < (Real.sqrt (2 * m : Real)) ^ 3 :=
    pow_pos hsqrt2mpos _
  have hlast :
      4 * (Real.sqrt (2 * m : Real)) ^ 3 <
        (Real.sqrt (2 * m : Real)) ^ 3 * (Real.pi * 4 / 3) := by
    rw [mul_comm 4]
    apply mul_lt_mul_of_pos_left _ hs3pos
    nlinarith
  calc
    (m : Real) * Real.sqrt m * 8 <
        (m : Real) * Real.sqrt (2 * m : Real) * 8 := hfirst
    _ = 4 * (Real.sqrt (2 * m : Real)) ^ 3 := hmiddle
    _ < (Real.sqrt (2 * m : Real)) ^ 3 * (Real.pi * 4 / 3) := hlast

theorem exists_special_lattice_point {m q : Nat} {b c : Int}
    (hm : 0 < m) (hq : 0 < q)
    (hc : 2 * c = (q : Int) + b + m) :
    ∃ v : Fin 3 -> Int, v ≠ 0 ∧
      norm (WithLp.toLp 2 ((specialMatrix m q b c).mulVec
        fun i => (v i : Real))) < Real.sqrt (2 * (m : Real)) := by
  exact Submission.Minkowski.exists_int_vector_norm_lt_of_real_volume
    (specialMatrix m q b c) (specialMatrix_det_ne_zero hm hq hc)
    (Real.sqrt (2 * (m : Real))) (Real.sqrt_nonneg _)
    (special_volume_bound hm hq hc)

theorem specialMatrix_norm_sq {m q : Nat} {b c h k x y z : Int}
    (hq : 0 < q)
    (hc : 2 * c = (q : Int) + b + m)
    (hk : 4 * k = (q : Int) + 2 * b + h)
    (hrel : b ^ 2 + m = q * h) :
    norm (WithLp.toLp 2 ((specialMatrix m q b c).mulVec
        ![(x : Real), (y : Real), (z : Real)])) ^ 2 =
      ((q : Int) * x + b * y + c * z : Int) ^ 2 +
        2 * ((q : Int) * x ^ 2 + 2 * b * x * y + h * y ^ 2 +
          ((q : Int) + b) * x * z + (b + h) * y * z + k * z ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [specialMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Real.norm_eq_abs, sq_abs]
  have hs : Real.sqrt (2 * (q : Real)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have htwo : (Real.sqrt (2 : Real)) ^ 2 = 2 := by
    rw [Real.sq_sqrt]
    positivity
  have hqsq : (Real.sqrt (q : Real)) ^ 2 = q := by
    rw [Real.sq_sqrt]
    positivity
  have hm0 : (0 : Real) <= m := by positivity
  have hmSq : (Real.sqrt (m : Real)) ^ 2 = m := Real.sq_sqrt hm0
  have hcR : 2 * (c : Real) = (q : Real) + b + m := by
    exact_mod_cast hc
  have hkR : 4 * (k : Real) = (q : Real) + 2 * b + h := by
    exact_mod_cast hk
  have hrelR : (b : Real) ^ 2 + (m : Real) = (q : Real) * h := by
    exact_mod_cast hrel
  field_simp [hs]
  rw [htwo, hqsq, hmSq]
  linear_combination
    (2 * (y : Real) + z) ^ 2 * hrelR +
      (-1 : Real) * (q : Real) * (z : Real) ^ 2 * hkR

theorem exists_special_total_eq_m {m q : Nat} {b c h k : Int}
    (hm : 0 < m) (hmTwo : 2 ≤ m) (hmOdd : Odd m)
    (hqprime : q.Prime) (hmq : m < q)
    (hqmod : q % m = m - 2)
    (hc : 2 * c = (q : Int) + b + m)
    (hk : 4 * k = (q : Int) + 2 * b + h)
    (hrel : b ^ 2 + m = q * h) :
    ∃ R N U Y : Int,
      R ^ 2 + 2 * N = (m : Int) ∧
        4 * (q : Int) * N = U ^ 2 + (m : Int) * Y ^ 2 := by
  have hq : 0 < q := hqprime.pos
  obtain ⟨v, hv0, hvnorm⟩ := exists_special_lattice_point hm hq hc
  let x : Int := v 0
  let y : Int := v 1
  let z : Int := v 2
  let R : Int := (q : Int) * x + b * y + c * z
  let N : Int := (q : Int) * x ^ 2 + 2 * b * x * y + h * y ^ 2 +
    ((q : Int) + b) * x * z + (b + h) * y * z + k * z ^ 2
  let U : Int := 2 * (q : Int) * x + 2 * b * y + ((q : Int) + b) * z
  let Y : Int := 2 * y + z
  have hnormSq := specialMatrix_norm_sq (b := b) (c := c) (h := h)
    (k := k) (x := x) (y := y) (z := z) hq hc hk hrel
  have hsqrtSq : (Real.sqrt (2 * (m : Real))) ^ 2 = 2 * (m : Real) := by
    rw [Real.sq_sqrt]
    positivity
  have hnormNonneg :
      0 <= norm (WithLp.toLp 2 ((specialMatrix m q b c).mulVec
        fun i => (v i : Real))) := norm_nonneg _
  have hnormSqLt :
      norm (WithLp.toLp 2 ((specialMatrix m q b c).mulVec
        fun i => (v i : Real))) ^ 2 < 2 * (m : Real) := by
    nlinarith
  have hvCast : (fun i => (v i : Real)) ≠ 0 := by
    intro hzero
    apply hv0
    funext i
    have hi := congr_fun hzero i
    simpa using hi
  have hmatrixInj : Function.Injective (specialMatrix m q b c).mulVec := by
    apply Matrix.mulVec_injective_iff_isUnit.2
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.2 (specialMatrix_det_ne_zero hm hq hc)
  have hvec :
      (specialMatrix m q b c).mulVec (fun i => (v i : Real)) ≠ 0 :=
    by simpa using hmatrixInj.ne hvCast
  have hnormPos :
      0 < norm (WithLp.toLp 2 ((specialMatrix m q b c).mulVec
        fun i => (v i : Real))) := by
    rw [norm_pos_iff]
    simpa using hvec
  have hnormSqPos :
      0 < norm (WithLp.toLp 2 ((specialMatrix m q b c).mulVec
        fun i => (v i : Real))) ^ 2 := sq_pos_of_pos hnormPos
  have hcoords :
      (fun i => (v i : Real)) = ![(x : Real), (y : Real), (z : Real)] := by
    funext i
    fin_cases i <;> rfl
  rw [hcoords] at hnormSqLt hnormSqPos
  have htotalLtR : ((R ^ 2 + 2 * N : Int) : Real) < 2 * (m : Real) := by
    rw [hnormSq] at hnormSqLt
    simpa [R, N, x, y, z] using hnormSqLt
  have htotalPosR : 0 < ((R ^ 2 + 2 * N : Int) : Real) := by
    rw [hnormSq] at hnormSqPos
    simpa [R, N, x, y, z] using hnormSqPos
  have htotalLt : R ^ 2 + 2 * N < 2 * (m : Int) := by
    exact_mod_cast htotalLtR
  have htotalPos : 0 < R ^ 2 + 2 * N := by
    exact_mod_cast htotalPosR
  have hnormRel : 4 * (q : Int) * N = U ^ 2 + (m : Int) * Y ^ 2 := by
    dsimp [N, U, Y]
    linear_combination
      (-1 : Int) * (2 * y + z) ^ 2 * hrel +
        (q : Int) * z ^ 2 * hk
  have hdoubleR : 2 * R = U + (m : Int) * z := by
    dsimp [R, U]
    linear_combination z * hc
  have hqplusNat : m ∣ q + 2 := by
    have hdecomp := Nat.mod_add_div q m
    have heq : q + 2 = m * (q / m + 1) := by
      rw [hqmod] at hdecomp
      rw [mul_add, mul_one]
      omega
    exact ⟨q / m + 1, heq⟩
  have hqplus : (m : Int) ∣ (q : Int) + 2 := by
    exact_mod_cast hqplusNat
  have hidentity :
      4 * (q : Int) * (R ^ 2 + 2 * N) =
        ((q : Int) + 2) * U ^ 2 +
          (m : Int) * (2 * (q : Int) * U * z +
            (q : Int) * (m : Int) * z ^ 2 + 2 * Y ^ 2) := by
    calc
      4 * (q : Int) * (R ^ 2 + 2 * N) =
          (q : Int) * (2 * R) ^ 2 + 2 * (4 * (q : Int) * N) := by
        ring
      _ = (q : Int) * (U + (m : Int) * z) ^ 2 +
          2 * (U ^ 2 + (m : Int) * Y ^ 2) := by
        rw [hdoubleR, hnormRel]
      _ = ((q : Int) + 2) * U ^ 2 +
          (m : Int) * (2 * (q : Int) * U * z +
            (q : Int) * (m : Int) * z ^ 2 + 2 * Y ^ 2) := by
        ring
  have hdivMul : (m : Int) ∣ 4 * (q : Int) * (R ^ 2 + 2 * N) := by
    rw [hidentity]
    exact dvd_add (dvd_mul_of_dvd_left hqplus _) (dvd_mul_right _ _)
  have hqNotDvd : ¬q ∣ m := by
    intro hdiv
    have hle : q ≤ m := Nat.le_of_dvd hm hdiv
    omega
  have hmqCop : m.Coprime q :=
    (hqprime.coprime_iff_not_dvd.2 hqNotDvd).symm
  have hmFour : m.Coprime 4 := by
    simpa [pow_two] using (Nat.coprime_two_right.mpr hmOdd).pow_right 2
  have hcopNat : m.Coprime (4 * q) := hmFour.mul_right hmqCop
  have hcopInt : IsCoprime (m : Int) (4 * (q : Int)) := by
    exact_mod_cast hcopNat
  have hdiv : (m : Int) ∣ R ^ 2 + 2 * N := by
    apply hcopInt.dvd_of_dvd_mul_left
    simpa [mul_assoc] using hdivMul
  obtain ⟨j, hj⟩ := hdiv
  have htotal : R ^ 2 + 2 * N = (m : Int) := by
    have hmInt : (0 : Int) < m := by exact_mod_cast hm
    rw [hj] at htotalPos htotalLt
    have hjPos : 0 < j := by
      rcases (mul_pos_iff.mp htotalPos) with h | h
      · exact h.2
      · omega
    have hjLt : j < 2 := by
      exact (Int.mul_lt_mul_left hmInt).mp (by
        simpa [mul_comm] using htotalLt)
    have hjOne : j = 1 := by omega
    simpa [hjOne] using hj
  exact ⟨R, N, U, Y, htotal, hnormRel⟩

end

end Submission.ThreeSquareTheorem.Special
