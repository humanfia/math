import Submission.Minkowski
import Mathlib.Analysis.Real.Pi.Bounds

open scoped Matrix

namespace Submission.ThreeSquareTheorem

noncomputable section

def basicMatrix (m q : Nat) (b : Int) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(q : ℝ), (b : ℝ), (m : ℝ);
    Real.sqrt q, (b : ℝ) / Real.sqrt q, 0;
    0, Real.sqrt m / Real.sqrt q, 0]

theorem basicMatrix_det {m q : Nat} {b : Int}
    (hm : 0 < m) (hq : 0 < q) :
    (basicMatrix m q b).det = (m : ℝ) * Real.sqrt m := by
  rw [Matrix.det_fin_three]
  simp [basicMatrix]
  have hsq : Real.sqrt (q : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp

theorem basicMatrix_det_ne_zero {m q : Nat} {b : Int}
    (hm : 0 < m) (hq : 0 < q) :
    (basicMatrix m q b).det ≠ 0 := by
  rw [basicMatrix_det hm hq]
  positivity

theorem basic_volume_bound {m q : Nat} {b : Int}
    (hm : 0 < m) (hq : 0 < q) :
    |(basicMatrix m q b).det| * 8 <
      (Real.sqrt (2 * (m : ℝ))) ^ 3 * (Real.pi * 4 / 3) := by
  rw [basicMatrix_det hm hq, abs_of_pos (by positivity)]
  have hpi := Real.pi_gt_three
  have hmreal : (0 : ℝ) < m := by positivity
  have hsqrtm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hmreal
  have hsqrt2m : Real.sqrt (m : ℝ) < Real.sqrt (2 * m : ℝ) := by
    exact Real.sqrt_lt_sqrt (le_of_lt hmreal) (by linarith)
  have hsqrt2mpos : 0 < Real.sqrt (2 * m : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hsqrt_sq : (Real.sqrt (2 * m : ℝ)) ^ 2 = 2 * m := by
    rw [Real.sq_sqrt]
    positivity
  have hfirst :
      (m : ℝ) * Real.sqrt m * 8 <
        (m : ℝ) * Real.sqrt (2 * m : ℝ) * 8 := by
    nlinarith
  have hmiddle :
      (m : ℝ) * Real.sqrt (2 * m : ℝ) * 8 =
        4 * (Real.sqrt (2 * m : ℝ)) ^ 3 := by
    rw [pow_succ, hsqrt_sq]
    ring
  have hs3pos : 0 < (Real.sqrt (2 * m : ℝ)) ^ 3 := pow_pos hsqrt2mpos _
  have hlast :
      4 * (Real.sqrt (2 * m : ℝ)) ^ 3 <
        (Real.sqrt (2 * m : ℝ)) ^ 3 * (Real.pi * 4 / 3) := by
    rw [mul_comm 4]
    apply mul_lt_mul_of_pos_left _ hs3pos
    nlinarith
  calc
    (m : ℝ) * Real.sqrt m * 8 <
        (m : ℝ) * Real.sqrt (2 * m : ℝ) * 8 := hfirst
    _ = 4 * (Real.sqrt (2 * m : ℝ)) ^ 3 := hmiddle
    _ < (Real.sqrt (2 * m : ℝ)) ^ 3 * (Real.pi * 4 / 3) := hlast

theorem exists_basic_lattice_point {m q : Nat} {b : Int}
    (hm : 0 < m) (hq : 0 < q) :
    ∃ c : Fin 3 → ℤ, c ≠ 0 ∧
      ‖WithLp.toLp 2 ((basicMatrix m q b).mulVec fun i => (c i : ℝ))‖ <
        Real.sqrt (2 * (m : ℝ)) := by
  exact Submission.Minkowski.exists_int_vector_norm_lt_of_real_volume
    (basicMatrix m q b) (basicMatrix_det_ne_zero hm hq)
    (Real.sqrt (2 * (m : ℝ))) (Real.sqrt_nonneg _)
    (basic_volume_bound hm hq)

theorem basicMatrix_norm_sq {m q : Nat} {b h x y z : Int}
    (hq : 0 < q) (hrel : b ^ 2 + m = q * h) :
    ‖WithLp.toLp 2 ((basicMatrix m q b).mulVec
        ![(x : ℝ), (y : ℝ), (z : ℝ)])‖ ^ 2 =
      ((q : Int) * x + b * y + m * z : Int) ^ 2 +
        ((q : Int) * x ^ 2 + 2 * b * x * y + h * y ^ 2 : Int) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [basicMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Real.norm_eq_abs, sq_abs]
  have hsqrtq : Real.sqrt (q : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hsq : (Real.sqrt (q : ℝ)) ^ 2 = q := Real.sq_sqrt (by positivity)
  have hrelR : (b : ℝ) ^ 2 + (m : ℝ) = (q : ℝ) * (h : ℝ) := by
    exact_mod_cast hrel
  have habsy : |(y : ℝ)| ^ 2 = (y : ℝ) ^ 2 := sq_abs _
  rw [abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  field_simp [hsqrtq]
  ring_nf at ⊢
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ q),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m)] at ⊢
  have hpow4 : (Real.sqrt (q : ℝ)) ^ 4 = (q : ℝ) ^ 2 := by
    calc
      (Real.sqrt (q : ℝ)) ^ 4 = ((Real.sqrt (q : ℝ)) ^ 2) ^ 2 := by ring
      _ = (q : ℝ) ^ 2 := by rw [hsq]
  rw [hpow4, habsy]
  linear_combination (y : ℝ) ^ 2 * hrelR

theorem exists_basic_total_eq_m {m q : Nat} {b h : Int}
    (hm : 0 < m) (hqprime : q.Prime) (hmq : m < q)
    (hqmod : q % m = m - 1) (hrel : b ^ 2 + m = q * h) :
    ∃ x y z : Int,
      let U := (q : Int) * x + b * y
      let R := U + (m : Int) * z
      let N := (q : Int) * x ^ 2 + 2 * b * x * y + h * y ^ 2
      R ^ 2 + N = m ∧ (q : Int) * N = U ^ 2 + m * y ^ 2 := by
  have hq : 0 < q := hqprime.pos
  obtain ⟨c, hc0, hcnorm⟩ := exists_basic_lattice_point (b := b) hm hq
  let x : Int := c 0
  let y : Int := c 1
  let z : Int := c 2
  let U : Int := (q : Int) * x + b * y
  let R : Int := U + (m : Int) * z
  let N : Int := (q : Int) * x ^ 2 + 2 * b * x * y + h * y ^ 2
  have hnormSq := basicMatrix_norm_sq (b := b) (h := h)
    (x := x) (y := y) (z := z) hq hrel
  have hsqrtSq : (Real.sqrt (2 * (m : ℝ))) ^ 2 = 2 * (m : ℝ) := by
    rw [Real.sq_sqrt]
    positivity
  have hnormNonneg :
      0 ≤ ‖WithLp.toLp 2 ((basicMatrix m q b).mulVec
        fun i => (c i : ℝ))‖ := norm_nonneg _
  have hnormSqLt :
      ‖WithLp.toLp 2 ((basicMatrix m q b).mulVec
        fun i => (c i : ℝ))‖ ^ 2 < 2 * (m : ℝ) := by
    nlinarith
  have hvecCast : (fun i => (c i : ℝ)) ≠ 0 := by
    intro hzero
    apply hc0
    funext i
    have hi := congr_fun hzero i
    simpa using hi
  have hmatrixInj : Function.Injective (basicMatrix m q b).mulVec := by
    apply Matrix.mulVec_injective_iff_isUnit.2
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.2 (basicMatrix_det_ne_zero hm hq)
  have hvec :
      (basicMatrix m q b).mulVec (fun i => (c i : ℝ)) ≠ 0 :=
    by simpa using hmatrixInj.ne hvecCast
  have hnormPos :
      0 < ‖WithLp.toLp 2 ((basicMatrix m q b).mulVec
        fun i => (c i : ℝ))‖ := by
    rw [norm_pos_iff]
    simpa using hvec
  have hnormSqPos :
      0 < ‖WithLp.toLp 2 ((basicMatrix m q b).mulVec
        fun i => (c i : ℝ))‖ ^ 2 := sq_pos_of_pos hnormPos
  have hcoords :
      (fun i => (c i : ℝ)) = ![(x : ℝ), (y : ℝ), (z : ℝ)] := by
    funext i
    fin_cases i <;> rfl
  rw [hcoords] at hnormSqLt hnormSqPos
  have htotalLtR : ((R ^ 2 + N : Int) : ℝ) < 2 * (m : ℝ) := by
    rw [hnormSq] at hnormSqLt
    simpa [R, U, N, x, y, z] using hnormSqLt
  have htotalPosR : 0 < ((R ^ 2 + N : Int) : ℝ) := by
    rw [hnormSq] at hnormSqPos
    simpa [R, U, N, x, y, z] using hnormSqPos
  have htotalLt : R ^ 2 + N < 2 * (m : Int) := by exact_mod_cast htotalLtR
  have htotalPos : 0 < R ^ 2 + N := by exact_mod_cast htotalPosR
  have hUN : (q : Int) * N = U ^ 2 + (m : Int) * y ^ 2 := by
    dsimp [N, U]
    nlinarith [hrel]
  have hqplusNat : m ∣ q + 1 := by
    have hdecomp := Nat.mod_add_div q m
    have heq : q + 1 = m * (q / m + 1) := by
      rw [mul_add, mul_one]
      omega
    exact ⟨q / m + 1, heq⟩
  have hqplus : (m : Int) ∣ (q : Int) + 1 := by exact_mod_cast hqplusNat
  have hidentity :
      (q : Int) * (R ^ 2 + N) =
        ((q : Int) + 1) * U ^ 2 +
          (m : Int) * ((q : Int) * (2 * U * z + (m : Int) * z ^ 2) + y ^ 2) := by
    dsimp [R]
    rw [mul_add, hUN]
    ring
  have hdivMul : (m : Int) ∣ (q : Int) * (R ^ 2 + N) := by
    rw [hidentity]
    exact dvd_add (dvd_mul_of_dvd_left hqplus _) (dvd_mul_right _ _)
  have hqNotDvd : ¬q ∣ m := by
    intro hdiv
    have hle : q ≤ m := Nat.le_of_dvd hm hdiv
    omega
  have hcopNat : m.Coprime q :=
    (hqprime.coprime_iff_not_dvd.2 hqNotDvd).symm
  have hcopInt : IsCoprime (m : Int) (q : Int) := hcopNat.isCoprime
  have hdiv : (m : Int) ∣ R ^ 2 + N :=
    hcopInt.dvd_of_dvd_mul_left hdivMul
  obtain ⟨k, hk⟩ := hdiv
  have htotal : R ^ 2 + N = (m : Int) := by
    have hmInt : (0 : Int) < m := by exact_mod_cast hm
    rw [hk] at htotalPos htotalLt
    have hkPos : 0 < k := by
      rcases (mul_pos_iff.mp htotalPos) with h | h
      · exact h.2
      · omega
    have hkLt : k < 2 := by
      exact (Int.mul_lt_mul_left hmInt).mp (by
        simpa [mul_comm] using htotalLt)
    have hkOne : k = 1 := by omega
    simpa [hkOne] using hk
  exact ⟨x, y, z, by simpa [U, R, N] using And.intro htotal hUN⟩

end

end Submission.ThreeSquareTheorem
