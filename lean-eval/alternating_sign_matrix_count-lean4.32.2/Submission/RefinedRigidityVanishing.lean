import Submission.RefinedRigidity

namespace Submission.Helpers

open Polynomial

lemma natDegree_legendreCycle_le
    (N : ℕ) (P : ℚ[X]) (hP : P.natDegree ≤ N) :
    (legendreCycle N P).natDegree ≤ N := by
  calc
    (legendreCycle N P).natDegree =
        ((P.reflect N).comp legendreAffine).natDegree := rfl
    _ ≤ (P.reflect N).natDegree * legendreAffine.natDegree :=
      Polynomial.natDegree_comp_le
    _ = (P.reflect N).natDegree := by simp
    _ ≤ max N P.natDegree :=
      Polynomial.natDegree_reflect_le
    _ = N := max_eq_left hP

lemma iterate_derivative_comp_legendreAffine
    (P : ℚ[X]) (n : ℕ) :
    Polynomial.derivative^[n] (P.comp legendreAffine) =
      (-1 : ℚ) ^ n •
        (Polynomial.derivative^[n] P).comp legendreAffine := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih,
        Polynomial.derivative_smul, Polynomial.derivative_comp]
      have haffine :
          Polynomial.derivative legendreAffine = -1 := by
        simp [legendreAffine]
      rw [haffine, neg_one_mul,
        Function.iterate_succ_apply', pow_succ]
      simp

lemma degree_lt_of_iterate_derivative_eq_zero
    (P : ℚ[X]) (n : ℕ)
    (hzero : Polynomial.derivative^[n] P = 0) :
    P.degree < n := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  let j := m - n
  have hj : j + n = m := Nat.sub_add_cancel hm
  have hcoeff := congrArg (fun Q : ℚ[X] => Q.coeff j) hzero
  rw [Polynomial.coeff_iterate_derivative,
    Polynomial.coeff_zero, hj] at hcoeff
  rw [nsmul_eq_mul] at hcoeff
  have hfactor :
      ((m.descFactorial n : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hm).ne'
  exact (mul_eq_zero.mp hcoeff).resolve_left hfactor

lemma X_pow_two_mul_add_one_dvd_reflect_three_mul
    (n : ℕ) (P : ℚ[X]) (hdegree : P.degree < n) :
    Polynomial.X ^ (2 * n + 1) ∣ P.reflect (3 * n) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  rw [Polynomial.coeff_reflect]
  apply (Polynomial.degree_lt_iff_coeff_zero P n).mp hdegree
  have hjN : j ≤ 3 * n := by omega
  rw [Polynomial.revAt_le hjN]
  omega

lemma legendreAffine_pow_two_mul_add_one_dvd_cycle
    (n : ℕ) (P : ℚ[X]) (hdegree : P.degree < n) :
    legendreAffine ^ (2 * n + 1) ∣ legendreCycle (3 * n) P := by
  obtain ⟨Q, hQ⟩ :=
    X_pow_two_mul_add_one_dvd_reflect_three_mul n P hdegree
  refine ⟨Q.comp legendreAffine, ?_⟩
  rw [legendreCycle, hQ, Polynomial.mul_comp,
    Polynomial.pow_comp, Polynomial.X_comp]

lemma X_pow_two_mul_add_one_dvd_cycle_sq
    (n : ℕ) (hn : 0 < n) (P : ℚ[X])
    (hdegree : P.degree < n) :
    Polynomial.X ^ (2 * n + 1) ∣
      legendreCycle (3 * n) (legendreCycle (3 * n) P) := by
  by_cases hPne : P = 0
  · subst P
    simp [legendreCycle]
  have hPnat : P.natDegree < n :=
    (Polynomial.natDegree_lt_iff_degree_lt hPne).mpr hdegree
  have hPbound : P.natDegree ≤ 3 * n := by omega
  obtain ⟨Q, hQ⟩ :=
    legendreAffine_pow_two_mul_add_one_dvd_cycle n P hdegree
  by_cases hcycle : legendreCycle (3 * n) P = 0
  · rw [hcycle]
    simp [legendreCycle]
  have haffine : legendreAffine ≠ 0 := by
    intro hzero
    have hdegreeZero := congrArg Polynomial.natDegree hzero
    simp at hdegreeZero
  have hQne : Q ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hQ
    exact hcycle hQ
  have hcycleDegree :
      (legendreCycle (3 * n) P).natDegree ≤ 3 * n :=
    natDegree_legendreCycle_le (3 * n) P hPbound
  have hQdegree : Q.natDegree ≤ n - 1 := by
    rw [hQ, Polynomial.natDegree_mul
      (pow_ne_zero _ haffine) hQne,
      Polynomial.natDegree_pow, legendreAffine_natDegree,
      Nat.mul_one] at hcycleDegree
    omega
  refine ⟨(Q.reflect (n - 1)).comp legendreAffine, ?_⟩
  rw [legendreCycle, hQ]
  have hsplit : 3 * n = (2 * n + 1) + (n - 1) := by
    omega
  rw [hsplit,
    Polynomial.reflect_mul _ _
      (by simp : (legendreAffine ^ (2 * n + 1)).natDegree ≤
        2 * n + 1)
      hQdegree,
    reflect_legendreAffine_pow,
    Polynomial.mul_comp, Polynomial.pow_comp,
    legendreAffine_comp_self]

@[simp]
lemma legendreCycle_sub (N : ℕ) (P Q : ℚ[X]) :
    legendreCycle N (P - Q) =
      legendreCycle N P - legendreCycle N Q := by
  simp [legendreCycle]

lemma legendreCycle_orbit_sum
    (N : ℕ) (H : ℚ[X]) (hH : H.natDegree ≤ N)
    (hreflect : H.reflect N = H) :
    let E := H - H.comp legendreAffine
    E + legendreCycle N E +
        legendreCycle N (legendreCycle N E) = 0 := by
  let A := legendreCycle N H
  let B := legendreCycle N A
  let E := H - H.comp legendreAffine
  have hA : A = H.comp legendreAffine := by
    simp [A, legendreCycle, hreflect]
  have hTE : legendreCycle N E = A - B := by
    simp [E, A, B, hA]
  have hTTE :
      legendreCycle N (legendreCycle N E) = B - H := by
    rw [hTE, legendreCycle_sub]
    dsimp only [A, B]
    rw [legendreCycle_cube N H hH]
  change E + legendreCycle N E +
      legendreCycle N (legendreCycle N E) = 0
  have hE : E = H - A := by
    dsimp only [E]
    rw [hA]
  rw [hTTE, hTE, hE]
  ring

lemma low_degree_legendreCycle_eq_zero
    (n : ℕ) (hn : 0 < n) (E : ℚ[X])
    (hdegree : E.degree < n)
    (horbit :
      E + legendreCycle (3 * n) E +
          legendreCycle (3 * n)
            (legendreCycle (3 * n) E) = 0) :
    E = 0 := by
  by_cases hEzero : E = 0
  · exact hEzero
  let P := legendreCycle (3 * n) E
  let Q := legendreCycle (3 * n) P
  have hEnat : E.natDegree < n :=
    (Polynomial.natDegree_lt_iff_degree_lt hEzero).mpr hdegree
  have hEbound : E.natDegree ≤ 3 * n := by omega
  have hPbound : P.natDegree ≤ 3 * n :=
    natDegree_legendreCycle_le (3 * n) E hEbound
  have hQbound : Q.natDegree ≤ 3 * n :=
    natDegree_legendreCycle_le (3 * n) P hPbound
  have hPdiv :
      legendreAffine ^ (2 * n + 1) ∣ P := by
    exact legendreAffine_pow_two_mul_add_one_dvd_cycle n E hdegree
  have hQdiv :
      Polynomial.X ^ (2 * n + 1) ∣ Q := by
    exact X_pow_two_mul_add_one_dvd_cycle_sq n hn E hdegree
  have hEderivative :
      Polynomial.derivative^[n] E = 0 :=
    Polynomial.iterate_derivative_eq_zero hEnat
  have hderivativeOrbit :=
    congrArg (Polynomial.derivative^[n]) horbit
  have hPQ :
      Polynomial.derivative^[n] P +
          Polynomial.derivative^[n] Q = 0 := by
    simpa [P, Q, hEderivative] using hderivativeOrbit
  have hPderivativeDiv :
      legendreAffine ^ (n + 1) ∣
        Polynomial.derivative^[n] P := by
    have h :=
      Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd n hPdiv
    rw [show n + 1 = 2 * n + 1 - n by omega]
    exact h
  have hQderivativeDiv :
      Polynomial.X ^ (n + 1) ∣
        Polynomial.derivative^[n] Q := by
    have h :=
      Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd n hQdiv
    rw [show n + 1 = 2 * n + 1 - n by omega]
    exact h
  have hXaffine :
      IsCoprime (Polynomial.X : ℚ[X]) legendreAffine := by
    refine ⟨-1, -1, ?_⟩
    unfold legendreAffine
    norm_num
  have hpowersCoprime :
      IsCoprime (Polynomial.X ^ (n + 1))
        (legendreAffine ^ (n + 1)) :=
    hXaffine.pow
  have hXdivPderivative :
      Polynomial.X ^ (n + 1) ∣
        Polynomial.derivative^[n] P := by
    obtain ⟨R, hR⟩ := hQderivativeDiv
    refine ⟨-R, ?_⟩
    have hneg :
        Polynomial.derivative^[n] P =
          -Polynomial.derivative^[n] Q :=
      eq_neg_of_add_eq_zero_left hPQ
    rw [hneg, hR]
    ring
  have hproductDiv :
      Polynomial.X ^ (n + 1) *
          legendreAffine ^ (n + 1) ∣
        Polynomial.derivative^[n] P :=
    hpowersCoprime.mul_dvd hXdivPderivative hPderivativeDiv
  have hPderivativeBound :
      (Polynomial.derivative^[n] P).natDegree ≤ 2 * n := by
    have h :=
      Polynomial.natDegree_iterate_derivative P n
    omega
  have hproductDegree :
      (Polynomial.X ^ (n + 1) *
          legendreAffine ^ (n + 1)).natDegree =
        2 * n + 2 := by
    rw [Polynomial.natDegree_mul
      (pow_ne_zero _ Polynomial.X_ne_zero)
      (pow_ne_zero _ (by
        intro hzero
        have h := congrArg Polynomial.natDegree hzero
        simp at h)),
      Polynomial.natDegree_pow, Polynomial.natDegree_X,
      Polynomial.natDegree_pow, legendreAffine_natDegree]
    omega
  have hPderivativeZero :
      Polynomial.derivative^[n] P = 0 := by
    by_contra hne
    have hle :=
      Polynomial.natDegree_le_of_dvd hproductDiv hne
    rw [hproductDegree] at hle
    omega
  have hQderivativeZero :
      Polynomial.derivative^[n] Q = 0 := by
    rw [hPderivativeZero, zero_add] at hPQ
    exact hPQ
  have hPdegree : P.degree < n :=
    degree_lt_of_iterate_derivative_eq_zero P n hPderivativeZero
  have hQdegree : Q.degree < n :=
    degree_lt_of_iterate_derivative_eq_zero Q n hQderivativeZero
  have hPzero : P = 0 := by
    by_contra hne
    have hPnat :
        P.natDegree < n :=
      (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hPdegree
    have hle :=
      Polynomial.natDegree_le_of_dvd hPdiv hne
    have haffine : legendreAffine ≠ 0 := by
      intro hzero
      have h := congrArg Polynomial.natDegree hzero
      simp at h
    rw [Polynomial.natDegree_pow, legendreAffine_natDegree,
      Nat.mul_one] at hle
    omega
  have hQzero : Q = 0 := by
    by_contra hne
    have hQnat :
        Q.natDegree < n :=
      (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hQdegree
    have hle :=
      Polynomial.natDegree_le_of_dvd hQdiv hne
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X,
      Nat.mul_one] at hle
    omega
  change E + P + Q = 0 at horbit
  rw [hPzero, hQzero, add_zero, add_zero] at horbit
  exact horbit

lemma polynomial_eq_comp_legendreAffine_of_rigid
    (n : ℕ) (H : ℚ[X])
    (hdegree : H.natDegree ≤ 3 * n)
    (hreflect : H.reflect (3 * n) = H)
    (hderivative :
      Polynomial.derivative^[n] H =
        (-1 : ℚ) ^ n •
          (Polynomial.derivative^[n] H).comp legendreAffine) :
    H = H.comp legendreAffine := by
  cases n with
  | zero =>
      simpa using hderivative
  | succ n =>
      let E := H - H.comp legendreAffine
      have hEderivative :
          Polynomial.derivative^[n + 1] E = 0 := by
        dsimp only [E]
        rw [Polynomial.iterate_derivative_sub,
          iterate_derivative_comp_legendreAffine]
        exact sub_eq_zero.mpr hderivative
      have hEdegree : E.degree < n + 1 :=
        degree_lt_of_iterate_derivative_eq_zero E (n + 1)
          hEderivative
      have horbit :
          E + legendreCycle (3 * (n + 1)) E +
              legendreCycle (3 * (n + 1))
                (legendreCycle (3 * (n + 1)) E) = 0 :=
        legendreCycle_orbit_sum (3 * (n + 1)) H hdegree
          hreflect
      have hEzero :=
        low_degree_legendreCycle_eq_zero (n + 1)
          (by omega) E hEdegree horbit
      exact sub_eq_zero.mp hEzero

end Submission.Helpers
