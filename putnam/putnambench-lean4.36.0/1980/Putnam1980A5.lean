import Mathlib

open Polynomial
open MeasureTheory
open scoped Interval

noncomputable section

private def putnam_1980_a5_oscOp (n : ℕ) :
    Polynomial.degreeLT ℝ n →ₗ[ℝ] Polynomial.degreeLT ℝ n where
  toFun Q :=
    ⟨Q.1.derivative.derivative + Q.1, by
      have hQdeg : Q.1.degree < n := Polynomial.mem_degreeLT.mp Q.2
      have hddmem : Q.1.derivative.derivative ∈ Polynomial.degreeLT ℝ n := by
        rw [Polynomial.mem_degreeLT]
        exact lt_of_le_of_lt
          (le_trans (Polynomial.degree_derivative_le (p := Q.1.derivative))
            (Polynomial.degree_derivative_le (p := Q.1))) hQdeg
      exact Submodule.add_mem _ hddmem Q.2⟩
  map_add' Q R := by
    ext
    simp [add_assoc, add_left_comm, add_comm]
  map_smul' a Q := by
    ext
    simp

private lemma putnam_1980_a5_second_add_self_eq_zero {Q : ℝ[X]}
    (hQ : Q.derivative.derivative + Q = 0) : Q = 0 := by
  by_contra hne
  have hlt : Q.derivative.derivative.degree < Q.degree :=
    lt_of_le_of_lt (Polynomial.degree_derivative_le (p := Q.derivative))
      (Polynomial.degree_derivative_lt hne)
  have hdeg := Polynomial.degree_add_eq_right_of_degree_lt hlt
  rw [hQ, Polynomial.degree_zero] at hdeg
  exact (Polynomial.degree_ne_bot.mpr hne) hdeg.symm

private lemma putnam_1980_a5_exists_osc_poly (P : ℝ[X]) :
    ∃ B : ℝ[X], B.derivative.derivative + B = -P := by
  let n := P.natDegree + 1
  have hPmem : P ∈ Polynomial.degreeLT ℝ n := by
    rw [Polynomial.mem_degreeLT]
    by_cases hP : P = 0
    · rw [hP, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hP]
      exact_mod_cast Nat.lt_succ_self P.natDegree
  have hnegPmem : -P ∈ Polynomial.degreeLT ℝ n :=
    Submodule.neg_mem _ hPmem
  have hinj : Function.Injective (putnam_1980_a5_oscOp n) := by
    intro Q R hQR
    apply Subtype.ext
    have hpoly : Q.1.derivative.derivative + Q.1 =
        R.1.derivative.derivative + R.1 :=
      congrArg Subtype.val hQR
    have hzero : (Q.1 - R.1).derivative.derivative + (Q.1 - R.1) = 0 := by
      have hpoly0 : Q.1.derivative.derivative + Q.1 -
          (R.1.derivative.derivative + R.1) = 0 := sub_eq_zero.mpr hpoly
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hpoly0
    exact sub_eq_zero.mp (putnam_1980_a5_second_add_self_eq_zero hzero)
  have hsurj : Function.Surjective (putnam_1980_a5_oscOp n) :=
    (LinearMap.injective_iff_surjective).mp hinj
  rcases hsurj ⟨-P, hnegPmem⟩ with ⟨B, hB⟩
  exact ⟨B.1, congrArg Subtype.val hB⟩

private lemma putnam_1980_a5_integral_cos
    (P A B : ℝ[X])
    (hAB : A.derivative - B = P)
    (hBA : B.derivative + A = 0)
    (x : ℝ) :
    (∫ t in (0)..x, P.eval t * Real.cos t) =
      (A.eval x * Real.cos x - B.eval x * Real.sin x) - A.eval 0 := by
  let F : ℝ → ℝ := fun t => A.eval t * Real.cos t - B.eval t * Real.sin t
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt F (P.eval t * Real.cos t) t := by
    intro t _
    have h := ((A.hasDerivAt t).fun_mul (Real.hasDerivAt_cos t)).fun_sub
      ((B.hasDerivAt t).fun_mul (Real.hasDerivAt_sin t))
    have hABt : A.derivative.eval t - B.eval t = P.eval t := by
      have := congrArg (fun Q : ℝ[X] => Q.eval t) hAB
      simpa [Polynomial.eval_sub] using this
    have hBAt : B.derivative.eval t + A.eval t = 0 := by
      have := congrArg (fun Q : ℝ[X] => Q.eval t) hBA
      simpa [Polynomial.eval_add] using this
    have hval :
        A.derivative.eval t * Real.cos t + -(A.eval t * Real.sin t) -
            (B.derivative.eval t * Real.sin t + B.eval t * Real.cos t) =
          P.eval t * Real.cos t := by
      calc
        A.derivative.eval t * Real.cos t + -(A.eval t * Real.sin t) -
            (B.derivative.eval t * Real.sin t + B.eval t * Real.cos t)
            = (A.derivative.eval t - B.eval t) * Real.cos t -
                (B.derivative.eval t + A.eval t) * Real.sin t := by ring
        _ = P.eval t * Real.cos t := by rw [hABt, hBAt]; ring
    simpa [F, hval] using h
  have hint : IntervalIntegrable (fun t => P.eval t * Real.cos t) volume (0 : ℝ) x := by
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa [F] using hFTC

private lemma putnam_1980_a5_integral_sin
    (P A B : ℝ[X])
    (hAB : A.derivative - B = P)
    (hBA : B.derivative + A = 0)
    (x : ℝ) :
    (∫ t in (0)..x, P.eval t * Real.sin t) =
      (A.eval x * Real.sin x + B.eval x * Real.cos x) - B.eval 0 := by
  let F : ℝ → ℝ := fun t => A.eval t * Real.sin t + B.eval t * Real.cos t
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt F (P.eval t * Real.sin t) t := by
    intro t _
    have h := ((A.hasDerivAt t).fun_mul (Real.hasDerivAt_sin t)).fun_add
      ((B.hasDerivAt t).fun_mul (Real.hasDerivAt_cos t))
    have hABt : A.derivative.eval t - B.eval t = P.eval t := by
      have := congrArg (fun Q : ℝ[X] => Q.eval t) hAB
      simpa [Polynomial.eval_sub] using this
    have hBAt : B.derivative.eval t + A.eval t = 0 := by
      have := congrArg (fun Q : ℝ[X] => Q.eval t) hBA
      simpa [Polynomial.eval_add] using this
    have hval :
        A.derivative.eval t * Real.sin t + A.eval t * Real.cos t +
            (B.derivative.eval t * Real.cos t + -(B.eval t * Real.sin t)) =
          P.eval t * Real.sin t := by
      calc
        A.derivative.eval t * Real.sin t + A.eval t * Real.cos t +
            (B.derivative.eval t * Real.cos t + -(B.eval t * Real.sin t))
            = (A.derivative.eval t - B.eval t) * Real.sin t +
                (B.derivative.eval t + A.eval t) * Real.cos t := by ring
        _ = P.eval t * Real.sin t := by rw [hABt, hBAt]; ring
    simpa [F, hval] using h
  have hint : IntervalIntegrable (fun t => P.eval t * Real.sin t) volume (0 : ℝ) x := by
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa [F] using hFTC

/--
Let $P(t)$ be a nonconstant polynomial with real coefficients. Prove that the system of simultaneous equations $0=\int_0^xP(t)\sin t\,dt=\int_0^xP(t)\cos t\,dt$ has only finitely many real solutions $x$.
-/
theorem putnam_1980_a5
    (P : Polynomial ℝ)
    (Pnonconst : P.degree > 0) :
    Set.Finite {x : ℝ |
      0 = (∫ t in (0)..x, P.eval t * Real.sin t) ∧
      0 = (∫ t in (0)..x, P.eval t * Real.cos t)} :=
by
  rcases putnam_1980_a5_exists_osc_poly P with ⟨B, hB⟩
  let A : ℝ[X] := -B.derivative
  have hAB : A.derivative - B = P := by
    have hneg : -(B.derivative.derivative + B) = P := by
      simpa using congrArg Neg.neg hB
    calc
      A.derivative - B = -(B.derivative.derivative + B) := by
        simp [A, sub_eq_add_neg, add_comm]
      _ = P := hneg
  have hBA : B.derivative + A = 0 := by
    simp [A]
  have hPne : P ≠ 0 := Polynomial.ne_zero_of_degree_gt Pnonconst
  have hBne : B ≠ 0 := by
    intro h0
    have hnegP : (-P : ℝ[X]) = 0 := by
      simpa [h0] using hB.symm
    exact hPne (neg_eq_zero.mp hnegP)
  have hdd_lt : B.derivative.derivative.degree < B.degree :=
    lt_of_le_of_lt (Polynomial.degree_derivative_le (p := B.derivative))
      (Polynomial.degree_derivative_lt hBne)
  have hBdeg : B.degree = P.degree := by
    have hsum := Polynomial.degree_add_eq_right_of_degree_lt hdd_lt
    calc
      B.degree = (B.derivative.derivative + B).degree := hsum.symm
      _ = (-P).degree := by rw [hB]
      _ = P.degree := by simp
  have hBpos : 0 < B.degree := by
    simpa [hBdeg] using Pnonconst
  have hA_lt_B : A.degree < B.degree := by
    calc
      A.degree = B.derivative.degree := by simp [A]
      _ < B.degree := Polynomial.degree_derivative_lt hBne
  let Rpoly : ℝ[X] := A ^ 2 + B ^ 2 - C (A.eval 0 ^ 2 + B.eval 0 ^ 2)
  have hRbase_pos : 0 < (A ^ 2 + B ^ 2 : ℝ[X]).degree := by
    have hBnat_pos : 0 < B.natDegree :=
      Polynomial.natDegree_pos_iff_degree_pos.mpr hBpos
    have hA_nat_lt_B : A.natDegree < B.natDegree := by
      by_cases hA0 : A = 0
      · simpa [hA0] using hBnat_pos
      · exact (Polynomial.natDegree_lt_natDegree_iff hA0).2 hA_lt_B
    have hsq_nat_lt : (A ^ 2 : ℝ[X]).natDegree < (B ^ 2 : ℝ[X]).natDegree := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow]
      nlinarith
    have hsum_nat : (A ^ 2 + B ^ 2 : ℝ[X]).natDegree = (B ^ 2 : ℝ[X]).natDegree :=
      Polynomial.natDegree_add_eq_right_of_natDegree_lt hsq_nat_lt
    have hsum_nat_pos : 0 < (A ^ 2 + B ^ 2 : ℝ[X]).natDegree := by
      rw [hsum_nat, Polynomial.natDegree_pow]
      nlinarith
    exact Polynomial.natDegree_pos_iff_degree_pos.mp hsum_nat_pos
  have hRne : Rpoly ≠ 0 := by
    have hdegR : Rpoly.degree = (A ^ 2 + B ^ 2 : ℝ[X]).degree := by
      change ((A ^ 2 + B ^ 2 : ℝ[X]) -
          C (A.eval 0 ^ 2 + B.eval 0 ^ 2)).degree =
        (A ^ 2 + B ^ 2 : ℝ[X]).degree
      exact Polynomial.degree_sub_C hRbase_pos
    exact Polynomial.ne_zero_of_degree_gt (by simpa [hdegR] using hRbase_pos)
  have hfinite : Set.Finite {x : ℝ | Rpoly.eval x = 0} := by
    simpa [Polynomial.IsRoot] using
      (Polynomial.finite_setOf_isRoot (p := Rpoly) hRne)
  refine hfinite.subset ?_
  intro x hx
  rcases hx with ⟨hsin0, hcos0⟩
  have hcosInt := putnam_1980_a5_integral_cos P A B hAB hBA x
  have hsinInt := putnam_1980_a5_integral_sin P A B hAB hBA x
  have hcosF : A.eval x * Real.cos x - B.eval x * Real.sin x = A.eval 0 := by
    have hzero :
        (A.eval x * Real.cos x - B.eval x * Real.sin x) - A.eval 0 = 0 := by
      rw [← hcosInt]
      exact hcos0.symm
    linarith
  have hsinF : A.eval x * Real.sin x + B.eval x * Real.cos x = B.eval 0 := by
    have hzero :
        (A.eval x * Real.sin x + B.eval x * Real.cos x) - B.eval 0 = 0 := by
      rw [← hsinInt]
      exact hsin0.symm
    linarith
  have hrot :
      (A.eval x * Real.cos x - B.eval x * Real.sin x) ^ 2 +
          (A.eval x * Real.sin x + B.eval x * Real.cos x) ^ 2 =
        A.eval x ^ 2 + B.eval x ^ 2 := by
    ring_nf
    nlinarith [Real.sin_sq_add_cos_sq x]
  have hnorm : A.eval x ^ 2 + B.eval x ^ 2 = A.eval 0 ^ 2 + B.eval 0 ^ 2 := by
    calc
      A.eval x ^ 2 + B.eval x ^ 2 =
          (A.eval x * Real.cos x - B.eval x * Real.sin x) ^ 2 +
            (A.eval x * Real.sin x + B.eval x * Real.cos x) ^ 2 := hrot.symm
      _ = A.eval 0 ^ 2 + B.eval 0 ^ 2 := by rw [hcosF, hsinF]
  simp [Rpoly, hnorm]
