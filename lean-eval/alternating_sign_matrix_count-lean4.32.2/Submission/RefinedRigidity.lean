import Submission.RefinedClosure

open scoped BigOperators

namespace Submission.Helpers

open Polynomial

noncomputable def legendreAffine : ℚ[X] :=
  -Polynomial.X - Polynomial.C 1

noncomputable def legendreCycle (N : ℕ) (P : ℚ[X]) : ℚ[X] :=
  (P.reflect N).comp legendreAffine

@[simp]
lemma legendreAffine_natDegree :
    legendreAffine.natDegree = 1 := by
  rw [show legendreAffine =
      -(Polynomial.X + Polynomial.C 1) by
    unfold legendreAffine
    ring]
  rw [Polynomial.natDegree_neg,
    Polynomial.natDegree_X_add_C]

@[simp]
lemma legendreAffine_comp_self :
    legendreAffine.comp legendreAffine = Polynomial.X := by
  simp [legendreAffine]

lemma reflect_legendreAffine :
    legendreAffine.reflect 1 = legendreAffine := by
  ext k
  rcases k with _ | _ | k
  · simp [legendreAffine]
  · simp [legendreAffine]
    ring
  · have hk : 1 < k + 2 := by omega
    rw [Polynomial.coeff_reflect]
    rw [Polynomial.revAt_eq_self_of_lt hk]

lemma reflect_legendreAffine_pow (m : ℕ) :
    (legendreAffine ^ m).reflect m = legendreAffine ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, show m + 1 = m + 1 by rfl,
        Polynomial.reflect_mul _ _
          (by simp : (legendreAffine ^ m).natDegree ≤ m)
          (by simp : legendreAffine.natDegree ≤ 1),
        ih, reflect_legendreAffine]

lemma reflect_pad_right
    (P : ℚ[X]) (m k : ℕ) (hP : P.natDegree ≤ m) :
    P.reflect (m + k) = P.reflect m * Polynomial.X ^ k := by
  have h := Polynomial.reflect_mul P (1 : ℚ[X]) hP
    (by simp : (1 : ℚ[X]).natDegree ≤ k)
  simpa using h

lemma reflect_C_mul_legendreAffine_pow (a : ℚ) (m : ℕ) :
    (Polynomial.C a * legendreAffine ^ m).reflect m =
      Polynomial.C a * legendreAffine ^ m := by
  have h := Polynomial.reflect_mul (Polynomial.C a)
    (legendreAffine ^ m)
    (by simp : (Polynomial.C a).natDegree ≤ 0)
    (by simp : (legendreAffine ^ m).natDegree ≤ m)
  have h' :
      (Polynomial.C a * legendreAffine ^ m).reflect m =
        (Polynomial.C a).reflect 0 *
          (legendreAffine ^ m).reflect m := by
    simpa only [zero_add] using h
  rw [h', reflect_legendreAffine_pow]
  simp

lemma reflect_C_mul_X_pow_mul_legendreAffine_pow
    (a : ℚ) (m k : ℕ) :
    (Polynomial.C a * Polynomial.X ^ m * legendreAffine ^ k).reflect
        (m + k) =
      Polynomial.C a * legendreAffine ^ k := by
  have h₂ := Polynomial.reflect_mul
    (Polynomial.C a * Polynomial.X ^ m)
    (legendreAffine ^ k)
    (by
      calc
        (Polynomial.C a * Polynomial.X ^ m).natDegree ≤
            (Polynomial.C a).natDegree +
              (Polynomial.X ^ m : ℚ[X]).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ m := by simp)
    (by simp : (legendreAffine ^ k).natDegree ≤ k)
  have h₁' :
      (Polynomial.C a * Polynomial.X ^ m).reflect m =
        Polynomial.C a := by
    rw [Polynomial.reflect_C_mul_X_pow,
      Polynomial.revAt_le le_rfl, Nat.sub_self, pow_zero, mul_one]
  rw [h₂, h₁', reflect_legendreAffine_pow]

@[simp]
lemma legendreCycle_add (N : ℕ) (P Q : ℚ[X]) :
    legendreCycle N (P + Q) =
      legendreCycle N P + legendreCycle N Q := by
  simp [legendreCycle]

lemma legendreCycle_finset_sum
    {ι : Type*} [DecidableEq ι]
    (N : ℕ) (s : Finset ι) (P : ι → ℚ[X]) :
    legendreCycle N (∑ i ∈ s, P i) =
      ∑ i ∈ s, legendreCycle N (P i) := by
  induction s using Finset.induction_on with
  | empty => simp [legendreCycle]
  | insert a s ha ih =>
      simp [ha, ih, legendreCycle_add]

lemma legendreCycle_C_mul_X_pow
    (N k : ℕ) (hk : k ≤ N) (a : ℚ) :
    legendreCycle N (Polynomial.C a * Polynomial.X ^ k) =
      Polynomial.C a * legendreAffine ^ (N - k) := by
  simp [legendreCycle, Polynomial.revAt_le hk]

lemma legendreCycle_sq_C_mul_X_pow
    (N k : ℕ) (hk : k ≤ N) (a : ℚ) :
    legendreCycle N
        (legendreCycle N
          (Polynomial.C a * Polynomial.X ^ k)) =
      Polynomial.C a * Polynomial.X ^ (N - k) *
        legendreAffine ^ k := by
  rw [legendreCycle_C_mul_X_pow N k hk]
  rw [legendreCycle]
  have hreflect :
      (Polynomial.C a * legendreAffine ^ (N - k)).reflect N =
        Polynomial.C a * legendreAffine ^ (N - k) *
          Polynomial.X ^ k := by
    have hpad := reflect_pad_right
      (Polynomial.C a * legendreAffine ^ (N - k))
      (N - k) k
      (by
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          (by simp))
    rw [show (N - k) + k = N by omega] at hpad
    rw [hpad, reflect_C_mul_legendreAffine_pow]
  rw [hreflect]
  simp only [Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp]
  rw [legendreAffine_comp_self]

lemma legendreCycle_cube_C_mul_X_pow
    (N k : ℕ) (hk : k ≤ N) (a : ℚ) :
    legendreCycle N
        (legendreCycle N
          (legendreCycle N
            (Polynomial.C a * Polynomial.X ^ k))) =
      Polynomial.C a * Polynomial.X ^ k := by
  rw [legendreCycle_sq_C_mul_X_pow N k hk]
  rw [legendreCycle]
  have hsum : (N - k) + k = N := by omega
  have hreflect :=
    reflect_C_mul_X_pow_mul_legendreAffine_pow a (N - k) k
  rw [hsum] at hreflect
  rw [hreflect]
  simp only [Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp]
  rw [legendreAffine_comp_self]

lemma legendreCycle_cube
    (N : ℕ) (P : ℚ[X]) (hP : P.natDegree ≤ N) :
    legendreCycle N
        (legendreCycle N (legendreCycle N P)) = P := by
  have hsum := P.as_sum_range_C_mul_X_pow'
    (n := N + 1) (by omega)
  rw [hsum]
  rw [legendreCycle_finset_sum, legendreCycle_finset_sum,
    legendreCycle_finset_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [legendreCycle_cube_C_mul_X_pow N k (by simpa using hk)]

end Submission.Helpers
