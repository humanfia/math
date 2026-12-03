import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
A multiplicative family of operators polynomial in the natural-number parameter
has invertible values at positive integers. Lagrange interpolation gives a
finite linear combination of the family which is an explicit inverse.
-/

open scoped BigOperators

namespace Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso

lemma monomial_lagrange_sum {d : ℕ} (v : Fin (d + 1) → ℚ)
    (hv : Function.Injective v) (x : ℚ) (j : Fin (d + 1)) :
    x ^ (j : ℕ) = ∑ i, (Lagrange.basis Finset.univ v i).eval x * v i ^ (j : ℕ) := by
  have hdeg : (Polynomial.X ^ (j : ℕ) : Polynomial ℚ).degree <
      (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr j.isLt
  have h := congrArg (Polynomial.eval x)
    (Lagrange.eq_interpolate (Set.injOn_of_injective hv) hdeg)
  simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, mul_comm] using h

lemma module_polynomial_lagrange_sum {V : Type*} [AddCommGroup V] [Module ℚ V]
    {d : ℕ} (v : Fin (d + 1) → ℚ) (hv : Function.Injective v)
    (c : Fin (d + 1) → V) (x : ℚ) :
    (∑ j : Fin (d + 1), x ^ (j : ℕ) • c j) =
      ∑ i, (Lagrange.basis Finset.univ v i).eval x •
        (∑ j : Fin (d + 1), v i ^ (j : ℕ) • c j) := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul, ← monomial_lagrange_sum v hv x j]


lemma scalar_polynomial_lagrange_sum {d : ℕ} (v : Fin (d + 1) → ℚ)
    (hv : Function.Injective v) (p : Polynomial ℚ) (hp : p.natDegree ≤ d) (x : ℚ) :
    p.eval x = ∑ i, (Lagrange.basis Finset.univ v i).eval x * p.eval (v i) := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.degree_le_natDegree).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have h := congrArg (Polynomial.eval x)
    (Lagrange.eq_interpolate (Set.injOn_of_injective hv) hdeg)
  simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, mul_comm] using h

lemma module_polynomial_expression_lagrange_sum
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    {d : ℕ} (v : Fin (d + 1) → ℚ) (hv : Function.Injective v)
    {ι : Type*} [Fintype ι] (p : ι → Polynomial ℚ) (hp : ∀ j, (p j).natDegree ≤ d)
    (c : ι → V) (x : ℚ) :
    (∑ j, (p j).eval x • c j) =
      ∑ i, (Lagrange.basis Finset.univ v i).eval x •
        (∑ j, (p j).eval (v i) • c j) := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul, ← scalar_polynomial_lagrange_sum v hv (p j) (hp j) x]

/-- Every vector lies in the span of the orbit along positive multiples of `m`.
The degree bound and the polynomial coefficients may depend on the vector. -/
lemma reconstruct_of_polynomial_orbits
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (P : ℕ → Module.End ℚ V) (hone : P 1 = 1)
    (hpoly : ∀ x, ∃ (d : ℕ) (p : Fin (d + 1) → Polynomial ℚ)
      (c : Fin (d + 1) → V), (∀ j, (p j).natDegree ≤ d) ∧
        ∀ k, P k x = ∑ j, (p j).eval (k : ℚ) • c j)
    {m : ℕ} (hm : 0 < m) (x : V) :
    ∃ (d : ℕ) (w : Fin (d + 1) → ℚ), x = ∑ i, w i • P (m * (i : ℕ)) x := by
  classical
  obtain ⟨d, p, c, hp, hx⟩ := hpoly x
  let v : Fin (d + 1) → ℚ := fun i => (m : ℚ) * (i : ℕ)
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hv : Function.Injective v := by
    intro i j hij
    apply Fin.ext
    exact Nat.cast_injective (mul_left_cancel₀ hm0 hij)
  refine ⟨d, fun i => (Lagrange.basis Finset.univ v i).eval 1, ?_⟩
  have h := module_polynomial_expression_lagrange_sum v hv p hp c 1
  have hx1 : x = ∑ j, (p j).eval 1 • c j := by
    simpa only [Nat.cast_one, hone, Module.End.one_apply] using hx 1
  rw [← hx1] at h
  simpa [hx, v, Nat.cast_mul] using h

/-- A multiplicative family with polynomial vector orbits is bijective at every
positive integer, without a uniform degree bound or a dimension assumption. -/
theorem bijective_of_polynomial_orbits
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (P : ℕ → Module.End ℚ V) (hone : P 1 = 1)
    (hmul : ∀ a b, P (a * b) = P a * P b)
    (hpoly : ∀ x, ∃ (d : ℕ) (p : Fin (d + 1) → Polynomial ℚ)
      (c : Fin (d + 1) → V), (∀ j, (p j).natDegree ≤ d) ∧
        ∀ k, P k x = ∑ j, (p j).eval (k : ℚ) • c j)
    {m : ℕ} (hm : 0 < m) : Function.Bijective (P m) := by
  classical
  have hrec := reconstruct_of_polynomial_orbits P hone hpoly hm
  have hzero (x : V) (hx : P m x = 0) : x = 0 := by
    obtain ⟨d, w, hw⟩ := hrec x
    rw [hw]
    apply Finset.sum_eq_zero
    intro i _
    rw [Nat.mul_comm m, hmul, Module.End.mul_apply, hx, map_zero, smul_zero]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hsub : P m (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hzero (x - y) hsub)
  · intro x
    obtain ⟨d, w, hw⟩ := hrec x
    refine ⟨∑ i, w i • P (i : ℕ) x, ?_⟩
    rw [map_sum]
    simp_rw [map_smul, ← Module.End.mul_apply, ← hmul]
    exact hw.symm


/-- Newton expansions are a particular case of polynomial vector orbits. -/
theorem bijective_of_binomial_orbits_interpolation
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (P : ℕ → Module.End ℚ V) (hone : P 1 = 1)
    (hmul : ∀ a b, P (a * b) = P a * P b)
    (hpoly : ∀ x, ∃ (d : ℕ) (c : Fin (d + 1) → V),
      ∀ k, P k x = ∑ j : Fin (d + 1), (k.choose (j : ℕ) : ℚ) • c j)
    {m : ℕ} (hm : 0 < m) : Function.Bijective (P m) := by
  apply bijective_of_polynomial_orbits P hone hmul _ hm
  intro x
  obtain ⟨d, c, hx⟩ := hpoly x
  refine ⟨d, fun j => ((j : ℕ).factorial : ℚ)⁻¹ • descPochhammer ℚ (j : ℕ), c, ?_, ?_⟩
  · intro j
    exact (Polynomial.natDegree_smul_le _ _).trans
      ((descPochhammer_natDegree ℚ (j : ℕ)).le.trans (Nat.le_of_lt_succ j.isLt))
  · intro k
    rw [hx]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [Polynomial.eval_smul, smul_eq_mul, Nat.cast_choose_eq_descPochhammer_div]
    exact div_eq_inv_mul _ _

/-- Interpolation turns polynomial dependence and multiplicativity into an
inverse, without a finite-dimensionality hypothesis. -/
theorem isUnit_of_polynomial_multiplicative
    {A : Type*} [Ring A] [Algebra ℚ A]
    (P : ℕ → A) (hone : P 1 = 1)
    (hmul : ∀ a b, P (a * b) = P a * P b)
    (d : ℕ) (c : Fin (d + 1) → A)
    (hpoly : ∀ k, P k = ∑ j : Fin (d + 1), (k : ℚ) ^ (j : ℕ) • c j)
    {m : ℕ} (hm : 0 < m) : IsUnit (P m) := by
  classical
  let v : Fin (d + 1) → ℚ := fun i => (m : ℚ) * (i : ℕ)
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hv : Function.Injective v := by
    intro i j hij
    apply Fin.ext
    exact Nat.cast_injective (mul_left_cancel₀ hm0 hij)
  let w : Fin (d + 1) → ℚ := fun i => (Lagrange.basis Finset.univ v i).eval 1
  have hinterp : (1 : A) = ∑ i, w i • P (m * (i : ℕ)) := by
    rw [← hone, hpoly]
    simpa [v, w, hpoly, Nat.cast_mul] using
      (module_polynomial_lagrange_sum v hv c 1)
  let B : A := ∑ i, w i • P (i : ℕ)
  have hleft : P m * B = 1 := by
    dsimp only [B]
    rw [Finset.mul_sum]
    simp_rw [Algebra.mul_smul_comm, ← hmul]
    exact hinterp.symm
  have hright : B * P m = 1 := by
    dsimp only [B]
    rw [Finset.sum_mul]
    simp_rw [Algebra.smul_mul_assoc, ← hmul, Nat.mul_comm _ m]
    exact hinterp.symm
  exact ⟨⟨P m, B, hleft, hright⟩, rfl⟩

end Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso
