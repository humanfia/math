import Mathlib

open scoped BigOperators

namespace Putnam2005B5

noncomputable def fischerWeight {n : ℕ} (d : Fin n →₀ ℕ) : ℝ :=
  ∏ i : Fin n, (Nat.factorial (d i) : ℝ)

noncomputable def fischer {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) : ℝ :=
  p.coeff.sum fun d a => a * q.coeff d * fischerWeight d

lemma fischerWeight_pos {n : ℕ} (d : Fin n →₀ ℕ) : 0 < fischerWeight d := by
  classical
  unfold fischerWeight
  exact Finset.prod_pos (fun i _ => by exact_mod_cast Nat.factorial_pos (d i))

lemma nat_mul_factorial_pred_cast (k : ℕ) (hk : k ≠ 0) :
    (k : ℝ) * (Nat.factorial (k - 1) : ℝ) = (Nat.factorial k : ℝ) := by
  exact_mod_cast Nat.mul_factorial_pred hk

lemma nat_mul_fischerWeight_sub_single {n : ℕ} (d : Fin n →₀ ℕ) (i : Fin n)
    (hi : d i ≠ 0) :
    (d i : ℝ) * fischerWeight (d - Finsupp.single i 1) = fischerWeight d := by
  classical
  unfold fischerWeight
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i]
  rw [← mul_assoc]
  congr 1
  · simp [nat_mul_factorial_pred_cast (d i) hi]
  · apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := by simpa using hj
    simp [Finsupp.single_eq_of_ne hji]

lemma fischer_add_left {n : ℕ} (p q r : MvPolynomial (Fin n) ℝ) :
    fischer (p + q) r = fischer p r + fischer q r := by
  classical
  unfold fischer
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index (by intro a ha; simp) (by intro a ha b c; ring)

lemma fischer_add_right {n : ℕ} (p q r : MvPolynomial (Fin n) ℝ) :
    fischer p (q + r) = fischer p q + fischer p r := by
  classical
  unfold fischer
  simp_rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  trans p.coeff.sum fun d a => a * q.coeff d * fischerWeight d + a * r.coeff d * fischerWeight d
  · apply Finsupp.sum_congr
    intro d _
    ring
  · exact Finsupp.sum_add

lemma fischer_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) (q : MvPolynomial (Fin n) ℝ) :
    fischer (∑ i ∈ s, f i) q = ∑ i ∈ s, fischer (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer]
  | insert a s has ih =>
      simp [has, fischer_add_left, ih]

lemma fischer_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (p : MvPolynomial (Fin n) ℝ) (f : ι → MvPolynomial (Fin n) ℝ) :
    fischer p (∑ i ∈ s, f i) = ∑ i ∈ s, fischer p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer]
  | insert a s has ih =>
      simp [has, fischer_add_right, ih]

lemma fischer_monomial {n : ℕ} (d : Fin n →₀ ℕ) (a : ℝ) (q : MvPolynomial (Fin n) ℝ) :
    fischer (MvPolynomial.monomial d a) q = a * q.coeff d * fischerWeight d := by
  unfold fischer
  rw [← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  simp

lemma fischer_pderiv_monomial {n : ℕ} (i : Fin n) (d : Fin n →₀ ℕ) (a : ℝ)
    (q : MvPolynomial (Fin n) ℝ) :
    fischer (MvPolynomial.pderiv i (MvPolynomial.monomial d a)) q =
      fischer (MvPolynomial.monomial d a) (MvPolynomial.X i * q) := by
  classical
  by_cases hi : d i = 0
  · have hcoeff : (MvPolynomial.X i * q).coeff d = 0 := by
      rw [MvPolynomial.coeff_X_mul']
      simp [hi]
    rw [MvPolynomial.pderiv_monomial, fischer_monomial, fischer_monomial]
    simp [hi, hcoeff]
  · have hcoeff : (MvPolynomial.X i * q).coeff d =
        q.coeff (d - Finsupp.single i 1) := by
      rw [MvPolynomial.coeff_X_mul']
      simp [hi]
    rw [MvPolynomial.pderiv_monomial, fischer_monomial, fischer_monomial, hcoeff]
    rw [← nat_mul_fischerWeight_sub_single d i hi]
    ring

lemma fischer_pderiv {n : ℕ} (i : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    fischer (MvPolynomial.pderiv i p) q = fischer p (MvPolynomial.X i * q) := by
  classical
  induction p using MvPolynomial.induction_on'
  case monomial d a =>
    exact fischer_pderiv_monomial i d a q
  case add p r hp hr =>
    rw [map_add, fischer_add_left, hp, hr, fischer_add_left]

lemma fischer_pderiv_two {n : ℕ} (i : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    fischer ((MvPolynomial.pderiv i)^[2] p) q =
      fischer p ((MvPolynomial.X i) ^ 2 * q) := by
  change fischer (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) q =
    fischer p ((MvPolynomial.X i) ^ 2 * q)
  rw [fischer_pderiv, fischer_pderiv]
  ring_nf

lemma fischer_laplacian {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    fischer (∑ i : Fin n, (MvPolynomial.pderiv i)^[2] p) q =
      fischer p ((∑ i : Fin n, (MvPolynomial.X i) ^ 2) * q) := by
  classical
  calc
    fischer (∑ i : Fin n, (MvPolynomial.pderiv i)^[2] p) q
        = ∑ i : Fin n, fischer ((MvPolynomial.pderiv i)^[2] p) q := by
            simpa using fischer_sum_left (Finset.univ : Finset (Fin n))
              (fun i => (MvPolynomial.pderiv i)^[2] p) q
    _ = ∑ i : Fin n, fischer p ((MvPolynomial.X i) ^ 2 * q) := by
            exact Finset.sum_congr rfl (fun i _ => fischer_pderiv_two i p q)
    _ = fischer p (∑ i : Fin n, (MvPolynomial.X i) ^ 2 * q) := by
            simpa using (fischer_sum_right (Finset.univ : Finset (Fin n)) p
              (fun i => (MvPolynomial.X i) ^ 2 * q)).symm
    _ = fischer p ((∑ i : Fin n, (MvPolynomial.X i) ^ 2) * q) := by
            rw [Finset.sum_mul]

lemma eq_zero_of_fischer_self_eq_zero {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (h : fischer p p = 0) : p = 0 := by
  classical
  apply MvPolynomial.ext
  intro d
  by_cases hd : d ∈ p.support
  · have hsum : (∑ x ∈ p.support,
        p.coeff x * p.coeff x * fischerWeight x) = 0 := by
      rw [fischer, MvPolynomial.sum_def] at h
      exact h
    have hnonneg : ∀ x ∈ p.support,
        0 ≤ p.coeff x * p.coeff x * fischerWeight x := by
      intro x _
      exact mul_nonneg (mul_self_nonneg (p.coeff x)) (le_of_lt (fischerWeight_pos x))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum d hd
    have hsquare : p.coeff d * p.coeff d = 0 := by
      exact (mul_eq_zero.mp hterm).resolve_right (ne_of_gt (fischerWeight_pos d))
    have hcoeff : p.coeff d = 0 := by
      nlinarith [mul_self_nonneg (p.coeff d)]
    simpa using hcoeff
  · exact MvPolynomial.notMem_support_iff.mp hd

end Putnam2005B5

/--
Let $P(x_1,\dots,x_n)$ denote a polynomial with real coefficients in the variables $x_1, \dots, x_n$, and suppose that
\[
\left( \frac{\partial^2}{\partial x_1^2} + \cdots + \frac{\partial^2}{\partial x_n^2}\right) P(x_1, \dots,x_n) = 0 \quad \mbox{(identically)}
\]
and that
\[
x_1^2 + \cdots + x_n^2 \mbox{ divides } P(x_1, \dots, x_n).
\]
Show that $P=0$ identically.
-/
theorem putnam_2005_b5
(n : ℕ)
(npos : n > 0)
(P : MvPolynomial (Fin n) ℝ)
(hderiv : ∑ i : Fin n, (MvPolynomial.pderiv i)^[2] P = 0)
(hsumsq : ∑ i : Fin n, (MvPolynomial.X i) ^ 2 ∣ P)
: (P = 0) :=
by
  classical
  have _npos : n > 0 := npos
  let R : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, (MvPolynomial.X i) ^ 2
  rcases hsumsq with ⟨Q, hQ⟩
  have hfish : Putnam2005B5.fischer (R * Q) (R * Q) = 0 := by
    calc
      Putnam2005B5.fischer (R * Q) (R * Q) =
          Putnam2005B5.fischer P (R * Q) := by rw [← hQ]
      _ = Putnam2005B5.fischer (∑ i : Fin n, (MvPolynomial.pderiv i)^[2] P) Q := by
            rw [Putnam2005B5.fischer_laplacian]
      _ = 0 := by
            rw [hderiv]
            simp [Putnam2005B5.fischer]
  have hRQ : R * Q = 0 := Putnam2005B5.eq_zero_of_fischer_self_eq_zero hfish
  rw [hQ, hRQ]
