import Mathlib

open Filter Topology Set

open Polynomial Finset Matrix

noncomputable section

private def putnam_2010_b6_rec (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    LinearRecurrence ℝ where
  order := n + 1
  coeffs := fun i => -((Polynomial.X * A.charpoly).coeff (i : ℕ))

private lemma putnam_2010_b6_rec_charPoly
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (putnam_2010_b6_rec n A).charPoly = Polynomial.X * A.charpoly := by
  classical
  let p : ℝ[X] := Polynomial.X * A.charpoly
  have hmonic : p.Monic := by
    dsimp [p]
    exact Polynomial.monic_X.mul (Matrix.charpoly_monic A)
  have hdeg : p.natDegree = n + 1 := by
    dsimp [p]
    rw [Polynomial.natDegree_X_mul]
    simp
    exact (Matrix.charpoly_monic A).ne_zero
  have hfirst : (putnam_2010_b6_rec n A).charPoly =
      Polynomial.X ^ (n + 1) +
        ∑ i ∈ Finset.range (n + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    rw [putnam_2010_b6_rec, LinearRecurrence.charPoly]
    rw [Finset.sum_fin_eq_sum_range]
    simp only [p, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.monomial_one_right_eq_X_pow,
      sub_eq_add_neg]
    have hsum : (∑ x ∈ Finset.range (n + 1),
            if h : x < n + 1 then Polynomial.monomial x (-((Polynomial.X * A.charpoly).coeff x)) else 0)
            = -∑ x ∈ Finset.range (n + 1),
                Polynomial.monomial x ((Polynomial.X * A.charpoly).coeff x) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      have hxlt : x < n + 1 := Finset.mem_range.mp hx
      simp [hxlt]
    rw [hsum, neg_neg]
  calc
    (putnam_2010_b6_rec n A).charPoly
        = Polynomial.X ^ (n + 1) +
            ∑ i ∈ Finset.range (n + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := hfirst
    _ = p := by
          simpa [hdeg] using hmonic.as_sum.symm

private lemma putnam_2010_b6_matrix_recurrence
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ m, A ^ (m + (n + 1) + 1) =
      -(∑ r : Fin (n + 1),
        ((Polynomial.X * A.charpoly).coeff (r : ℕ)) • A ^ (m + (r : ℕ) + 1)) := by
  classical
  intro m
  let E := putnam_2010_b6_rec n A
  have hzero : aeval A (Polynomial.X ^ (m + 1) * E.charPoly) = 0 := by
    rw [show E.charPoly = Polynomial.X * A.charpoly by
      simpa [E] using putnam_2010_b6_rec_charPoly n A]
    simp [map_mul, Matrix.aeval_self_charpoly]
  rw [LinearRecurrence.charPoly] at hzero
  simp [E, putnam_2010_b6_rec, pow_add, sub_eq_add_neg] at hzero
  have hlead : A ^ m * A * (A ^ n * A) = A ^ (m + (n + 1) + 1) := by
    rw [← mul_assoc]
    rw [← pow_succ A m]
    rw [← pow_add]
    rw [← pow_succ]
    congr 1
    omega
  have hterm (r : Fin (n + 1)) :
      A ^ m * A *
          ((algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ))
              ((Polynomial.X * A.charpoly).coeff (r : ℕ)) * A ^ (r : ℕ)) =
        ((Polynomial.X * A.charpoly).coeff (r : ℕ)) • A ^ (m + (r : ℕ) + 1) := by
    let c : ℝ := (Polynomial.X * A.charpoly).coeff (r : ℕ)
    change A ^ m * A * ((algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ)) c * A ^ (r : ℕ)) =
      c • A ^ (m + (r : ℕ) + 1)
    rw [← Algebra.smul_def c (A ^ (r : ℕ))]
    rw [mul_smul_comm]
    congr 1
    rw [← pow_succ A m]
    rw [← pow_add]
    congr 1
    omega
  have hsumterm :
      (∑ r : Fin (n + 1),
        A ^ m * A *
          ((algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ))
              ((Polynomial.X * A.charpoly).coeff (r : ℕ)) * A ^ (r : ℕ))) =
      ∑ r : Fin (n + 1),
        ((Polynomial.X * A.charpoly).coeff (r : ℕ)) • A ^ (m + (r : ℕ) + 1) := by
    apply Finset.sum_congr rfl
    intro r _
    exact hterm r
  rw [mul_add, Finset.mul_sum] at hzero
  rw [hlead] at hzero
  erw [hsumterm] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

private lemma putnam_2010_b6_matrix_solution
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (putnam_2010_b6_rec n A).IsSolution (fun m => (A ^ (m + 1)) i j) := by
  classical
  intro m
  have hmat := putnam_2010_b6_matrix_recurrence n A m
  have hentry : (A ^ (m + (n + 1) + 1)) i j =
      -(∑ r : Fin (n + 1),
          ((Polynomial.X * A.charpoly).coeff (r : ℕ)) * (A ^ (m + (r : ℕ) + 1)) i j) := by
    have h := congr_fun (congr_fun hmat i) j
    rw [Matrix.neg_apply] at h
    rw [Matrix.sum_apply] at h
    simpa [Matrix.smul_apply] using h
  dsimp [putnam_2010_b6_rec, LinearRecurrence.IsSolution]
  have hsumneg :
      -(∑ r : Fin (n + 1),
          ((Polynomial.X * A.charpoly).coeff (r : ℕ)) * (A ^ (m + (r : ℕ) + 1)) i j) =
        ∑ r : Fin (n + 1),
          -((Polynomial.X * A.charpoly).coeff (r : ℕ)) * (A ^ (m + (r : ℕ) + 1)) i j := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  exact hentry.trans hsumneg

private lemma putnam_2010_b6_entry_root
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (hpow : ∀ k, 1 ≤ k → k ≤ n + 1 → (A ^ k) i j = (A i j) ^ k) :
    (putnam_2010_b6_rec n A).charPoly.IsRoot (A i j) := by
  classical
  let a := A i j
  let E := putnam_2010_b6_rec n A
  have hzero : aeval A E.charPoly = 0 := by
    rw [show E.charPoly = Polynomial.X * A.charpoly by
      simpa [E] using putnam_2010_b6_rec_charPoly n A]
    simp [map_mul, Matrix.aeval_self_charpoly]
  rw [LinearRecurrence.charPoly] at hzero
  simp [E, putnam_2010_b6_rec, pow_add, sub_eq_add_neg] at hzero
  have hsumterm :
      (∑ r : Fin (n + 1),
        (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ))
            ((Polynomial.X * A.charpoly).coeff (r : ℕ)) * A ^ (r : ℕ)) =
      ∑ r : Fin (n + 1),
        ((Polynomial.X * A.charpoly).coeff (r : ℕ)) • A ^ (r : ℕ) := by
    apply Finset.sum_congr rfl
    intro r _
    let c : ℝ := (Polynomial.X * A.charpoly).coeff (r : ℕ)
    change (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ)) c * A ^ (r : ℕ) =
      c • A ^ (r : ℕ)
    rw [← Algebra.smul_def c (A ^ (r : ℕ))]
  rw [← pow_succ A n] at hzero
  erw [hsumterm] at hzero
  have hentry : (A ^ (n + 1)) i j +
      ∑ r : Fin (n + 1),
        ((Polynomial.X * A.charpoly).coeff (r : ℕ)) * (A ^ (r : ℕ)) i j = 0 := by
    have h := congr_fun (congr_fun hzero i) j
    simp only [Matrix.add_apply] at h
    rw [Matrix.sum_apply] at h
    simpa [Matrix.smul_apply] using h
  have hscalar_zero : a ^ (n + 1) +
      ∑ r : Fin (n + 1), ((Polynomial.X * A.charpoly).coeff (r : ℕ)) * a ^ (r : ℕ) = 0 := by
    rw [← hentry]
    congr 1
    · exact (hpow (n + 1) (by omega) (by omega)).symm
    · apply Finset.sum_congr rfl
      intro r _
      by_cases hr0 : (r : ℕ) = 0
      · simp [a, hr0]
      · have hrpos : 1 ≤ (r : ℕ) := Nat.one_le_iff_ne_zero.mpr hr0
        have hrle : (r : ℕ) ≤ n + 1 := by omega
        rw [hpow (r : ℕ) hrpos hrle]
  rw [Polynomial.IsRoot.def]
  rw [LinearRecurrence.charPoly]
  simp only [putnam_2010_b6_rec]
  simp only [Polynomial.eval_sub, Polynomial.eval_monomial, Polynomial.eval_finsetSum]
  simp only [one_mul]
  simp only [sub_eq_add_neg, Finset.sum_neg_distrib, neg_mul, neg_neg]
  exact hscalar_zero

/--
Let $A$ be an $n \times n$ matrix of real numbers for some $n \geq 1$. For each positive integer $k$, let $A^{[k]}$ be the matrix obtained by raising each entry to the $k$th power. Show that if $A^k=A^{[k]}$ for $k=1,2,\dots,n+1$, then $A^k=A^{[k]}$ for all $k \geq 1$.
-/
theorem putnam_2010_b6
(n : ℕ)
(npos : n ≥ 1)
(A : Matrix (Fin n) (Fin n) ℝ)
(Apow : ℕ → Matrix (Fin n) (Fin n) ℝ)
(hApow : ∀ k > 0, Apow k = (fun i j : Fin n => (A i j) ^ k))
: (∀ k ∈ Set.Icc 1 (n + 1), A ^ k = Apow k) → (∀ k ≥ 1, A ^ k = Apow k) :=
by
  classical
  have _hnpos : n ≥ 1 := npos
  intro hbase k hk
  rw [hApow k (by omega)]
  ext i j
  let E := putnam_2010_b6_rec n A
  have hpow (t : ℕ) (ht1 : 1 ≤ t) (htn : t ≤ n + 1) :
      (A ^ t) i j = (A i j) ^ t := by
    rw [hbase t ⟨ht1, htn⟩, hApow t (by omega)]
  have hmatSol : E.IsSolution (fun m => (A ^ (m + 1)) i j) := by
    simpa [E] using putnam_2010_b6_matrix_solution n A i j
  have hroot : E.charPoly.IsRoot (A i j) := by
    simpa [E] using putnam_2010_b6_entry_root n A i j hpow
  have hgeom : E.IsSolution (fun m => (A i j) ^ m) :=
    ((E.geom_sol_iff_root_charPoly (A i j)).2 hroot)
  have hscalarSol : E.IsSolution (fun m => (A i j) ^ (m + 1)) := by
    have h := Submodule.smul_mem E.solSpace (A i j) ((E.is_sol_iff_mem_solSpace _).1 hgeom)
    rw [← E.is_sol_iff_mem_solSpace] at h
    convert h using 1
    ext m
    rw [Pi.smul_apply, smul_eq_mul, pow_succ']
  have hseq : (fun m => (A ^ (m + 1)) i j) = (fun m => (A i j) ^ (m + 1)) := by
    exact (E.eq_iff_eqOn_range_order _ _ hmatSol hscalarSol).2 (by
      intro m hm
      rw [Finset.mem_coe, Finset.mem_range] at hm
      have hm' : m < n + 1 := by simpa [E, putnam_2010_b6_rec] using hm
      exact hpow (m + 1) (by omega) (by omega))
  have hk_eq : k = (k - 1) + 1 := by omega
  have hseq_at := congr_fun hseq (k - 1)
  rw [hk_eq]
  exact hseq_at
