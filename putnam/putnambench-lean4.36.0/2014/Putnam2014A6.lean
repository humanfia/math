import Mathlib

open Topology Filter Nat

private lemma putnam_2014_a6_expand {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    (∑ f : Fin n → Fin n, (∏ p : Fin n, M p (f p)) * (∏ p : Fin n, N (f p) p))
      = ∏ p : Fin n, (M * N) p p := by
  classical
  calc
    (∑ f : Fin n → Fin n, (∏ p : Fin n, M p (f p)) * (∏ p : Fin n, N (f p) p))
        = ∑ f : Fin n → Fin n, ∏ p : Fin n, M p (f p) * N (f p) p := by
          simp [Finset.prod_mul_distrib]
    _ = ∏ p : Fin n, ∑ q : Fin n, M p q * N q p := by
          exact (Fintype.prod_sum (fun p q => M p q * N q p)).symm
    _ = ∏ p : Fin n, (M * N) p p := by
          simp [Matrix.mul_apply]

abbrev putnam_2014_a6_solution : ℕ → ℕ := fun n : ℕ => n ^ n
/--
Let \( n \) be a positive integer. What is the largest \( k \) for which there exist \( n \times n \) matrices \( M_1, \ldots, M_k \) and \( N_1, \ldots, N_k \) with real entries such that for all \( i \) and \( j \), the matrix product \( M_i N_j \) has a zero entry somewhere on its diagonal if and only if \( i \neq j \)?
-/
theorem putnam_2014_a6
(n : ℕ)
(kex : ℕ → Prop)
(npos : n > 0)
(hkex : ∀ k ≥ 1, kex k = ∃ M N : Fin k → Matrix (Fin n) (Fin n) ℝ, ∀ i j : Fin k, ((∃ p : Fin n, (M i * N j) p p = 0) ↔ i ≠ j))
: (putnam_2014_a6_solution n ≥ 1 ∧ kex (putnam_2014_a6_solution n)) ∧ (∀ k ≥ 1, kex k → k ≤ putnam_2014_a6_solution n) :=
by
  classical
  dsimp [putnam_2014_a6_solution]
  have hpow_ge_one : 1 ≤ n ^ n := Nat.succ_le_of_lt (Nat.pow_pos npos)
  constructor
  · constructor
    · exact hpow_ge_one
    · have hcard : Fintype.card (Fin n → Fin n) = n ^ n := by
        simp
      let code : Fin (n ^ n) ≃ (Fin n → Fin n) := (Fintype.equivFinOfCardEq hcard).symm
      let M : Fin (n ^ n) → Matrix (Fin n) (Fin n) ℝ :=
        fun i p q => if q = code i p then 1 else 0
      let N : Fin (n ^ n) → Matrix (Fin n) (Fin n) ℝ :=
        fun i q p => if q = code i p then 1 else 0
      have hdiag (i j : Fin (n ^ n)) (p : Fin n) :
          (M i * N j) p p = if code i p = code j p then 1 else 0 := by
        by_cases h : code i p = code j p
        · rw [Matrix.mul_apply]; simp [M, N, h]
        · have h' : code j p ≠ code i p := fun hji => h hji.symm
          rw [Matrix.mul_apply]; simp [M, N, h, h']
      rw [hkex (n ^ n) hpow_ge_one]
      refine ⟨M, N, ?_⟩
      intro i j
      constructor
      · intro hzero hij
        subst j
        rcases hzero with ⟨p, hp⟩
        have hp' := hdiag i i p
        simp at hp'
        rw [hp'] at hp
        norm_num at hp
      · intro hij
        have hfun_ne : code i ≠ code j := by
          intro hfun
          exact hij (code.injective hfun)
        have hpoint : ∃ p : Fin n, code i p ≠ code j p := by
          by_contra hnone
          push_neg at hnone
          exact hfun_ne (funext hnone)
        rcases hpoint with ⟨p, hp⟩
        refine ⟨p, ?_⟩
        rw [hdiag]
        simp [hp]
  · intro k hkge hk
    rw [hkex k hkge] at hk
    rcases hk with ⟨M, N, hMN⟩
    let coeff : Fin k → (Fin n → Fin n) → ℝ :=
      fun i f => ∏ p : Fin n, M i p (f p)
    let evalN (j : Fin k) : ((Fin n → Fin n) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v => ∑ f : Fin n → Fin n, v f * (∏ p : Fin n, N j (f p) p)
        map_add' := by
          intro v w
          simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by
          intro c v
          simp [mul_assoc, Finset.mul_sum] }
    have heval (i j : Fin k) :
        evalN j (coeff i) = ∏ p : Fin n, (M i * N j) p p := by
      simpa [evalN, coeff] using putnam_2014_a6_expand (M i) (N j)
    have hlin : LinearIndependent ℝ coeff := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      have hdiag_ne : evalN i (coeff i) ≠ 0 := by
        rw [heval]
        refine Finset.prod_ne_zero_iff.mpr ?_
        intro p _hp hzero
        exact (hMN i i).mp ⟨p, hzero⟩ rfl
      have hoff (j : Fin k) (hji : j ≠ i) : evalN i (coeff j) = 0 := by
        rw [heval]
        rcases (hMN j i).mpr hji with ⟨p, hp⟩
        exact Finset.prod_eq_zero (Finset.mem_univ p) hp
      have happly := congrArg (fun v => evalN i v) ha
      have hsum : ∑ j : Fin k, a j * evalN i (coeff j) = 0 := by
        simpa [evalN] using happly
      have hsingle : ∑ j : Fin k, a j * evalN i (coeff j) = a i * evalN i (coeff i) := by
        refine Finset.sum_eq_single i ?_ ?_
        · intro j _hj hji
          rw [hoff j hji, mul_zero]
        · intro hi
          simp at hi
      have hmul : a i * evalN i (coeff i) = 0 := by
        rw [← hsingle, hsum]
      exact (mul_eq_zero.mp hmul).resolve_right hdiag_ne
    simpa using hlin.fintype_card_le_finrank
