import Submission.Obl.Quartic__quantum_totalization.Statements
import Submission.Obl.Quartic__quantum_totalization.Bounds
import Submission.Obl.Quartic__quantum_totalization.Singleton

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Quartic__quantum_totalization

lemma tournament_with_singleton (ht : TournamentStatement) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ (t n w qc : ℕ), 1 ≤ n → 1 ≤ qc →
      ∀ comp : Fin (4 ^ t) → Fin (4 ^ t) → QueryComplexity.QuantumAlgorithm n w qc,
      (∀ (x : Fin n → Bool) (i : Fin (4 ^ t)), (comp i i).acceptProb x = 0) →
      (∀ (x : Fin n → Bool) (i j : Fin (4 ^ t)), i ≠ j →
        (comp i j).acceptProb x + (comp j i).acceptProb x = 1) →
      ∃ (W ql : ℕ) (A : QueryComplexity.QuantumAlgorithm n W ql)
        (output : QueryComplexity.QBasis n W → Finset (Fin (4 ^ t))),
        (ql : ℝ) ≤ (D : ℝ) * (qc : ℝ) * Real.sqrt ((4 ^ t : ℕ) : ℝ) *
          (1 + Real.log ((4 ^ t : ℕ) : ℝ)) ^ 3 ∧
        (∀ s, (output s).card ≤ rounds t) ∧
        ∀ (x : Fin n → Bool) (i : Fin (4 ^ t)),
          (∀ j, j ≠ i → 1 - 1 / (1000 * (rounds t : ℝ)) ≤ (comp i j).acceptProb x) →
          (99 : ℝ) / 100 ≤ ∑ s, if i ∈ output s then
            Complex.normSq (A.finalState x s) else 0 := by
  rcases ht with ⟨D, hD, ht⟩
  refine ⟨D, hD, ?_⟩
  intro t n w qc hn hqc comp hdiag hcompl
  cases t with
  | zero =>
    rcases constant_singleton_list n hn with ⟨A, output, hcard, hprob⟩
    refine ⟨1, 0, A, output, ?_, ?_, ?_⟩
    · norm_num
      positivity
    · intro s
      exact (hcard s).trans (rounds_bounds 0).1
    · intro x i _
      exact hprob x i
  | succ t =>
    have hm : 2 ≤ 4 ^ (t + 1) := by
      rw [pow_succ]
      have := four_pow_pos t
      omega
    exact ht n (4 ^ (t + 1)) w qc hn hm hqc comp hdiag hcompl

lemma assemble (hcomp : ComparisonStatement) (hsearch : SearchStatement)
    (hver : VerificationStatement) (hlists : ListStatement) : TargetStatement := by
  classical
  intro ht c hc
  rcases hcomp c hc with ⟨C, a, hC, hcomp⟩
  rcases hver hsearch c hc with ⟨H, b, hH, hver⟩
  rcases tournament_with_singleton ht with ⟨D, hD, htour⟩
  rcases combine_costs D C H a b with ⟨K, e, hK, hcost⟩
  refine ⟨K, e, hK, ?_⟩
  intro t N S P E V decode hn hS hdepth hlocal hfast
  change (QueryComplexity.Q (targetFunction t N S P E decode) : ℝ) ≤
    (K : ℝ) * (2 : ℝ) ^ t * (t + 1 : ℝ) ^ e
  have hsize := layout_pos t N S
  rcases hcomp t N S P E decode hn hfast with
    ⟨wc, qc, comp, hqcpos, hqc, hdiag, hcompl, hdom⟩
  rcases hver t N S P E V decode hn hS hdepth hlocal hfast with
    ⟨wv, qv, ver, hqv, hcomplete, hsound⟩
  rcases htour t (inputSize t N S) wc qc hsize hqcpos comp hdiag hcompl with
    ⟨wl, ql, A, output, hql, hcard, hcover⟩
  have hzero : ∀ x : Fin (inputSize t N S) → Bool,
      targetFunction t N S P E decode x = false → ∀ i,
        (ver i).acceptProb x ≤ 1 / (1000 * (rounds t : ℝ)) := by
    intro x hx i
    apply hsound x i
    intro hi
    have hnot : ¬ ∃ j, Wins t N S P E decode x j :=
      @of_decide_eq_false _ (Classical.propDecidable _) hx
    exact hnot ⟨i, hi⟩
  have hone : ∀ x : Fin (inputSize t N S) → Bool,
      targetFunction t N S P E decode x = true → ∃ i : Fin (4 ^ t),
        1 - (1 / 100 : ℝ) ≤
          (∑ s, if i ∈ output s then Complex.normSq (A.finalState x s) else 0) ∧
        1 - 1 / (1000 * (rounds t : ℝ)) ≤ (ver i).acceptProb x := by
    intro x hx
    have hyes : ∃ i, Wins t N S P E decode x i :=
      @of_decide_eq_true _ (Classical.propDecidable _) hx
    rcases hyes with ⟨i, hi⟩
    refine ⟨i, ?_, hcomplete x i hi⟩
    have h := hcover x i (hdom x i hi)
    norm_num at h ⊢
    exact h
  have hTpos : 0 < (rounds t : ℝ) := by exact_mod_cast (rounds_bounds t).1
  rcases hlists (inputSize t N S) (4 ^ t) (rounds t) wl ql wv qv
      (targetFunction t N S P E decode) A output ver
      (1 / 100 : ℝ) (1 / (1000 * (rounds t : ℝ))) hsize (four_pow_pos t)
      (rounds_bounds t).1 (by norm_num) (by positivity) (error_budget t)
      hcard hzero hone with ⟨W, qf, B, hqf, hcomputes⟩
  have hQ : QueryComplexity.Q (targetFunction t N S P E decode) ≤ qf := by
    apply csInf_le
    · exact ⟨0, fun _ _ => Nat.zero_le _⟩
    · exact ⟨W, B, hcomputes⟩
  have hQreal : (QueryComplexity.Q (targetFunction t N S P E decode) : ℝ) ≤ qf := by
    exact_mod_cast hQ
  exact hQreal.trans (hcost t qc ql qv qf hqc hql hqv hqf)

end Submission.Obl.Quartic__quantum_totalization
