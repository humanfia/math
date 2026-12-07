import Submission.Obl.Quartic__prepare_history.Preparation
import Submission.Obl.Quartic__prepare_history.Product
set_option linter.unusedVariables false

/-!
# `Submission.Quartic.prepare_history`

Prepare a uniform candidate with no queries, retain it while running each
comparison in a fresh workspace, and accept when every comparison accepts.
The exact tensor law gives the product weight of each candidate. The
construction uses exactly `h.length * c` queries, so the universal constant
in the stated bound can be chosen to be one.
-/

theorem Submission.Quartic.prepare_history : ∃ K : ℕ, 1 ≤ K ∧ ∀ (n m w c : ℕ), 1 ≤ n → 2 ≤ m → 1 ≤ c → ∀ (comp : Fin m → Fin m → QueryComplexity.QuantumAlgorithm n w c) (h : List (Fin m)), ∃ (W q : ℕ) (A : QueryComplexity.QuantumAlgorithm n W q) (label : QueryComplexity.QBasis n W → Fin m), q ≤ K * c * (h.length + 1) ∧ ∀ x : Fin n → Bool, (∀ i : Fin m, (∑ s, if A.accept s = true ∧ label s = i then Complex.normSq (A.finalState x s) else 0) = (h.map (fun p => (comp i p).acceptProb x)).prod / (m : ℝ)) ∧ A.acceptProb x = (∑ i : Fin m, (h.map (fun p => (comp i p).acceptProb x)).prod) / (m : ℝ) := by
  classical
  refine ⟨1, le_rfl, ?_⟩
  intro n m w c hn hm hc comp h
  obtain ⟨U, hU⟩ := Submission.Obl.Quartic__prepare_history.exists_uniform_algorithm
    n m hn (by omega)
  obtain ⟨W, A, out, hA⟩ := Submission.Obl.Quartic__prepare_history.tensor_all U
    h.length (fun s j => comp s.2.2 h[j.val])
  refine ⟨W, 0 + h.length * c, A, fun z => (out z).2.2, ?_, ?_⟩
  · simp only [zero_add, one_mul]
    nlinarith
  · intro x
    have hraw (s : QueryComplexity.QBasis n m) :
        (∑ z, if A.accept z = true ∧ out z = s then
          Complex.normSq (A.finalState x z) else 0) =
        1 / ((n : ℝ) * 2 * m) *
          (h.map (fun p => (comp s.2.2 p).acceptProb x)).prod := by
      rw [hA, hU]
      rw [Fin.prod_univ_fun_getElem h (fun p => (comp s.2.2 p).acceptProb x)]
    have hlabel (i : Fin m) :
        (∑ z, if A.accept z = true ∧ (out z).2.2 = i then
          Complex.normSq (A.finalState x z) else 0) =
        (h.map (fun p => (comp i p).acceptProb x)).prod / (m : ℝ) := by
      calc
        _ = ∑ s : QueryComplexity.QBasis n m, if s.2.2 = i then
            ∑ z, if A.accept z = true ∧ out z = s then
              Complex.normSq (A.finalState x z) else 0 else 0 := by
          have hf := Submission.Obl.Quartic__prepare_history.sum_by_outcome
            (fun z => if A.accept z = true then Complex.normSq (A.finalState x z) else 0)
            out (fun s => s.2.2 = i)
          simpa only [← ite_and, and_comm] using hf
        _ = ∑ s : QueryComplexity.QBasis n m, if s.2.2 = i then
            1 / ((n : ℝ) * 2 * m) *
              (h.map (fun p => (comp s.2.2 p).acceptProb x)).prod else 0 := by
          simp_rw [hraw]
        _ = _ := by
          simp only [QueryComplexity.QBasis, Fintype.sum_prod_type,
            Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          field_simp [hn0, hm0]
          <;> ring
    refine ⟨hlabel, ?_⟩
    calc
      A.acceptProb x = ∑ i : Fin m, ∑ z,
          if A.accept z = true ∧ (out z).2.2 = i then
            Complex.normSq (A.finalState x z) else 0 := by
        rw [QueryComplexity.QuantumAlgorithm.acceptProb, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        cases A.accept z <;> simp
      _ = ∑ i : Fin m, (h.map (fun p => (comp i p).acceptProb x)).prod / (m : ℝ) := by
        simp_rw [hlabel]
      _ = _ := by rw [Finset.sum_div]
