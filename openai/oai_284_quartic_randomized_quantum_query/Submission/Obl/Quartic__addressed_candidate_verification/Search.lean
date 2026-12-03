import Submission.Obl.Quartic__addressed_candidate_verification.Tests

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_candidate_verification

open QueryComplexity Submission.Lib.QuarticCertificate

/-- The literal general conjunction-search assumption. -/
def ConjunctionBound (K : ℕ) : Prop :=
  ∀ (n k d a : ℕ) (tests : Fin k → DecisionTree n),
    1 ≤ n → 1 ≤ k → (∀ j, (tests j).depth ≤ d) →
      ∃ (w q : ℕ) (A : QuantumAlgorithm n w q),
        (q : ℝ) ≤ (K : ℝ) * (d + 1 : ℝ) * Real.sqrt (k : ℝ) * (a + 1 : ℝ) ∧
        (∀ x, (∀ j, (tests j).eval x = true) → A.acceptProb x = 1) ∧
        (∀ x, (∃ j, (tests j).eval x = false) → A.acceptProb x ≤ (1 / 4 : ℝ) ^ a)

/-- A single conjunction algorithm works under every addressed input routing. -/
theorem exists_view_verifier {K : ℕ} (hsearch : ConjunctionBound K)
    {m r l N S : ℕ} (hm : 1 ≤ m) (a : ℕ)
    (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool)
    (V : Fin (S + 2) → DecisionTree (N + S + 1))
    (hdepth : ∀ g, (V g).depth ≤ 3)
    (hV : ∀ (z : Fin N → Bool) (y : Fin S → Bool) (b : Bool),
      (P z = some b ∧ y = E z) ↔
        ∀ g, (V g).eval (Fin.append (Fin.append z y) (fun _ : Fin 1 => b)) = true)
    (decode : (Fin l → Bool) ≃ Fin m) :
    ∃ (w q : ℕ) (B : QuantumAlgorithm (Fintype.card (ViewIndex m r l N S)) w q),
      (q : ℝ) ≤ (K : ℝ) * (l + 4 : ℝ) *
        Real.sqrt ((2 * m + r * (S + 2) : ℕ) : ℝ) * (a + 1 : ℝ) ∧
      (∀ x i s, WinsAt P E decode (readInput x) i s →
        B.acceptProb (viewInput x i s) = 1) ∧
      (∀ x i, (¬ ∃ s, WinsAt P E decode (readInput x) i s) →
        ∀ s, B.acceptProb (viewInput x i s) ≤ (1 / 4 : ℝ) ^ a) := by
  let k := Fintype.card (TestIndex m r S)
  let tests : Fin k → DecisionTree (Fintype.card (ViewIndex m r l N S)) :=
    fun j => viewTest V decode ((Fintype.equivFin _).symm j)
  have hn : 1 ≤ Fintype.card (ViewIndex m r l N S) := by
    simp only [ViewIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hk : 1 ≤ k := by
    dsimp [k]
    rw [localTest_count]
    omega
  obtain ⟨w, q, B, hq, hyes, hno⟩ :=
    hsearch _ k (l + 3) a tests hn hk (fun j => viewTest_depth V hdepth decode _)
  refine ⟨w, q, B, ?_, ?_, ?_⟩
  · norm_num [k, localTest_count, Nat.cast_add, Nat.cast_ofNat, add_assoc, two_mul] at hq ⊢
    exact hq
  · intro x i s hwin
    apply hyes
    intro j
    exact (winsAt_iff_viewTests P E V hV decode x i s).mp hwin _
  · intro x i hnot s
    apply hno
    obtain ⟨j, hj⟩ := nonwinner_has_failed_test P E V hV decode x i hnot s
    refine ⟨Fintype.equivFin _ j, ?_⟩
    have he := viewTest_eval V decode x i s j
    have hf : (viewTest V decode j).eval (viewInput x i s) = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have := he.mp ht
      simp [hj] at this
    simpa [tests] using hf

end Submission.Obl.Quartic__addressed_candidate_verification
