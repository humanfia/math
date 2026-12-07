import Submission.Obl.Quartic__quantum_totalization.Encoding
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Quartic__quantum_totalization

lemma constant_singleton_list (n : ℕ) (hn : 1 ≤ n) :
    ∃ A : QueryComplexity.QuantumAlgorithm n 1 0,
      ∃ output : QueryComplexity.QBasis n 1 → Finset (Fin 1),
        (∀ s, (output s).card ≤ 1) ∧
        ∀ (x : Fin n → Bool) (i : Fin 1),
          (99 : ℝ) / 100 ≤ ∑ s, if i ∈ output s then
            Complex.normSq (A.finalState x s) else 0 := by
  classical
  let s₀ : QueryComplexity.QBasis n 1 := (⟨0, hn⟩, false, 0)
  let A : QueryComplexity.QuantumAlgorithm n 1 0 :=
    { U := fun _ => 1, init := s₀, accept := fun _ => false }
  refine ⟨A, fun _ => Finset.univ, ?_, ?_⟩
  · intro s
    simp
  · intro x i
    have hstate : A.finalState x = Pi.single s₀ 1 := by
      change Matrix.mulVec (1 : Matrix (QueryComplexity.QBasis n 1)
        (QueryComplexity.QBasis n 1) ℂ) (Pi.single s₀ 1) = Pi.single s₀ 1
      exact Matrix.one_mulVec _
    rw [hstate]
    have hi : i = 0 := Subsingleton.elim _ _
    norm_num [Pi.single_apply, hi, s₀]

end Submission.Obl.Quartic__quantum_totalization
