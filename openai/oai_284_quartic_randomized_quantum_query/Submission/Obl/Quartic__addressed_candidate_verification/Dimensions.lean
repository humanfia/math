import Submission.Obl.Quartic__quantum_list_verification.Tensor

set_option autoImplicit false

namespace Submission.Obl.Quartic__addressed_candidate_verification

open QueryComplexity

/-- A full outcome equivalence determines the workspace dimension exactly. -/
theorem workspace_eq_of_basis_equiv {n w W : ℕ} {β : Type*} [Fintype β]
    (hn : 1 ≤ n) (e : QBasis n W ≃ QBasis n w × β) :
    W = w * Fintype.card β := by
  have h := Fintype.card_congr e
  simp only [QBasis, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  have hh : (n * 2) * W = (n * 2) * (w * Fintype.card β) := by
    calc
      _ = n * (2 * W) := by ring
      _ = (n * (2 * w)) * Fintype.card β := h
      _ = _ := by ring
  exact mul_left_cancel₀ (by omega : n * 2 ≠ 0) hh

/-- The accepted tensor construction has a workspace independent of the algorithms. -/
theorem tensor_fixed_workspace {n w q v p : ℕ} (hn : 1 ≤ n)
    (A : QuantumAlgorithm n w q) (r : ℕ)
    (B : QBasis n w → Fin r → QuantumAlgorithm n v p) :
    ∃ (C : QuantumAlgorithm n (w * (n * 2 * v) ^ r) (q + r * p))
      (e : QBasis n (w * (n * 2 * v) ^ r) ≃ QBasis n w × (Fin r → QBasis n v)),
      ∀ x s u, C.finalState x (e.symm (s, u)) =
        A.finalState x s * ∏ j, (B s j).finalState x (u j) := by
  obtain ⟨W, C, e, h⟩ := Submission.Obl.Quartic__quantum_list_verification.tensor A r B
  have hW : W = w * (n * 2 * v) ^ r := by
    simpa only [Fintype.card_fun, QBasis, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Nat.mul_assoc] using workspace_eq_of_basis_equiv hn e
  subst W
  exact ⟨C, e, h⟩

end Submission.Obl.Quartic__addressed_candidate_verification
