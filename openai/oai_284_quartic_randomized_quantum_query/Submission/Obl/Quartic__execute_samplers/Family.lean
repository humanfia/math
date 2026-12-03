import Submission.Obl.Quartic__execute_samplers.Blocks
import Submission.Obl.Quartic__execute_samplers.Normalization

set_option autoImplicit false

namespace Submission.Obl.Quartic__execute_samplers

open QueryComplexity
open scoped BigOperators

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The disjoint union of finite workspaces is again one standard workspace. -/
noncomputable def familyBasisEquiv (n : ℕ) (v : J → ℕ) :
    QBasis n (Fintype.card (Σ j, Fin (v j))) ≃ (Σ j, QBasis n (v j)) where
  toFun s :=
    let z := (Fintype.equivFin (Σ j, Fin (v j))).symm s.2.2
    ⟨z.1, (s.1, s.2.1, z.2)⟩
  invFun s :=
    (s.2.1, s.2.2.1, Fintype.equivFin (Σ j, Fin (v j)) ⟨s.1, s.2.2.2⟩)
  left_inv := by
    rintro ⟨i,b,z⟩
    dsimp
    simp only [Sigma.eta, Equiv.apply_symm_apply]
  right_inv := by
    rintro ⟨j,i,b,z⟩
    exact congrArg (fun y : Σ j, Fin (v j) =>
      (⟨y.1, (i, b, y.2)⟩ : Σ j, QBasis n (v j)))
      ((Fintype.equivFin (Σ j, Fin (v j))).symm_apply_apply ⟨j,z⟩)

noncomputable def familyAlgorithm {n r : ℕ} (v : J → ℕ)
    (B : ∀ j, QuantumAlgorithm n (v j) r) (j₀ : J) :
    QuantumAlgorithm n (Fintype.card (Σ j, Fin (v j))) r where
  U t := relabelUnitary (familyBasisEquiv n v).symm (sigmaUnitary fun j => (B j).U t)
  init := (familyBasisEquiv n v).symm ⟨j₀, (B j₀).init⟩
  accept _ := false

lemma familyUnitary_apply {n r : ℕ} (v : J → ℕ)
    (B : ∀ j, QuantumAlgorithm n (v j) r) (j₀ : J) (t : ℕ)
    (a : QBasis n (Fintype.card (Σ j, Fin (v j))) → ℂ) (j : J) (s : QBasis n (v j)) :
    Matrix.mulVec ((familyAlgorithm v B j₀).U t : Matrix _ _ ℂ) a
      ((familyBasisEquiv n v).symm ⟨j,s⟩) =
    Matrix.mulVec ((B j).U t : Matrix _ _ ℂ)
      (fun u => a ((familyBasisEquiv n v).symm ⟨j,u⟩)) s := by
  change Matrix.mulVec (relabelUnitary (familyBasisEquiv n v).symm _ : Matrix _ _ ℂ) a
    ((familyBasisEquiv n v).symm ⟨j,s⟩) = _
  rw [relabelUnitary_mulVec, sigmaUnitary_mulVec]

lemma familyOracle_apply {n : ℕ} (v : J → ℕ) (x : Fin n → Bool)
    (a : QBasis n (Fintype.card (Σ j, Fin (v j))) → ℂ) (j : J) (s : QBasis n (v j)) :
    Matrix.mulVec (oracle x) a ((familyBasisEquiv n v).symm ⟨j,s⟩) =
    Matrix.mulVec (oracle x) (fun u => a ((familyBasisEquiv n v).symm ⟨j,u⟩)) s := by
  rw [oracle_apply_vec, oracle_apply_vec]
  rfl

lemma familyAlgorithm_state {n r : ℕ} (v : J → ℕ)
    (B : ∀ j, QuantumAlgorithm n (v j) r) (j₀ : J) (x : Fin n → Bool)
    (t : ℕ) (j : J) (s : QBasis n (v j)) :
    (familyAlgorithm v B j₀).stateAfter x t ((familyBasisEquiv n v).symm ⟨j,s⟩) =
      if j = j₀ then (B j).stateAfter x t s else 0 := by
  classical
  induction t generalizing j s with
  | zero =>
    rw [QuantumAlgorithm.stateAfter, familyUnitary_apply]
    by_cases hj : j = j₀
    · subst j
      simp only [if_pos rfl, QuantumAlgorithm.stateAfter]
      congr 1
      funext u
      simp only [familyAlgorithm, Pi.single_apply, (familyBasisEquiv n v).symm.injective.eq_iff,
        Sigma.mk.inj_iff, heq_eq_eq, true_and]
    · simp only [if_neg hj]
      have hz : (fun u : QBasis n (v j) =>
          (Pi.single (familyAlgorithm v B j₀).init 1 :
            QBasis n (Fintype.card (Σ j, Fin (v j))) → ℂ)
            ((familyBasisEquiv n v).symm ⟨j,u⟩)) = 0 := by
        funext u
        apply Pi.single_eq_of_ne
        intro he
        have hf := congrArg (fun s => ((familyBasisEquiv n v) s).1) he
        exact hj (by simpa [familyAlgorithm] using hf)
      rw [hz, Matrix.mulVec_zero]
      rfl
  | succ t ih =>
    rw [QuantumAlgorithm.stateAfter, familyUnitary_apply]
    simp_rw [familyOracle_apply]
    have hf : (fun u => (familyAlgorithm v B j₀).stateAfter x t
        ((familyBasisEquiv n v).symm ⟨j,u⟩)) =
        (fun u => if j = j₀ then (B j).stateAfter x t u else 0) := by
      funext u; exact ih j u
    rw [hf]
    by_cases hj : j = j₀
    · simp only [hj, if_pos, QuantumAlgorithm.stateAfter]
    · simp only [hj, if_false]
      change Matrix.mulVec ((B j).U (t + 1) : Matrix _ _ ℂ)
        (Matrix.mulVec (oracle x) (0 : QBasis n (v j) → ℂ)) s = 0
      simp only [Matrix.mulVec_zero, Pi.zero_apply]

lemma familyAlgorithm_finalState {n r : ℕ} (v : J → ℕ)
    (B : ∀ j, QuantumAlgorithm n (v j) r) (j₀ : J) (x : Fin n → Bool)
    (j : J) (s : QBasis n (v j)) :
    (familyAlgorithm v B j₀).finalState x ((familyBasisEquiv n v).symm ⟨j,s⟩) =
      if j = j₀ then (B j).finalState x s else 0 :=
  familyAlgorithm_state v B j₀ x r j s

lemma familyAlgorithm_expect {n r : ℕ} (v : J → ℕ)
    (B : ∀ j, QuantumAlgorithm n (v j) r) (j₀ : J) (x : Fin n → Bool)
    (f : (Σ j, QBasis n (v j)) → ℝ) :
    massExpect (familyAlgorithm v B j₀) x (fun s => f (familyBasisEquiv n v s)) =
      massExpect (B j₀) x (fun s => f ⟨j₀,s⟩) := by
  classical
  unfold massExpect
  calc
    _ = ∑ z : Σ j, QBasis n (v j), f z *
        Complex.normSq ((familyAlgorithm v B j₀).finalState x
          ((familyBasisEquiv n v).symm z)) := by
      apply Fintype.sum_equiv (familyBasisEquiv n v)
      intro s
      simp only [Equiv.symm_apply_apply]
    _ = _ := by
      rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
      rw [Fintype.sum_eq_single j₀]
      · simp [familyAlgorithm_finalState]
      · intro j hj
        simp only [familyAlgorithm_finalState, if_neg hj, Complex.normSq_zero,
          mul_zero, Finset.sum_const_zero]

end Submission.Obl.Quartic__execute_samplers
