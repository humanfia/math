import Submission.Obl.Quartic__quantum_list_verification.Bind

set_option autoImplicit false

namespace Submission.Obl.Quartic__quantum_list_verification

open Matrix QueryComplexity

/-- Adjoin one fresh register to a tuple of retained measurement outcomes. -/
def snocOutcome {α β : Type*} (r : ℕ) :
    ((α × (Fin r → β)) × β) ≃ (α × (Fin (r + 1) → β)) where
  toFun z := (z.1.1, Fin.snoc z.1.2 z.2)
  invFun z := ((z.1, Fin.init z.2), z.2 (Fin.last r))
  left_inv z := by simp
  right_inv z := by simp [Fin.snoc_init_self]

/-- Sequentially run a fixed number of fresh algorithms, controlled by the first outcome. -/
theorem tensor {n w q v p : ℕ} (A : QuantumAlgorithm n w q) (r : ℕ)
    (B : QBasis n w → Fin r → QuantumAlgorithm n v p) :
    ∃ (W : ℕ) (C : QuantumAlgorithm n W (q + r * p))
      (e : QBasis n W ≃ QBasis n w × (Fin r → QBasis n v)),
      ∀ (x : Fin n → Bool) (s : QBasis n w) (u : Fin r → QBasis n v),
        C.finalState x (e.symm (s, u)) =
          A.finalState x s * ∏ j, (B s j).finalState x (u j) := by
  classical
  induction r with
  | zero =>
    let e : QBasis n w ≃ QBasis n w × (Fin 0 → QBasis n v) :=
      { toFun := fun s => (s, fun j => Fin.elim0 j)
        invFun := Prod.fst
        left_inv := fun _ => rfl
        right_inv := fun z => by
          change (z.1, fun j => Fin.elim0 j) = z
          apply Prod.ext
          · rfl
          · funext j
            exact Fin.elim0 j }
    have hzero : q + 0 * p = q := by simp
    let C : QuantumAlgorithm n w (q + 0 * p) := ⟨A.U, A.init, A.accept⟩
    refine ⟨w, C, e, ?_⟩
    intro x s u
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    simp only [QuantumAlgorithm.finalState, stateAfter_evolution]
    change (evolution (oracle x) A.U (q + 0 * p) *ᵥ Pi.single A.init 1) s = _
    rw [hzero]
  | succ r ih =>
    obtain ⟨W₀, C₀, e₀, h₀⟩ := ih (fun s j => B s j.castSucc)
    obtain ⟨W, C, e, h⟩ := bind C₀ (fun z => B (e₀ z).1 (Fin.last r))
    have hcost : q + r * p + p = q + (r + 1) * p := by ring
    let C' : QuantumAlgorithm n W (q + (r + 1) * p) :=
      ⟨C.U, C.init, C.accept⟩
    have hC (x : Fin n → Bool) : C'.finalState x = C.finalState x := by
      simp only [QuantumAlgorithm.finalState, stateAfter_evolution]
      change evolution (oracle x) C.U (q + (r + 1) * p) *ᵥ Pi.single C.init 1 =
        evolution (oracle x) C.U (q + r * p + p) *ᵥ Pi.single C.init 1
      exact congrArg (fun t => evolution (oracle x) C.U t *ᵥ Pi.single C.init 1) hcost.symm
    let E := e.trans ((Equiv.prodCongr e₀ (Equiv.refl _)).trans (snocOutcome r))
    refine ⟨W, C', E, ?_⟩
    intro x s u
    rw [hC]
    change C.finalState x (e.symm (e₀.symm (s, Fin.init u), u (Fin.last r))) = _
    rw [h, h₀]
    simp only [e₀.apply_symm_apply]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.init, mul_assoc]

end Submission.Obl.Quartic__quantum_list_verification
