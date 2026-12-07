import Submission.Obl.Quartic__quantum_list_verification.Registers

set_option autoImplicit false

namespace Submission.Obl.Quartic__quantum_list_verification

open Matrix QueryComplexity

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem permute_single (e : Equiv.Perm α) (a : α) (c : ℂ) :
    (permute e : Matrix α α ℂ) *ᵥ Pi.single a c = Pi.single (e a) c := by
  rw [permute_mulVec]
  ext b
  have h : a = e.symm b ↔ b = e a := by
    constructor
    · intro h
      rw [h, e.apply_symm_apply]
    · intro h
      rw [h, e.symm_apply_apply]
  simp [Pi.single_apply, eq_comm, h]

/-- Any chosen basis state may serve as the common initial state of a family. -/
def fromInit {n w T : ℕ} (A : QuantumAlgorithm n w T) (b : QBasis n w) :
    QuantumAlgorithm n w T where
  U := preGate A.U (permute (Equiv.swap b A.init))
  init := b
  accept := A.accept

theorem fromInit_stateAfter {n w T : ℕ} (A : QuantumAlgorithm n w T)
    (b : QBasis n w) (x : Fin n → Bool) (t : ℕ) :
    (fromInit A b).stateAfter x t = A.stateAfter x t := by
  rw [stateAfter_evolution, stateAfter_evolution]
  change evolution (oracle x) (preGate A.U (permute (Equiv.swap b A.init))) t *ᵥ
    Pi.single b 1 = _
  rw [evolution_preGate, ← Matrix.mulVec_mulVec, permute_single, Equiv.swap_apply_left]

theorem fromInit_finalState {n w T : ℕ} (A : QuantumAlgorithm n w T)
    (b : QBasis n w) (x : Fin n → Bool) :
    (fromInit A b).finalState x = A.finalState x :=
  fromInit_stateAfter A b x T

/-- Deferred measurement and coherent classical control, with fresh retained workspace.
The two measured outcomes have exactly the sequential joint amplitude law. -/
theorem bind {n w q v p : ℕ} (A : QuantumAlgorithm n w q)
    (B : QBasis n w → QuantumAlgorithm n v p) :
    ∃ (W : ℕ) (C : QuantumAlgorithm n W (q + p))
      (e : QBasis n W ≃ QBasis n w × QBasis n v),
      ∀ (x : Fin n → Bool) (s : QBasis n w) (t : QBasis n v),
        C.finalState x (e.symm (s, t)) = A.finalState x s * (B s).finalState x t := by
  classical
  let W := w * (n * 2 * v)
  let ea : Fin W ≃ Fin w × QBasis n v := Fintype.equivOfCardEq (by
    simp [W, QBasis, Nat.mul_assoc])
  let eb : Fin W ≃ Fin v × QBasis n w := Fintype.equivOfCardEq (by
    simp [W, QBasis]
    ring)
  let ra := registerEquiv (n := n) ea
  let rb := registerEquiv (n := n) eb
  let b₀ := (B A.init).init
  let B' := fun s => fromInit (B s) b₀
  let ca := familyCode ea (fun _ => A.U) q
  let cb := familyCode eb (fun s => (B' s).U) p
  let sw : Equiv.Perm (QBasis n W) :=
    ra.trans ((Equiv.prodComm _ _).trans rb.symm)
  let c := ca.append (.gate (permute sw) cb)
  have hc : c.cost = q + p := by simp [c, ca, cb, Code.cost]
  let C : QuantumAlgorithm n W (q + p) :=
    ⟨c.gates, ra.symm (A.init, b₀), fun _ => false⟩
  have hC (x : Fin n → Bool) : C.finalState x =
      c.run x (Pi.single (ra.symm (A.init, b₀)) 1) := by
    rw [QuantumAlgorithm.finalState, stateAfter_evolution]
    change evolution (oracle x) c.gates (q + p) *ᵥ
      Pi.single (ra.symm (A.init, b₀)) 1 = _
    rw [← hc, Code.evolution_gates]
    rfl
  have ha (x : Fin n → Bool) (s : QBasis n w) (t : QBasis n v) :
      ca.run x (Pi.single (ra.symm (A.init, b₀)) 1) (ra.symm (s, t)) =
        A.finalState x s * (if t = b₀ then 1 else 0) := by
    rw [familyCode_run]
    have hf : (fun s' : QBasis n w => (Pi.single (ra.symm (A.init, b₀)) 1 :
        QBasis n W → ℂ) (ra.symm (s', t))) =
        (Pi.single A.init (if t = b₀ then 1 else 0) : QBasis n w → ℂ) := by
      ext s'
      by_cases ht : t = b₀ <;> by_cases hs : s' = A.init <;>
        simp [ra.symm.injective.eq_iff, ht, hs]
    rw [hf, Matrix.mulVec_single]
    change evolution (oracle x) A.U q s A.init * (if t = b₀ then 1 else 0) = _
    rw [← stateAfter_entry]
    rfl
  have hsw (t : QBasis n v) (s : QBasis n w) :
      sw.symm (rb.symm (t, s)) = ra.symm (s, t) := by
    simp [sw]
  refine ⟨W, C, rb.trans (Equiv.prodComm _ _), ?_⟩
  intro x s t
  rw [hC]
  change (ca.append (.gate (permute sw) cb)).run x
    (Pi.single (ra.symm (A.init, b₀)) 1) (rb.symm (t, s)) = _
  rw [Code.run_append, Code.run_gate, familyCode_run]
  have hf : (fun t' => ((permute sw : Matrix (QBasis n W) (QBasis n W) ℂ) *ᵥ
      ca.run x (Pi.single (ra.symm (A.init, b₀)) 1)) (rb.symm (t', s))) =
      Pi.single b₀ (A.finalState x s) := by
    ext t'
    rw [permute_mulVec]
    change ca.run x (Pi.single (ra.symm (A.init, b₀)) 1)
      (sw.symm (rb.symm (t', s))) = _
    rw [hsw, ha]
    by_cases ht : t' = b₀ <;> simp [ht]
  rw [hf, Matrix.mulVec_single]
  change evolution (oracle x) (B' s).U p t (B' s).init * A.finalState x s = _
  rw [← stateAfter_entry (B' s) x p t, ← QuantumAlgorithm.finalState,
    fromInit_finalState]
  exact mul_comm _ _

end Submission.Obl.Quartic__quantum_list_verification
