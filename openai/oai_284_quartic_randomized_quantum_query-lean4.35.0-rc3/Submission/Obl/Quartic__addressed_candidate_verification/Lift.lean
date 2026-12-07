import Submission.Obl.Quartic__addressed_candidate_verification.Wire

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_candidate_verification.WireSimulation

open QueryComplexity Matrix
open Submission.Obl.Quartic__quantum_list_verification

variable {n N w q : ℕ}

def liftCode (A : QuantumAlgorithm N w q) (wire : Fin N → Fin n ⊕ Bool)
    (fallback : Fin n) : ℕ → Code n (Fintype.card (Virtual N w))
  | 0 => .gate (workspaceGate (A.U 0)) .nil
  | k + 1 => (liftCode A wire fallback k).append
      ((lookupCode wire fallback).append (.gate (workspaceGate (A.U (k + 1))) .nil))

@[simp] theorem liftCode_cost (A : QuantumAlgorithm N w q)
    (wire : Fin N → Fin n ⊕ Bool) (fallback : Fin n) (k : ℕ) :
    (liftCode A wire fallback k).cost = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [liftCode, Code.cost, ih]; omega

theorem liftCode_run (A : QuantumAlgorithm N w q)
    (wire : Fin N → Fin n ⊕ Bool) (fallback : Fin n) (k : ℕ)
    (x : Fin n → Bool) (f : Virtual N w → ℂ) :
    (liftCode A wire fallback k).run x (embed fallback f) =
      embed fallback (evolution (oracle (fun j => (wire j).elim x id)) A.U k *ᵥ f) := by
  induction k with
  | zero => simp [liftCode, workspaceGate_embed, evolution]
  | succ k ih =>
    simp only [liftCode, Code.run_append, Code.run_gate, Code.run_nil]
    rw [ih, lookupCode_embed, workspaceGate_embed]
    simp only [evolution, Matrix.mulVec_mulVec, Matrix.mul_assoc]

def encode (fallback : Fin n) (s : Virtual N w) : Space n N w :=
  (fallback, false, Fintype.equivFin _ s)

def decode (s : Space n N w) : Virtual N w := (Fintype.equivFin _).symm s.2.2

@[simp] theorem decode_encode (fallback : Fin n) (s : Virtual N w) :
    decode (encode fallback s) = s := by simp [encode, decode]

theorem embed_single (fallback : Fin n) (s : Virtual N w) :
    embed fallback (Pi.single s 1) = (Pi.single (encode fallback s) 1 : Space n N w → ℂ) := by
  funext t
  rcases t with ⟨i, b, z⟩
  have hz : (Fintype.equivFin (Virtual N w)).symm z = s ↔
      z = Fintype.equivFin _ s := by
    constructor
    · intro h
      exact ((Fintype.equivFin _).apply_symm_apply z).symm.trans (congrArg _ h)
    · intro h
      simp [h]
  by_cases hi : i = fallback <;> cases b <;>
    simp [embed, encode, Pi.single_apply, hi, hz, eq_comm]

def liftAlgorithm (A : QuantumAlgorithm N w q)
    (wire : Fin N → Fin n ⊕ Bool) (fallback : Fin n) :
    QuantumAlgorithm n (Fintype.card (Virtual N w)) (2 * q) where
  U := (liftCode A wire fallback q).gates
  init := encode fallback A.init
  accept s := A.accept (decode s)

theorem liftAlgorithm_finalState (A : QuantumAlgorithm N w q)
    (wire : Fin N → Fin n ⊕ Bool) (fallback : Fin n) (x : Fin n → Bool) :
    (liftAlgorithm A wire fallback).finalState x =
      embed fallback (A.finalState (fun j => (wire j).elim x id)) := by
  rw [QuantumAlgorithm.finalState, stateAfter_evolution]
  change evolution (oracle x) (liftCode A wire fallback q).gates (2 * q) *ᵥ
    Pi.single (encode fallback A.init) 1 = _
  rw [← liftCode_cost A wire fallback q, Code.evolution_gates]
  change (liftCode A wire fallback q).run x (Pi.single (encode fallback A.init) 1) = _
  rw [← embed_single, liftCode_run, ← stateAfter_evolution]
  rfl

theorem liftAlgorithm_acceptProb (A : QuantumAlgorithm N w q)
    (wire : Fin N → Fin n ⊕ Bool) (fallback : Fin n) (x : Fin n → Bool) :
    (liftAlgorithm A wire fallback).acceptProb x =
      A.acceptProb (fun j => (wire j).elim x id) := by
  classical
  unfold QuantumAlgorithm.acceptProb
  calc
    _ = ∑ p : Virtual N w × (Fin n × Bool),
        if A.accept p.1 then Complex.normSq
          (embed fallback (A.finalState (fun j => (wire j).elim x id)) (unpack.symm p)) else 0 := by
      apply Fintype.sum_equiv unpack
      intro z
      simp only [Equiv.symm_apply_apply]
      change (if A.accept (decode z) then Complex.normSq
        ((liftAlgorithm A wire fallback).finalState x z) else 0) = _
      rw [liftAlgorithm_finalState]
      rfl
    _ = _ := by
      simp [Fintype.sum_prod_type, embed, unpack, apply_ite]

end Submission.Obl.Quartic__addressed_candidate_verification.WireSimulation
