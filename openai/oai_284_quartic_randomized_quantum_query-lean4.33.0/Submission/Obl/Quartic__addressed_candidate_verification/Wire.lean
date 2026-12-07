import Submission.Obl.Quartic__quantum_list_verification.Code

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_candidate_verification.WireSimulation

open QueryComplexity Matrix

open Submission.Obl.Quartic__quantum_list_verification

variable {n N w : ℕ}

abbrev Virtual (N w : ℕ) := QBasis N w
abbrev Space (n N w : ℕ) := QBasis n (Fintype.card (Virtual N w))

def unpack : Space n N w ≃ Virtual N w × (Fin n × Bool) where
  toFun s := ((Fintype.equivFin _).symm s.2.2, s.1, s.2.1)
  invFun p := (p.2.1, p.2.2, Fintype.equivFin _ p.1)
  left_inv s := by simp
  right_inv p := by simp

def embed (fallback : Fin n) (f : Virtual N w → ℂ) : Space n N w → ℂ :=
  fun s => if s.1 = fallback ∧ s.2.1 = false then
    f ((Fintype.equivFin _).symm s.2.2) else 0

def workspaceGate (U : Matrix.unitaryGroup (Virtual N w) ℂ) :
    Matrix.unitaryGroup (Space n N w) ℂ :=
  relabel unpack.symm (controlled (fun _ : Fin n × Bool => U))

theorem workspaceGate_embed (U : Matrix.unitaryGroup (Virtual N w) ℂ)
    (fallback : Fin n) (f : Virtual N w → ℂ) :
    (workspaceGate (n := n) U : Matrix (Space n N w) (Space n N w) ℂ) *ᵥ embed fallback f =
      embed fallback ((U : Matrix (Virtual N w) (Virtual N w) ℂ) *ᵥ f) := by
  funext s
  obtain ⟨⟨v, i, b⟩, rfl⟩ := unpack.symm.surjective s
  change ((controlled (fun _ : Fin n × Bool => U)).val.submatrix unpack unpack *ᵥ
    embed fallback f) (unpack.symm (v, i, b)) = _
  rw [Matrix.submatrix_mulVec_equiv]
  simp only [Equiv.apply_symm_apply, Function.comp_apply]
  rw [controlled_mulVec]
  by_cases h : i = fallback ∧ b = false
  · simp [embed, unpack, h]
  · simp [embed, unpack, h, Matrix.mulVec, dotProduct]

def routedAddress (wire : Fin N → Fin n ⊕ Bool) (fallback : Fin n) (j : Fin N) : Fin n :=
  (wire j).elim id (fun _ => fallback)

def routePair (wire : Fin N → Fin n ⊕ Bool) (fallback : Fin n) :
    Equiv.Perm (Virtual N w × (Fin n × Bool)) where
  toFun p := (p.1, Equiv.swap fallback (routedAddress wire fallback p.1.1) p.2.1, p.2.2)
  invFun p := (p.1, Equiv.swap fallback (routedAddress wire fallback p.1.1) p.2.1, p.2.2)
  left_inv p := by simp
  right_inv p := by simp

def copyPair (wire : Fin N → Fin n ⊕ Bool) :
    Equiv.Perm (Virtual N w × (Fin n × Bool)) where
  toFun p := (Submission.Obl.Quartic__quantum_list_verification.flip (fun j => (wire j).elim (fun _ => p.2.2) id) p.1, p.2)
  invFun p := (Submission.Obl.Quartic__quantum_list_verification.flip (fun j => (wire j).elim (fun _ => p.2.2) id) p.1, p.2)
  left_inv p := by simp [Submission.Obl.Quartic__quantum_list_verification.flip_flip]
  right_inv p := by simp [Submission.Obl.Quartic__quantum_list_verification.flip_flip]

def route (wire : Fin N → Fin n ⊕ Bool) (fallback : Fin n) : Equiv.Perm (Space n N w) :=
  unpack.trans ((routePair wire fallback).trans unpack.symm)

def copy (wire : Fin N → Fin n ⊕ Bool) : Equiv.Perm (Space n N w) :=
  unpack.trans ((copyPair wire).trans unpack.symm)

/-- Load the selected bit, xor it into the virtual answer, and unload it. -/
def lookupCode (wire : Fin N → Fin n ⊕ Bool) (fallback : Fin n) :
    Code n (Fintype.card (Virtual N w)) :=
  .gate (permute (route wire fallback))
    (.query (.gate (permute (copy wire))
      (.query (.gate (permute (route wire fallback)) .nil))))

@[simp] theorem lookupCode_cost (wire : Fin N → Fin n ⊕ Bool) (fallback : Fin n) :
    (lookupCode (w := w) wire fallback).cost = 2 := rfl

theorem lookupCode_embed (wire : Fin N → Fin n ⊕ Bool) (fallback : Fin n)
    (x : Fin n → Bool) (f : Virtual N w → ℂ) :
    (lookupCode wire fallback).run x (embed fallback f) =
      embed fallback (oracle (fun j => (wire j).elim x id) *ᵥ f) := by
  funext s
  obtain ⟨⟨⟨j, b, z⟩, i, c⟩, rfl⟩ := unpack.symm.surjective s
  simp only [lookupCode, Code.run_gate, Code.run_query, Code.run_nil,
    permute_mulVec, Function.comp_apply, oracle_mulVec]
  simp only [route, copy, Equiv.symm_trans_apply, Equiv.trans_apply,
    unpack, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, routePair, copyPair, Submission.Obl.Quartic__quantum_list_verification.flip,
    routedAddress, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  cases hw : wire j with
  | inl a =>
    by_cases hi : i = fallback <;> cases c <;> cases b <;>
      simp [embed, unpack, hw, hi, routedAddress, oracle_mulVec, Submission.Obl.Quartic__quantum_list_verification.flip,
        Bool.xor_assoc, Equiv.swap_apply_left]
  | inr d =>
    by_cases hi : i = fallback <;> cases c <;> cases b <;> cases d <;>
      simp [embed, unpack, hw, hi, routedAddress, oracle_mulVec, Submission.Obl.Quartic__quantum_list_verification.flip,
        Bool.xor_assoc]

end Submission.Obl.Quartic__addressed_candidate_verification.WireSimulation
