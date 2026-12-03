import Submission.Obl.Quartic__addressed_comparisons.Statements
import Submission.Obl.Quartic__quantum_list_verification.Basic

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_comparisons
namespace InputLift

open QueryComplexity Matrix
open Submission.Obl.Quartic__quantum_list_verification

/-- Retain the simulated query index in the workspace; use the physical index as scratch. -/
def space (n N w : ℕ) : QBasis n (N * w) ≃ QBasis N w × Fin n where
  toFun z :=
    (((finProdFinEquiv.symm z.2.2).1, z.2.1, (finProdFinEquiv.symm z.2.2).2), z.1)
  invFun p := (p.2, p.1.2.1, finProdFinEquiv (p.1.1, p.1.2.2))
  left_inv z := by
    change (z.1, z.2.1, finProdFinEquiv (finProdFinEquiv.symm z.2.2)) = z
    rw [Equiv.apply_symm_apply]
  right_inv p := by simp

/-- Reversibly load a query address into the physical query index. -/
def routing {n N w : ℕ} (base : Fin n) (addr : Fin N → Fin n) :
    Equiv.Perm (QBasis N w × Fin n) where
  toFun p := (p.1, Equiv.swap base (addr p.1.1) p.2)
  invFun p := (p.1, Equiv.swap base (addr p.1.1) p.2)
  left_inv p := by simp
  right_inv p := by simp

def route {n N w : ℕ} (base : Fin n) (addr : Fin N → Fin n) :
    Matrix.unitaryGroup (QBasis n (N * w)) ℂ :=
  relabel (space n N w).symm (permute (routing (w := w) base addr))

def gate {n N w : ℕ} (U : Matrix.unitaryGroup (QBasis N w) ℂ) :
    Matrix.unitaryGroup (QBasis n (N * w)) ℂ :=
  relabel (space n N w).symm (controlled (fun _ : Fin n => U))

def anchored {n N w : ℕ} (base : Fin n) (f : QBasis N w → ℂ) :
    QBasis n (N * w) → ℂ :=
  fun z => f ((space n N w z).1) * if (space n N w z).2 = base then 1 else 0

def routed {n N w : ℕ} (addr : Fin N → Fin n) (f : QBasis N w → ℂ) :
    QBasis n (N * w) → ℂ :=
  fun z => f ((space n N w z).1) *
    if (space n N w z).2 = addr ((space n N w z).1.1) then 1 else 0

private theorem relabel_apply {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (U : Matrix.unitaryGroup α ℂ)
    (f : β → ℂ) (a : α) :
    ((relabel e U : Matrix β β ℂ) *ᵥ f) (e a) =
      ((U : Matrix α α ℂ) *ᵥ (fun a => f (e a))) a := by
  simpa [Function.comp_def] using relabel_mulVec e U (f ∘ e) (e a)

theorem gate_anchored {n N w : ℕ} (base : Fin n)
    (U : Matrix.unitaryGroup (QBasis N w) ℂ) (f : QBasis N w → ℂ) :
    (gate (n := n) U : Matrix _ _ ℂ) *ᵥ anchored base f =
      anchored base ((U : Matrix (QBasis N w) (QBasis N w) ℂ) *ᵥ f) := by
  ext z
  obtain ⟨⟨s, a⟩, rfl⟩ := (space n N w).symm.surjective z
  rw [gate, relabel_apply, controlled_mulVec]
  by_cases ha : a = base <;> simp [anchored, ha, Matrix.mulVec, dotProduct]

theorem route_anchored {n N w : ℕ} (base : Fin n) (addr : Fin N → Fin n)
    (f : QBasis N w → ℂ) :
    (route (w := w) base addr : Matrix _ _ ℂ) *ᵥ anchored base f = routed addr f := by
  ext z
  obtain ⟨⟨s, a⟩, rfl⟩ := (space n N w).symm.surjective z
  rw [route, relabel_apply, permute_mulVec]
  simp [routing, anchored, routed, Equiv.swap_apply_eq_iff]

theorem route_routed {n N w : ℕ} (base : Fin n) (addr : Fin N → Fin n)
    (f : QBasis N w → ℂ) :
    (route (w := w) base addr : Matrix _ _ ℂ) *ᵥ routed addr f = anchored base f := by
  ext z
  obtain ⟨⟨s, a⟩, rfl⟩ := (space n N w).symm.surjective z
  rw [route, relabel_apply, permute_mulVec]
  simp [routing, anchored, routed, Equiv.swap_apply_eq_iff]

theorem space_flip {n N w : ℕ} (x : Fin n → Bool) (z : QBasis n (N * w)) :
    space n N w (Submission.Obl.Quartic__quantum_list_verification.flip x z) =
      (((space n N w z).1.1,
        xor (space n N w z).1.2.1 (x (space n N w z).2),
        (space n N w z).1.2.2), (space n N w z).2) := rfl

theorem oracle_routed {n N w : ℕ} (addr : Fin N → Fin n)
    (x : Fin n → Bool) (f : QBasis N w → ℂ) :
    oracle x *ᵥ routed (w := w) addr f =
      routed addr (oracle (fun i => x (addr i)) *ᵥ f) := by
  ext z
  obtain ⟨⟨s, a⟩, rfl⟩ := (space n N w).symm.surjective z
  simp only [oracle_mulVec, routed, space_flip, Equiv.apply_symm_apply]
  by_cases ha : a = addr s.1
  · subst a
    simp [Submission.Obl.Quartic__quantum_list_verification.flip]
  · simp [ha]

/-- Exact one-query routing of each simulated bit query. -/
def algorithm {n N w q : ℕ} (A : QuantumAlgorithm N w q)
    (base : Fin n) (addr : Fin N → Fin n) : QuantumAlgorithm n (N * w) q where
  U := fun k => match k with
    | 0 => route base addr * gate (A.U 0)
    | k + 1 => route base addr * gate (A.U (k + 1)) * route base addr
  init := (space n N w).symm (A.init, base)
  accept := fun z => A.accept ((space n N w z).1)

theorem initial_anchored {n N w : ℕ} (base : Fin n) (s : QBasis N w) :
    (Pi.single ((space n N w).symm (s, base)) 1 : QBasis n (N * w) → ℂ) =
      anchored base (Pi.single s 1) := by
  ext z
  obtain ⟨⟨u, a⟩, rfl⟩ := (space n N w).symm.surjective z
  by_cases hu : u = s <;> by_cases ha : a = base <;>
    simp [anchored, Pi.single_apply, (space n N w).symm.injective.eq_iff,
      hu, ha, eq_comm] <;> aesop

theorem stateAfter {n N w q : ℕ} (A : QuantumAlgorithm N w q)
    (base : Fin n) (addr : Fin N → Fin n) (x : Fin n → Bool) (k : ℕ) :
    (algorithm A base addr).stateAfter x k =
      routed addr (A.stateAfter (fun i => x (addr i)) k) := by
  induction k with
  | zero =>
    change (((route (w := w) base addr).val * (gate (n := n) (A.U 0)).val) *ᵥ
      Pi.single ((space n N w).symm (A.init, base)) 1) = _
    rw [← Matrix.mulVec_mulVec, initial_anchored, gate_anchored, route_anchored]
    rfl
  | succ k ih =>
    change (((route (w := w) base addr).val * (gate (n := n) (A.U (k + 1))).val *
      (route (w := w) base addr).val) *ᵥ
      (oracle x *ᵥ (algorithm A base addr).stateAfter x k)) = _
    rw [ih, oracle_routed]
    simp only [← Matrix.mulVec_mulVec]
    rw [route_routed, gate_anchored, route_anchored]
    rfl

theorem acceptProb {n N w q : ℕ} (A : QuantumAlgorithm N w q)
    (base : Fin n) (addr : Fin N → Fin n) (x : Fin n → Bool) :
    (algorithm A base addr).acceptProb x = A.acceptProb (fun i => x (addr i)) := by
  have hf : (algorithm A base addr).finalState x =
      routed addr (A.finalState (fun i => x (addr i))) := stateAfter A base addr x q
  unfold QuantumAlgorithm.acceptProb
  rw [hf]
  calc
    _ = ∑ p : QBasis N w × Fin n, if A.accept p.1 then
        if p.2 = addr p.1.1 then Complex.normSq (A.finalState (fun i => x (addr i)) p.1)
          else 0 else 0 := by
      apply Fintype.sum_equiv (space n N w)
      intro z
      by_cases ha : (space n N w z).2 = addr (space n N w z).1.1 <;>
        simp [algorithm, routed, ha]
    _ = _ := by rw [Fintype.sum_prod_type]; simp

end InputLift

/-- Arbitrary input-bit views can be routed exactly at no extra query cost. -/
theorem subinput_lift_from_library : LiftStatement := by
  intro n N w q J _ A addr hn _hN
  let base : Fin n := ⟨0, by omega⟩
  refine ⟨N * w, fun j => InputLift.algorithm A base (addr j), ?_, ?_⟩
  · intro j x
    exact InputLift.acceptProb A base (addr j) x
  · intro j x
    exact Submission.Obl.Quartic__quantum_list_verification.finalState_normSq _ _

end Submission.Obl.Quartic__addressed_comparisons
