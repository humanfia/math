/-
Adapted from: here:o002
General binary circuits, exact semantics, and local transcript verification.
These proofs were written in this workspace for obligation o002.
-/

import Submission.Lib.BooleanCircuit.Transcript

set_option autoImplicit false

namespace Submission.Lib.BooleanCircuit

/-- A closed-data presentation of a binary circuit: both predecessors of gate
`i` precede wire `n+i`. -/
structure GateTable (n s : ℕ) where
  op : Fin s → Bool → Bool → Bool
  left : Fin s → Fin (n + s)
  right : Fin s → Fin (n + s)
  left_lt : ∀ i, (left i).val < n + i.val
  right_lt : ∀ i, (right i).val < n + i.val

namespace GateTable

variable {n s : ℕ}

/-- Drop the last gate and restrict all remaining predecessor indices. -/
def init (G : GateTable n (s + 1)) : GateTable n s where
  op := fun i => G.op i.castSucc
  left := fun i => (G.left i.castSucc).castLT (by
    have h := G.left_lt i.castSucc
    have hi := i.isLt
    simp only [Fin.val_castSucc] at h
    omega)
  right := fun i => (G.right i.castSucc).castLT (by
    have h := G.right_lt i.castSucc
    have hi := i.isLt
    simp only [Fin.val_castSucc] at h
    omega)
  left_lt := fun i => G.left_lt i.castSucc
  right_lt := fun i => G.right_lt i.castSucc

/-- Forward-only gate tables determine topologically ordered circuits. -/
def circuit : {s : ℕ} → GateTable n s → Circuit n s
  | 0, _ => .nil
  | s + 1, G => G.init.circuit.snoc (G.op (Fin.last s))
      ((G.left (Fin.last s)).castLT (by simpa using G.left_lt (Fin.last s)))
      ((G.right (Fin.last s)).castLT (by simpa using G.right_lt (Fin.last s)))

theorem instruction_circuit (G : GateTable n s) (i : Fin s) :
    G.circuit.instruction i = (G.op i, G.left i, G.right i) := by
  induction s with
  | zero => exact Fin.elim0 i
  | succ s ih =>
      refine Fin.lastCases ?_ ?_ i
      · simp only [circuit, Circuit.instruction, Fin.lastCases_last]
        congr 1
      · intro j
        simp only [circuit, Circuit.instruction, Fin.lastCases_castSucc, ih]
        congr 1

/-- Any evaluation satisfying the gate table is the unique circuit transcript. -/
theorem evaluation_eq (G : GateTable n s)
    (E : (Fin n → Bool) → Fin s → Bool)
    (he : ∀ x i, E x i = G.op i
      (Fin.append x (E x) (G.left i)) (Fin.append x (E x) (G.right i)))
    (x : Fin n → Bool) : E x = G.circuit.transcript x := by
  apply (G.circuit.equations_iff x (E x)).mp
  intro i
  simpa only [G.instruction_circuit, Prod.fst, Prod.snd] using he x i

/-- Generic compilation of an exact forward gate table into the frozen local
transcript interface. -/
theorem verifies_partial (G : GateTable n s) (domain answer : Fin (n + s))
    (E : (Fin n → Bool) → Fin s → Bool)
    (he : ∀ x i, E x i = G.op i
      (Fin.append x (E x) (G.left i)) (Fin.append x (E x) (G.right i)))
    (P : (Fin n → Bool) → Option Bool)
    (hp : ∀ x b, P x = some b ↔ Fin.append x (E x) domain = true ∧
      Fin.append x (E x) answer = b) :
    ∃ V : Fin (s + 2) → QueryComplexity.DecisionTree (n + s + 1),
      (∀ j, (V j).depth ≤ 3) ∧
      ∀ x y b, (P x = some b ∧ y = E x) ↔
        ∀ j, (V j).eval (Fin.append (Fin.append x y) (fun _ : Fin 1 => b)) = true := by
  refine ⟨G.circuit.checks domain answer, G.circuit.checks_depth domain answer, ?_⟩
  intro x y b
  rw [G.circuit.checks_iff, hp, G.evaluation_eq E he x, Circuit.append_transcript]
  tauto


/-- A full wire evaluation may be used directly; input wires need not be copied
into the certificate. -/
theorem verifies_values (G : GateTable n s) (domain answer : Fin (n + s))
    (e : (Fin n → Bool) → Fin (n + s) → Bool)
    (hi : ∀ x i, e x (Fin.castAdd s i) = x i)
    (he : ∀ x i, e x (Fin.natAdd n i) = G.op i (e x (G.left i)) (e x (G.right i)))
    (P : (Fin n → Bool) → Option Bool)
    (hp : ∀ x b, P x = some b ↔ e x domain = true ∧ e x answer = b) :
    ∃ (E : (Fin n → Bool) → Fin s → Bool)
      (V : Fin (s + 2) → QueryComplexity.DecisionTree (n + s + 1)),
      (∀ j, (V j).depth ≤ 3) ∧
      ∀ x y b, (P x = some b ∧ y = E x) ↔
        ∀ j, (V j).eval (Fin.append (Fin.append x y) (fun _ : Fin 1 => b)) = true := by
  let E : (Fin n → Bool) → Fin s → Bool := fun x i => e x (Fin.natAdd n i)
  have ha (x : Fin n → Bool) : Fin.append x (E x) = e x := by
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using (hi x j).symm
    · intro j
      simp [E]
  obtain ⟨V, hdepth, hverify⟩ := G.verifies_partial domain answer E
    (by intro x i; simpa only [ha] using he x i) P
    (by intro x b; simpa only [ha] using hp x b)
  exact ⟨E, V, hdepth, hverify⟩

end GateTable
end Submission.Lib.BooleanCircuit
