/-
Adapted from: here:o002
General binary circuits, exact semantics, and local transcript verification.
These proofs were written in this workspace for obligation o002.
-/

import Submission.Lib.BooleanCircuit.Basic

set_option autoImplicit false

namespace Submission.Lib.BooleanCircuit
namespace Circuit

variable {n n' s t : ℕ}

/-- Retarget input wires while retaining the indices of internal gates. -/
def liftMap (f : Fin n → Fin n') (s : ℕ) : Fin (n + s) → Fin (n' + s) :=
  Fin.addCases (fun i => Fin.castAdd s (f i)) (Fin.natAdd n')

@[simp] theorem liftMap_input (f : Fin n → Fin n') (s : ℕ) (i : Fin n) :
    liftMap f s (Fin.castAdd s i) = Fin.castAdd s (f i) := by simp [liftMap]

@[simp] theorem liftMap_gate (f : Fin n → Fin n') (s : ℕ) (i : Fin s) :
    liftMap f s (Fin.natAdd n i) = Fin.natAdd n' i := by simp [liftMap]

@[simp] theorem liftMap_castSucc (f : Fin n → Fin n') (s : ℕ) (i : Fin (n + s)) :
    liftMap f (s + 1) i.castSucc = (liftMap f s i).castSucc := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    change liftMap f (s + 1) (Fin.castAdd (s + 1) j) = _
    simp only [liftMap_input]
    rfl
  · intro j
    change liftMap f (s + 1) (Fin.natAdd n j.castSucc) = _
    simp only [liftMap_gate]
    rfl

@[simp] theorem liftMap_last (f : Fin n → Fin n') (s : ℕ) :
    liftMap f (s + 1) (Fin.last (n + s)) = Fin.last (n' + s) := by
  change liftMap f (s + 1) (Fin.natAdd n (Fin.last s)) = _
  rw [liftMap_gate]
  rfl

/-- Replace every circuit input by another input wire. -/
def relabel (f : Fin n → Fin n') : {s : ℕ} → Circuit n s → Circuit n' s
  | 0, .nil => .nil
  | _ + 1, .snoc C op i j => (C.relabel f).snoc op (liftMap f _ i) (liftMap f _ j)

theorem values_relabel (C : Circuit n s) (f : Fin n → Fin n') (x : Fin n' → Bool)
    (i : Fin (n + s)) :
    (C.relabel f).values x (liftMap f s i) = C.values (x ∘ f) i := by
  induction C with
  | nil =>
      change x (liftMap f 0 (Fin.castAdd 0 i)) = x (f i)
      rw [liftMap_input]
      rfl
  | @snoc s C op a b ih =>
      refine Fin.lastCases ?_ ?_ i
      · simp [relabel, ih]
      · intro j
        simp [relabel, ih]

@[simp] theorem transcript_relabel (C : Circuit n s) (f : Fin n → Fin n')
    (x : Fin n' → Bool) : (C.relabel f).transcript x = C.transcript (x ∘ f) := by
  ext i
  simpa [transcript] using values_relabel C f x (Fin.natAdd n i)

/-- Append a circuit whose inputs are the complete wire set of the first one. -/
def concat (C : Circuit n s) : {t : ℕ} → Circuit (n + s) t → Circuit n (s + t)
  | 0, .nil => C
  | t + 1, .snoc D op i j =>
      (C.concat D).snoc op (i.cast (Nat.add_assoc n s t)) (j.cast (Nat.add_assoc n s t))

theorem values_concat (C : Circuit n s) (D : Circuit (n + s) t) (x : Fin n → Bool)
    (i : Fin ((n + s) + t)) :
    (C.concat D).values x (i.cast (Nat.add_assoc n s t)) = D.values (C.values x) i := by
  induction D with
  | nil => rfl
  | @snoc t D op a b ih =>
      refine Fin.lastCases ?_ ?_ i
      · have hlast : (Fin.last (n + s + t)).cast (Nat.add_assoc n s (t + 1)) =
            Fin.last (n + (s + t)) := Fin.ext (Nat.add_assoc n s t)
        change ((C.concat D).snoc op (a.cast (Nat.add_assoc n s t))
          (b.cast (Nat.add_assoc n s t))).values x
            ((Fin.last (n + s + t)).cast (Nat.add_assoc n s (t + 1))) = _
        rw [hlast]
        calc
          _ = op ((C.concat D).values x (a.cast (Nat.add_assoc n s t)))
              ((C.concat D).values x (b.cast (Nat.add_assoc n s t))) :=
            values_snoc_last _ _ _ _ _
          _ = _ := by
            rw [ih a, ih b]
            exact (values_snoc_last D op a b (C.values x)).symm
      · intro j
        simpa [concat] using ih j

end Circuit

/-- A circuit with a specified finite list of output wires. -/
structure Network (n m : ℕ) where
  size : ℕ
  circuit : Circuit n size
  output : Fin m → Fin (n + size)

namespace Network

variable {n m p : ℕ}

def eval (C : Network n m) (x : Fin n → Bool) : Fin m → Bool :=
  C.circuit.values x ∘ C.output

/-- Input and output rewiring incurs no gates. -/
def wire (f : Fin m → Fin n) : Network n m := ⟨0, .nil, f⟩

@[simp] theorem eval_wire (f : Fin m → Fin n) (x : Fin n → Bool) :
    (wire f).eval x = x ∘ f := rfl

/-- A single binary gate. -/
def binary (op : Bool → Bool → Bool) (i j : Fin n) : Network n 1 :=
  ⟨1, (.nil : Circuit n 0).snoc op i j, fun _ => Fin.last n⟩

@[simp] theorem size_wire (f : Fin m → Fin n) : (wire f).size = 0 := rfl
@[simp] theorem size_binary (op : Bool → Bool → Bool) (i j : Fin n) :
    (binary op i j).size = 1 := rfl

@[simp] theorem eval_binary (op : Bool → Bool → Bool) (i j : Fin n)
    (x : Fin n → Bool) (k : Fin 1) : (binary op i j).eval x k = op (x i) (x j) := by
  exact Circuit.values_snoc_last _ _ _ _ _

/-- Sequential composition, with the first circuit's output wired into the second. -/
def comp (C : Network n m) (D : Network m p) : Network n p where
  size := C.size + D.size
  circuit := C.circuit.concat (D.circuit.relabel C.output)
  output := fun i => (Circuit.liftMap C.output D.size (D.output i)).cast
    (Nat.add_assoc n C.size D.size)

@[simp] theorem size_comp (C : Network n m) (D : Network m p) :
    (C.comp D).size = C.size + D.size := rfl

@[simp] theorem eval_comp (C : Network n m) (D : Network m p) (x : Fin n → Bool) :
    (C.comp D).eval x = D.eval (C.eval x) := by
  ext i
  simp only [comp, eval, Function.comp_apply, Circuit.values_concat, Circuit.values_relabel]

/-- Keep the original inputs as well as a network's outputs. -/
def retain (C : Network n m) : Network n (n + m) where
  size := C.size
  circuit := C.circuit
  output := Fin.append (Fin.castAdd C.size) C.output

@[simp] theorem size_retain (C : Network n m) : C.retain.size = C.size := rfl

@[simp] theorem eval_retain (C : Network n m) (x : Fin n → Bool) :
    C.retain.eval x = Fin.append x (C.eval x) := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [retain, eval]
  · intro j
    simp [retain, eval]

/-- Change the order or multiplicity of the output wires. -/
def select (C : Network n m) (f : Fin p → Fin m) : Network n p :=
  ⟨C.size, C.circuit, C.output ∘ f⟩

@[simp] theorem size_select (C : Network n m) (f : Fin p → Fin m) :
    (C.select f).size = C.size := rfl

@[simp] theorem eval_select (C : Network n m) (f : Fin p → Fin m) (x : Fin n → Bool) :
    (C.select f).eval x = C.eval x ∘ f := rfl

/-- Rewire inputs without changing the number of gates. -/
def rewire {n' : ℕ} (C : Network n m) (f : Fin n → Fin n') : Network n' m :=
  (wire f).comp C

@[simp] theorem size_rewire {n' : ℕ} (C : Network n m) (f : Fin n → Fin n') :
    (C.rewire f).size = C.size := Nat.zero_add _

@[simp] theorem eval_rewire {n' : ℕ} (C : Network n m) (f : Fin n → Fin n')
    (x : Fin n' → Bool) : (C.rewire f).eval x = C.eval (x ∘ f) := by simp [rewire]

/-- Run two networks on the same input and concatenate their outputs. -/
def pair (C : Network n m) (D : Network n p) : Network n (m + p) :=
  (C.retain.comp ((D.rewire (Fin.castAdd m)).retain)).select
    (Fin.append (fun i => Fin.castAdd p (Fin.natAdd n i)) (Fin.natAdd (n + m)))

@[simp] theorem size_pair (C : Network n m) (D : Network n p) :
    (C.pair D).size = C.size + D.size := by simp [pair]

@[simp] theorem eval_pair (C : Network n m) (D : Network n p) (x : Fin n → Bool) :
    (C.pair D).eval x = Fin.append (C.eval x) (D.eval x) := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [pair]
  · intro j
    have hx : Fin.append x (C.eval x) ∘ Fin.castAdd m = x := by
      ext k
      simp
    simp [pair, hx]

end Network
end Submission.Lib.BooleanCircuit
