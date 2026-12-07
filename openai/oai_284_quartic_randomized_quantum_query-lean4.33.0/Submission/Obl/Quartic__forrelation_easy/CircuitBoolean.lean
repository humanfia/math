import Submission.Lib.BooleanCircuit

set_option autoImplicit false

namespace Submission.Obl.Quartic__forrelation_easy

open Submission.Lib.BooleanCircuit
namespace Network

open Submission.Lib.BooleanCircuit.Network

variable {n m : ℕ}

@[simp] theorem append_castSucc {α : Type*} (x : Fin n → α) (y : Fin 1 → α) (i : Fin n) :
    Fin.append x y i.castSucc = x i := Fin.append_left x y i

@[simp] theorem append_last {α : Type*} (x : Fin n → α) (y : Fin 1 → α) :
    Fin.append x y (Fin.last n) = y 0 := Fin.append_right x y 0

/-- Append one gate to a network, retaining all its preceding outputs. -/
def extend (C : Network n m) (op : Bool → Bool → Bool) (i j : Fin (n + m)) :
    Network n (m + 1) :=
  (C.retain.comp (binary op i j).retain).select
    (Fin.snoc (fun h => (Fin.natAdd n h).castSucc) (Fin.last (n + m)))

@[simp] theorem size_extend (C : Network n m) (op : Bool → Bool → Bool)
    (i j : Fin (n + m)) : (extend C op i j).size = C.size + 1 := by simp [extend]

@[simp] theorem eval_extend (C : Network n m) (op : Bool → Bool → Bool)
    (i j : Fin (n + m)) (x : Fin n → Bool) :
    (extend C op i j).eval x = Fin.snoc (C.eval x)
      (op (Fin.append x (C.eval x) i) (Fin.append x (C.eval x) j)) := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · simp only [extend, eval_select, eval_comp, eval_retain, Function.comp_apply,
      Fin.snoc_last, append_last, eval_binary]
  · intro h
    simp only [extend, eval_select, eval_comp, eval_retain, Function.comp_apply,
      Fin.snoc_castSucc, append_castSucc, Fin.append_right]

/-- Every Boolean function of three bits has a circuit with five binary gates. -/
def ternary (f : Bool → Bool → Bool → Bool) (i j k : Fin n) : Network n 1 :=
  let C₀ := (binary (f false) j k).pair (binary (f true) j k)
  let C₁ := extend C₀ Bool.xor (Fin.natAdd n (Fin.castAdd 1 (0 : Fin 1)))
    (Fin.natAdd n (Fin.natAdd 1 (0 : Fin 1)))
  let C₂ := extend C₁ Bool.and (Fin.castAdd 3 i) (Fin.natAdd n (Fin.last 2))
  let C₃ := extend C₂ Bool.xor
    (Fin.natAdd n (Fin.castAdd 1 (0 : Fin 1)).castSucc.castSucc)
    (Fin.natAdd n (Fin.last 3))
  C₃.select (fun _ => Fin.last 4)

@[simp] theorem size_ternary (f : Bool → Bool → Bool → Bool) (i j k : Fin n) :
    (ternary f i j k).size = 5 := by simp [ternary]

@[simp] theorem eval_ternary (f : Bool → Bool → Bool → Bool) (i j k : Fin n)
    (x : Fin n → Bool) (h : Fin 1) : (ternary f i j k).eval x h = f (x i) (x j) (x k) := by
  simp only [ternary, eval_select, eval_extend, Function.comp_apply,
    Fin.append_left, Fin.append_right, Fin.snoc_last, Fin.snoc_castSucc,
    eval_pair, eval_binary]
  cases x i <;> cases f false (x j) (x k) <;> cases f true (x j) (x k) <;> rfl

/-- All prescribed constant output bits can share one false gate and one true gate. -/
def constants (i : Fin n) (v : Fin m → Bool) : Network n m :=
  ((binary (fun _ _ => false) i i).pair (binary (fun _ _ => true) i i)).select
    (fun h => if v h then Fin.natAdd 1 (0 : Fin 1) else Fin.castAdd 1 (0 : Fin 1))

@[simp] theorem size_constants (i : Fin n) (v : Fin m → Bool) :
    (constants i v).size = 2 := by simp [constants]

@[simp] theorem eval_constants (i : Fin n) (v : Fin m → Bool) (x : Fin n → Bool) :
    (constants i v).eval x = v := by
  ext h
  cases hv : v h <;>
    simp only [constants, eval_select, eval_pair, Function.comp_apply, hv,
      Bool.false_eq_true, if_false, if_true, Fin.append_left, Fin.append_right, eval_binary]

end Network
end Submission.Obl.Quartic__forrelation_easy
