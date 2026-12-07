import Submission.Obl.Quartic__forrelation_easy.CircuitBoolean

set_option autoImplicit false

namespace Submission.Obl.Quartic__forrelation_easy
namespace BooleanVectors

open Submission.Lib.BooleanCircuit
open Submission.Lib.BooleanCircuit.Network
open Submission.Obl.Quartic__forrelation_easy.Network

variable {n m : ℕ}

/-- Run a finite family of one-output circuits with shared inputs. -/
def tabulate : {m : ℕ} → (Fin m → Network n 1) → Network n m
  | 0, _ => wire Fin.elim0
  | m + 1, C => (tabulate (fun i => C i.castSucc)).pair (C (Fin.last m))

@[simp] theorem size_tabulate (C : Fin m → Network n 1) :
    (tabulate C).size = ∑ i, (C i).size := by
  induction m with
  | zero => simp [tabulate]
  | succ m ih => simp [tabulate, ih, Fin.sum_univ_castSucc]

@[simp] theorem eval_tabulate (C : Fin m → Network n 1) (x : Fin n → Bool) (i : Fin m) :
    (tabulate C).eval x i = (C i).eval x 0 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      refine Fin.lastCases ?_ ?_ i
      · simp only [tabulate, eval_pair, append_last]
      · intro j
        simp only [tabulate, eval_pair, append_castSucc, ih]

/-- Apply independent unary gates to a vector of selected wires. -/
def unary (f : Bool → Bool) (a : Fin m → Fin n) : Network n m :=
  tabulate (fun i => binary (fun x _ => f x) (a i) (a i))

@[simp] theorem size_unary (f : Bool → Bool) (a : Fin m → Fin n) :
    (unary f a).size = m := by simp [unary]

@[simp] theorem eval_unary (f : Bool → Bool) (a : Fin m → Fin n) (x : Fin n → Bool) :
    (unary f a).eval x = fun i => f (x (a i)) := by
  ext i
  simp [unary]

/-- Apply independent binary gates to two vectors of selected wires. -/
def binaryVec (f : Bool → Bool → Bool) (a b : Fin m → Fin n) : Network n m :=
  tabulate (fun i => binary f (a i) (b i))

@[simp] theorem size_binaryVec (f : Bool → Bool → Bool) (a b : Fin m → Fin n) :
    (binaryVec f a b).size = m := by simp [binaryVec]

@[simp] theorem eval_binaryVec (f : Bool → Bool → Bool) (a b : Fin m → Fin n)
    (x : Fin n → Bool) : (binaryVec f a b).eval x = fun i => f (x (a i)) (x (b i)) := by
  ext i
  simp [binaryVec]

/-- A conditional choice between two words uses five binary gates per bit. -/
def mux (c : Fin n) (a b : Fin m → Fin n) : Network n m :=
  tabulate (fun i => ternary (fun p x y => if p then x else y) c (a i) (b i))

@[simp] theorem size_mux (c : Fin n) (a b : Fin m → Fin n) :
    (mux c a b).size = 5 * m := by simp [mux, Nat.mul_comm]

@[simp] theorem eval_mux (c : Fin n) (a b : Fin m → Fin n) (x : Fin n → Bool) :
    (mux c a b).eval x = fun i => if x c then x (a i) else x (b i) := by
  ext i
  simp [mux]

end BooleanVectors
end Submission.Obl.Quartic__forrelation_easy
