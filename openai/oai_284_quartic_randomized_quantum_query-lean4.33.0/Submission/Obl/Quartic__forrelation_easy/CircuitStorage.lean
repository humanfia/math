import Submission.Obl.Quartic__forrelation_easy.CircuitWords

set_option autoImplicit false

namespace Submission.Obl.Quartic__forrelation_easy
namespace BooleanStorage

open Submission.Lib.BooleanCircuit
open Submission.Lib.BooleanCircuit.Network

variable {n m p w : ℕ}

/-- Run a network after another, retaining all the first network's outputs.
The second network can also read the original inputs. -/
def appendOutputs (C : Network n m) (D : Network (n + m) p) : Network n (m + p) :=
  (C.retain.comp D.retain).select
    (Fin.append (fun i => Fin.castAdd p (Fin.natAdd n i)) (Fin.natAdd (n + m)))

@[simp] theorem size_appendOutputs (C : Network n m) (D : Network (n + m) p) :
    (appendOutputs C D).size = C.size + D.size := by simp [appendOutputs]

theorem eval_appendOutputs (C : Network n m) (D : Network (n + m) p) (x : Fin n → Bool) :
    (appendOutputs C D).eval x =
      Fin.append (C.eval x) (D.eval (Fin.append x (C.eval x))) := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [appendOutputs]
  · intro j
    simp [appendOutputs]

/-- Change an output arity along an equality, without gates. -/
def castOutputs (C : Network n m) (h : m = p) : Network n p :=
  C.select (Fin.cast h.symm)

@[simp] theorem size_castOutputs (C : Network n m) (h : m = p) :
    (castOutputs C h).size = C.size := rfl

@[simp] theorem eval_castOutputs (C : Network n m) (h : m = p) (x : Fin n → Bool) (i : Fin p) :
    (castOutputs C h).eval x i = C.eval x (i.cast h.symm) := rfl

/-- Append one encoded word to the stored words. -/
def appendWord (C : Network n (m * w)) (D : Network (n + m * w) w) : Network n ((m + 1) * w) :=
  castOutputs (appendOutputs C D) (by rw [Nat.succ_mul])

@[simp] theorem size_appendWord (C : Network n (m * w)) (D : Network (n + m * w) w) :
    (appendWord C D).size = C.size + D.size := by simp [appendWord]

theorem eval_appendWord_old (C : Network n (m * w)) (D : Network (n + m * w) w)
    (x : Fin n → Bool) (i : Fin m) (b : Fin w) :
    (appendWord C D).eval x (finProdFinEquiv (i.castSucc, b)) =
      C.eval x (finProdFinEquiv (i, b)) := by
  simp only [appendWord, eval_castOutputs, eval_appendOutputs]
  have hidx : (finProdFinEquiv (i.castSucc, b)).cast
      (show (m + 1) * w = m * w + w by rw [Nat.succ_mul]) =
      Fin.castAdd w (finProdFinEquiv (i, b)) := Fin.ext rfl
  rw [hidx, Fin.append_left]

theorem eval_appendWord_last (C : Network n (m * w)) (D : Network (n + m * w) w)
    (x : Fin n → Bool) (b : Fin w) :
    (appendWord C D).eval x (finProdFinEquiv (Fin.last m, b)) =
      D.eval (Fin.append x (C.eval x)) b := by
  simp only [appendWord, eval_castOutputs, eval_appendOutputs]
  have hidx : (finProdFinEquiv (Fin.last m, b)).cast
      (show (m + 1) * w = m * w + w by rw [Nat.succ_mul]) =
      Fin.natAdd (m * w) b := by
    apply Fin.ext
    change b.val + w * m = m * w + b.val
    simp [Nat.mul_comm, Nat.add_comm]
  rw [hidx, Fin.append_right]

end BooleanStorage
end Submission.Obl.Quartic__forrelation_easy
