import Submission.Lib.CliffordGaussianLower.Taylor.Blend
import Submission.Lib.CliffordGaussianLower.Taylor.Domain

/-! # Evaluate a field and its angular derivative

Use a common sequence of powers of Z = 2z²−1 across all the rows of
the six fields. Their scalar coefficient vectors act on this sequence
by packed linear combinations. The remaining quartic is evaluated
by Horner's rule. -/

open Submission.Lib.CliffordPacked (Point)
open Submission.Lib.CliffordGaussianLower.Road (Grid)
open Submission.Lib.CliffordGaussianLower.Road.Poly
open Submission.Lib.CliffordPackedWindow
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGaussianLower.Taylor

def polySum (Z : M) : M → Coeff → Batch
  | _, [] => Batch.zero
  | a, i::p => (Batch.scaled 100000000 i a).add (polySum Z (a.mul Z) p)

variable {P : Point} {X Z : M} {x z : ℝ}

theorem polySum_has (hZ : Z.Has P z) {a : M} {v : ℝ} (ha : a.Has P v) (p : Coeff) :
    (polySum Z a p).Has P (v * eval z p / 100000000) := by
  induction p generalizing a v with
  | nil => simpa only [eval,mul_zero,zero_div,polySum] using Batch.zero_has P
  | cons i p ih =>
    have h := (Batch.scaled_has (show 0 < 100000000 by decide) i ha).add (ih (ha.mul hZ))
    rw [polySum,eval]
    convert h using 1
    push_cast
    ring

def sumAt (Z : M) (p : Coeff) := (polySum Z (nat 1) p).reduce

theorem sumAt_has (hZ : Z.Has P z) (p : Coeff) :
    (sumAt Z p).Has P (eval z p / 100000000) := by
  have h₁ : (nat 1).Has P 1 := by simpa using nat_has P 1
  simpa only [sumAt,one_mul] using (polySum_has hZ h₁ p).reduce

def coeffPair (Z : M) (p : Coeff) : Pair :=
  let s := (Pair.coord Z).v
  ⟨sumAt s p,((Pair.coord Z).d).mul (sumAt s (diff p))⟩

theorem coeffPair_has (hz : Z.Has P z) (p : Coeff) :
    (coeffPair Z p).Has P (fun y => eval (2*y^2-1) p / 100000000) z := by
  have ht := Pair.coord_has hz
  have h := ((eval_diff (2*z^2-1) p).comp z ht.2.2.hasDerivAt).div_const 100000000
  refine ⟨sumAt_has ht.1 p,?_,h.differentiableAt⟩
  change ((Pair.coord Z).d.mul (sumAt (Pair.coord Z).v (diff p))).Has P
    (deriv (fun t => ((fun y => eval y p) ∘ (fun y => 2*y^2-1)) t / 100000000) z)
  rw [h.deriv,mul_comm,mul_div_assoc]
  exact ht.2.1.mul (sumAt_has ht.1 _)

def column (g : Grid) (X Z : M) : Pair :=
  let f := coeffPair Z
  (f g.u).add (((f g.v).add (((f g.w).add (((f g.x).add
    ((f g.y).scale X)).scale X)).scale X)).scale X)

theorem column_has (g : Grid) (hX : X.Has P x) (hz : Z.Has P z) :
    (column g X Z).Has P (g.atZ x) z := by
  have h := coeffPair_has hz
  have hv := (h g.u).add (((h g.v).add (((h g.w).add (((h g.x).add
    ((h g.y).scale hX)).scale hX)).scale hX)).scale hX)
  dsimp only [column]
  convert hv using 1
  funext t
  unfold Road.Grid.atZ Road.Grid.val
  ring

end Submission.Lib.CliffordGaussianLower.Taylor
