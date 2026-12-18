import Submission.Obl.Clifford__trialRealBound.Weight
import Submission.Obl.Clifford__trialGrowth.Clip

/-!
# Construct rectangle masks by doubling
An angular step in the encoded polynomial takes 701384 bits. Avoid dividing
by the corresponding geometric-series denominator and multiplying the
quotient by the entire radial mask. Each doubling needs just a shift and
an addition, and the original formula handles the single copy at depth zero.
-/

set_option autoImplicit false
open Submission.Obl.Clifford__trialGrowth
namespace Submission.Obl.Clifford__trialRealBound.Masks
open Tensor Pack

def repeatBits (b a : ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then a else a * rep b n
  | k+1, n =>
    let m := n / 2
    let z := repeatBits b a k m
    let t := z + (z <<< (b*m))
    if n%2 = 0 then t else a + (t <<< b)

theorem repeatBits_eq {b : ℕ} (hb : 0 < b) (a k n : ℕ) :
    repeatBits b a k n = a * rep b n := by
  rw [← pack_const hb]
  induction k generalizing n with
  | zero =>
    rw [repeatBits]
    split
    · subst n
      simp [pack]
    · exact (pack_const hb n a).symm
  | succ k ih =>
    have hd (m : ℕ) : pack b (m+m) (fun _ => a) =
        pack b m (fun _ => a) + (pack b m (fun _ => a) <<< (b*m)) := by
      rw [Weight.pack_append, Nat.shiftLeft_eq, mul_comm (2^(b*m))]
    rw [repeatBits, ih]
    split
    · conv_rhs => rw [show n = n/2 + n/2 by omega, hd]
    · conv_rhs => rw [show n = n/2 + n/2 + 1 by omega, pack_succ, hd]
      rw [Nat.shiftLeft_eq, mul_comm _ (2^b)]

variable (r : Grid)

def rectangle :=
  repeatBits (r.radix*r.width) (rep r.radix (2*r.m+1)) 7 (2*r.n+1)

theorem rectangle_eq : rectangle r = r.block := by
  rw [rectangle, repeatBits_eq (by unfold Grid.radix Grid.width; positivity)]
  rfl

def crop (v : ℕ) : ℤ :=
  let t := rectangle r
  ((v &&& ((t <<< (r.k+1)) - t) : ℕ) : ℤ) - (↑(t <<< r.k) : ℤ)

theorem crop_eq (v : ℕ) : crop r v = r.input v := by
  simp only [crop, rectangle_eq, Grid.block, Grid.input, Tensor.read, Tensor.mask, Tensor.bias, Nat.shiftLeft_eq,
    bit_eq, Nat.sub_mul, one_mul]
  rw [mul_comm _ (2^(r.k+1)), mul_comm _ (2^r.k)]

def roundProduct (z : ℤ) := crop r (r.rounded z)

theorem roundProduct_eq (z : ℤ) : roundProduct r z = r.result z :=
  crop_eq r _

end Submission.Obl.Clifford__trialRealBound.Masks
