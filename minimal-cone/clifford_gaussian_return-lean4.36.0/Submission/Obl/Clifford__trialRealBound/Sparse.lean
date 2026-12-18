import Submission.Obl.Clifford__trialRealBound.Packed

/-! # Rounding a product with zero low digits

Do the left and right shifts algebraically before evaluating the integer test.
If a product starts at slot m, the rounding bias in the first m slots disappears
without a carry. The only division that remains is by a power of two determined
by the distance from slot m to the center, and by the fractional precision.
-/

set_option autoImplicit false
open Submission.Obl.Clifford__trialGrowth
namespace Submission.Obl.Clifford__trialRealBound.Packed
open Rounded Tensor Pack Compute Series

structure Sparse where
  skip : ℕ
  core : ℤ

namespace Sparse

def val (u : Sparse) := slide (g.radix*u.skip) u.core

def biasDigit := bit (g.b+1) + g.size*g.unit + g.unit/2

def short (u : Sparse) :=
  (u.core + (biasDigit * rep g.radix (g.len-u.skip) : ℕ)).toNat >>>
    (g.p + g.radix*(g.center-u.skip))

def rounded (u : Sparse) := Masks.crop g u.short

def error (u : Sparse) : ℕ :=
  let w := slide (g.p + g.radix*g.center) u.rounded
  if u.val = w then 0 else magnitude g.b g.len (u.val-w)

theorem chop (v : ℤ) {m d : ℕ} (hd : d < m) :
    ((d : ℤ) + (m : ℤ)*v).toNat / m = v.toNat := by
  by_cases h : 0 ≤ v
  · rw [Int.toNat_add (by positivity) (by positivity),
      Int.toNat_mul (by positivity) h, Int.toNat_natCast, Int.toNat_natCast,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd, zero_add]
  · have he := mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) (Int.natCast_nonneg m)
    rw [mul_neg_one] at he
    rw [Int.toNat_of_nonpos (by omega), Nat.zero_div, Int.toNat_of_nonpos (by omega)]

theorem chopSlots (v : ℤ) {m n d b : ℕ} (hb : 0 < b) (hd : d < 2^b) (hm : m ≤ n) :
    (slide (b*m) v + (d * rep b n : ℕ)).toNat >>> (b*m) =
      (v + (d * rep b (n-m) : ℕ)).toNat := by
  have h₁ : d * rep b n = d * rep b m + 2^(b*m)*(d * rep b (n-m)) := by
    simp only [←pack_const hb]
    conv_lhs => rw [←Nat.add_sub_of_le hm, Weight.pack_append]
  have h₂ : d * rep b m < 2^(b*m) := by
    rw [pow_mul, ←pack_const hb]
    exact pack_lt b m _ fun _ _ => hd
  rw [h₁, Nat.shiftRight_eq_div_pow]
  have he : slide (b*m) v + (↑(d*rep b m + 2^(b*m)*(d * rep b (n-m)) : ℕ) : ℤ) =
      ↑(d*rep b m : ℕ) + (↑(2^(b*m) : ℕ) : ℤ)*(v + (d * rep b (n-m) : ℕ)) := by
    rw [slide_eq]
    push_cast
    ring
  rw [he, chop _ h₂]

theorem rounded_eq (u : Sparse) (h : u.skip ≤ g.center) :
    u.rounded = Masks.roundProduct g u.val := by
  have hc : u.skip ≤ g.len := le_trans h (by decide)
  have eqn : g.p+g.radix*g.center =
      g.radix*u.skip + (g.p+g.radix*(g.center-u.skip)) := by
    rw [add_left_comm, ← Nat.mul_add, Nat.add_sub_of_le h]
  unfold rounded Masks.roundProduct Grid.rounded
  congr 1
  rw [eqn, Nat.shiftRight_add]
  exact (congrArg (· >>> (g.p + g.radix*(g.center-u.skip)))
    (chopSlots u.core (by decide : 0 < g.radix)
      (by decide +kernel : biasDigit < 2^g.radix) hc)).symm

theorem error_eq (u : Sparse) (h : u.skip ≤ g.center) :
    u.error = loss u.val := by
  rw [error, rounded_eq u h, loss]

end Sparse

theorem Is.sparse {x y : Op} {v w : ℤ} {a b e f i j k : ℕ} {u : Sparse}
    (h : Is x v a e) (l : Is y w b f)
    (hv : g.mass v = i) (hw : g.mass w = j) (hz : u.val = v*w)
    (hc : u.error = k) (hm : u.skip ≤ g.center) (ha : g.accepts a b) :
    Is (x*y) u.rounded g.size ((k+i*f+e*(j+f))/g.unit + 1) := by
  rw [Sparse.rounded_eq u hm]
  rw [Sparse.error_eq u hm] at hc
  exact h.mul l hv hw hz hc ha

def viaOffset (z : ℤ) (m : ℕ) (w : ℤ) : Sparse := ⟨m,z*w⟩

theorem viaOffset_eq (z : ℤ) (m : ℕ) (w : ℤ) :
    (viaOffset z m w).val = init z m * w := byOffset_eq z m w

theorem viaOffset_right (z : ℤ) (m : ℕ) (w : ℤ) :
    (viaOffset z m w).val = w * init z m := byOffset_right z m w

def viaAxis (m : ℕ) (w : ℤ) : Sparse :=
  ⟨g.center-m, slide (g.radix*m + 247) w + slide 246 w + slide (g.radix*(2*m) + 246) w⟩

theorem viaAxis_eq (m : ℕ) (w : ℤ) (hm : m ≤ g.center) :
    (viaAxis m w).val = axis m * w := by
  rw [← byAxis_eq]
  have e : g.radix*(g.center-m) + g.radix*m = g.radix*g.center := by
    rw [←Nat.mul_add, Nat.sub_add_cancel hm]
  have e' : g.radix*(g.center-m) + g.radix*(2*m) = g.radix*(g.center+m) := by
    rw [two_mul, Nat.mul_add, ←add_assoc, e, ←Nat.mul_add]
  simp only [Sparse.val, viaAxis, byAxis, slide_eq, mul_add (_ : ℤ), ←mul_assoc (_ : ℤ), ←pow_add]
  rw [←add_assoc _ _ 247, ←add_assoc _ _ 246, e, e']

theorem viaAxis_scale (k : ℤ) (m : ℕ) (w : ℤ) (hm : m ≤ g.center) :
    (viaAxis m (k*w)).val = k * axis m * w := by
  rw [viaAxis_eq _ _ hm, mul_left_comm, mul_assoc]

theorem viaAxis_right (m : ℕ) (w : ℤ) (hm : m ≤ g.center) :
    (viaAxis m w).val = w * axis m := by
  rw [viaAxis_eq _ _ hm, mul_comm]

end Submission.Obl.Clifford__trialRealBound.Packed
