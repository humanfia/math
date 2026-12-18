import Submission.Obl.Clifford__trialRealBound.Packed

/-!
# Check a rounded product without dividing by the centering scale

For each dense product we supply symmetric coefficient rows for its rounded
value. The location of each surviving bit in the raw product is known.
Move the rectangle mask and the candidate back to those locations by left
shifts, check equality, and measure the discarded part on the full grid.
-/

set_option autoImplicit false
open Submission.Obl.Clifford__trialGrowth
namespace Submission.Obl.Clifford__trialRealBound.Packed
open Rounded Tensor Pack Compute

theorem aligned_mask (x y n : ℕ) :
    x &&& (y <<< n) = ((x >>> n &&& y) <<< n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i ≥ n
  · simp [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      hi, Nat.add_sub_of_le hi]
  · simp [Nat.testBit_and, Nat.testBit_shiftLeft, hi]

def atScale (r : Grid) (z : ℤ) : ℤ :=
  let t := Masks.rectangle r
  let n := r.p+r.radix*r.center
  let d := bit (r.b+1) + r.size*r.unit + r.unit/2
  let x := (z + ((d*r.units : ℕ) : ℤ)).toNat
  ((x &&& (((t <<< (r.k+1))-t) <<< n) : ℕ) : ℤ) - (↑((t <<< r.k) <<< n) : ℤ)

theorem atScale_eq (r : Grid) (z : ℤ) :
    atScale r z = Series.slide (r.p+r.radix*r.center) (r.result z) := by
  rw [← Masks.roundProduct_eq, Masks.roundProduct, Grid.rounded, Masks.crop, atScale]
  rw [aligned_mask, Series.slide_eq]
  simp only [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

def productLoss (r : Grid) (z u : ℤ) : Option ℕ :=
  let w := Series.slide (r.p+r.radix*r.center) u
  if atScale r z = w then some (magnitude r.b r.len (z-w)) else none

theorem productLoss_spec {r : Grid} {z u : ℤ} {k : ℕ}
    (hc : productLoss r z u = some k) : r.result z = u ∧ r.cost z = k := by
  unfold productLoss at hc
  dsimp only at hc
  split at hc
  · rename_i hv
    rw [atScale_eq, Series.slide_eq, Series.slide_eq] at hv
    have he := mul_left_cancel₀ (by positivity : (2:ℤ)^(r.p+r.radix*r.center) ≠ 0) hv
    refine ⟨he,?_⟩
    rw [Grid.cost, he, Grid.unit, Grid.scale, bit_eq, bit_eq, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← Series.slide_eq]
    exact Option.some.inj hc
  · contradiction

theorem Is.verifiedMul {x y : Op} {v w z u : ℤ} {a b e f i j k : ℕ}
    (h : Is x v a e) (l : Is y w b f)
    (hv : g.mass v = i) (hw : g.mass w = j) (hz : z = v*w) (hc : productLoss g z u = some k)
    (ha : g.accepts a b) :
    Is (x*y) u g.size ((k+i*f+e*(j+f))/g.unit + 1) := by
  subst z
  obtain ⟨hr, he⟩ := productLoss_spec hc
  change Cell.mul g x.cell y.cell = _
  rw [h,l]
  simp only [Cell.mul,hv,hw,he,ha,Bool.true_and,hr]

end Submission.Obl.Clifford__trialRealBound.Packed
