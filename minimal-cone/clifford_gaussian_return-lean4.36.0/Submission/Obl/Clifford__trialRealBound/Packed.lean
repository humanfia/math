-- Adapted from o046 x0136:371041e, Clifford__stripDescent/Packed.lean
import Submission.Obl.Clifford__trialRealBound.Fast
import Submission.Obl.Clifford__trialRealBound.Cache0
import Submission.Obl.Clifford__trialRealBound.Cache1
import Submission.Obl.Clifford__trialGrowth.Rounded
import Submission.Obl.Clifford__trialGrowth.Derivatives

/-! # Checking the large trial one group of operations at a time

The field values of a cell are checked separately, to avoid retaining
the many large integers used internally by the error calculations. Each of the four
high degree contributions is stored with 74 fewer bits per coefficient.
At these checkpoints we recompute the exact sum of absolute errors.
-/

open Set
set_option autoImplicit false
open Submission.Obl.Clifford__trialGrowth
namespace Submission.Obl.Clifford__trialRealBound.Packed
open Rounded Tensor Pack Compute

abbrev Op := Code g
def Z (v : ℤ) : Op := ⟨Cell.pure v g.size⟩

def source := (Witness.cache0 ++ Witness.cache1).map (Witness.row 584 300)
def raw (i j : ℕ) := Fast.packed g 10 source i j
def init (z : ℤ) (m : ℕ) := z*(bit (g.radix*m):ℤ)
def one (z : ℤ) := init z g.center
def axis (m : ℕ) :=
  init (bit 247) g.center + init (bit 246) (g.center-m) + init (bit 246) (g.center+m)

def Is (x : Op) (v : ℤ) (c e : ℕ) := x.cell = ⟨v,c,e,true⟩

theorem start (v : ℤ) : Is (Z v) v g.size 0 := rfl

variable {x y : Op} {v w u : ℤ} {a b e f i j k : ℕ}

theorem Is.store (h : Is x v a e) (ht : v = w) : Is x w a e := ht ▸ h

theorem Is.add (h : Is x v a e) (l : Is y w b f) :
    Is (x+y) (v+w) (a+b) (e+f) := by
  change Cell.add x.cell y.cell = _
  rw [h,l]
  rfl

theorem Is.sub (h : Is x v a e) (l : Is y w b f) :
    Is (x-y) (v-w) (a+b) (e+f) := by
  change Cell.sub x.cell y.cell = _
  rw [h,l]
  rfl

theorem Is.zsmul (h : Is x v a e) (z : ℤ) :
    Is (z • x) (z*v) (z.natAbs*a) (z.natAbs*e) := by
  change Cell.times z x.cell = _
  rw [h]
  rfl


/- In the error checks, the restored scale is one power of two. When
the product is exact, skip the sum of absolute coefficients entirely. -/
def loss (z : ℤ) :=
  let w := Series.slide (g.p + g.radix*g.center) (Masks.roundProduct g z)
  if z = w then 0 else magnitude g.b g.len (z-w)

theorem mag_zero (b n : ℕ) : magnitude b n 0 = 0 := by
  have h := magnitude_eq (b := b) (n := n) (A := 0) (a := fun _ => 0)
    (by positivity) (by rw [mul_zero,zero_add]; exact one_lt_pow₀ (by decide) (by omega)) (by simp)
  simpa [value] using h

theorem loss_eq (z : ℤ) : loss z = g.cost z := by
  unfold loss Grid.cost
  rw [Masks.roundProduct_eq, Series.slide_eq, Grid.unit, Grid.scale, bit_eq, bit_eq, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  dsimp only
  split
  · rename_i h
    rw [sub_eq_zero.mpr h, mag_zero]
  · rfl

/-- Multiply by an integer whose low slots are zero. -/
def byOffset (z : ℤ) (m : ℕ) (w : ℤ) :=
  Series.slide (g.radix*m) (z*w)

theorem byOffset_eq (z : ℤ) (m : ℕ) (w : ℤ) :
    byOffset z m w = init z m * w := by
  rw [byOffset, Series.slide_eq, init, bit_eq, Nat.cast_pow, Nat.cast_ofNat]
  exact (mul_left_comm ..).trans (mul_assoc ..).symm

theorem byOffset_right (z : ℤ) (m : ℕ) (w : ℤ) :
    byOffset z m w = w * init z m := by
  rw [byOffset_eq, mul_comm]

/-- Only three slots in the Laurent expansion of a coordinate are nonzero. -/
def byAxis (m : ℕ) (w : ℤ) :=
  Series.slide (g.radix*g.center + 247) w +
  Series.slide (g.radix*(g.center-m) + 246) w +
  Series.slide (g.radix*(g.center+m) + 246) w

theorem byAxis_eq (m : ℕ) (w : ℤ) : byAxis m w = axis m * w := by
  have shift (a b : ℕ) :
      Series.slide (g.radix*a + b) w = init (bit b) a * w := by
    rw [Series.slide_eq, pow_add, init, bit_eq, bit_eq, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, mul_comm ((2 : ℤ) ^ (g.radix*a))]
  rw [byAxis, axis, add_mul, add_mul, shift, shift, shift]

theorem byAxis_scale (k : ℤ) (m : ℕ) (w : ℤ) :
    byAxis m (k*w) = k * axis m * w := by
  rw [byAxis_eq, mul_left_comm, mul_assoc]

theorem byAxis_right (m : ℕ) (w : ℤ) : byAxis m w = w * axis m := by
  rw [byAxis_eq, mul_comm]

theorem Is.mul {z : ℤ} (h : Is x v a e) (l : Is y w b f)
    (hv : g.mass v = i) (hw : g.mass w = j) (hz : z = v*w) (hc : loss z = k)
    (ha : g.accepts a b) :
    Is (x*y) (Masks.roundProduct g z) g.size ((k+i*f+e*(j+f))/g.unit + 1) := by
  subst z
  rw [loss_eq] at hc
  change Cell.mul g x.cell y.cell = _
  rw [h,l]
  simp only [Cell.mul,hv,hw,hc,ha,Bool.true_and,Masks.roundProduct_eq]

theorem Is.finish (h : Is x v a e) (hv : g.mass v = i)
    (ha : g.allows g.slots a) {p q : ℕ} (hl : (i+e)*q ≤ g.unit*p) :
    x.test p q := by
  rw [Code.test,Cell.test,h]
  simp only [hv,ha,Bool.true_and,decide_eq_true_eq]
  exact hl

def carrier (z : ℤ) : ℕ := (z + (↑(Masks.rectangle g <<< g.k) : ℤ)).toNat
def hinted (z : ℤ) := Masks.crop g (carrier z)

def replaceCell (z : ℤ) (p : Cell) : Cell :=
  let w := hinted z
  ⟨w, g.size, p.err + g.mass (p.val-w), p.ok && g.allows g.slots (p.coeff+g.size)⟩

def replaceCode (z : ℤ) (p : Op) : Op := ⟨replaceCell z p.cell⟩

theorem replaces {t u v : ℂ} {p : Cell} (z : ℤ) (hp : Cell.Represents g t u p v)
    (hv : g.Valid) (ht : ‖t‖ = 1) (hu : ‖u‖ = 1) :
    Cell.Represents g t u (replaceCell z p) v := by
  intro h
  change (p.ok && g.allows g.slots (p.coeff+g.size)) = true at h
  obtain ⟨ho,ha⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨P,hP,hv',he⟩ := hp ho
  have hw : g.Holds (g.initial (carrier z)) (hinted z) := by
    rw [hinted, Masks.crop_eq]
    exact g.initial_holds hv (carrier z)
  refine ⟨_,hw.data,hw.code,?_⟩
  change _ ≤ ((p.err + g.mass (p.val-hinted z):ℕ):ℝ)
  have hm := g.eval_le ha (hP.sub hw.data) (by rw [map_sub,hv',hw.code] : enc _ _ _ = p.val-hinted z) ht hu
  rw [map_sub] at hm
  rw [Nat.cast_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (eval t u P) _).trans (add_le_add he hm)

noncomputable def replacePair {a : Point g} (z : ℤ) (p : Compute.Pair a) :
    Compute.Pair a :=
  ⟨replaceCode z p.code,p.real,replaces z p.sound a.valid (Series.norm_wave a.s) (Series.norm_wave a.t)⟩

theorem Is.adjust {x : Op} {z v : ℤ} {a e i : ℕ} (h : Is x v a e)
    (hm : g.mass (v-hinted z) = i) (ha : g.allows g.slots (a+g.size)) :
    Is (replaceCode z x) (hinted z) g.size (e+i) := by
  change replaceCell z x.cell = _
  rw [h]
  simp only [replaceCell,hm,ha,Bool.true_and]

/-- Allow separate re-enclosures of the four large contributions before
the final sum. The operation preserves the real part of each pair. -/
def projected {α : Type} [Add α] [Sub α] [Mul α] [SMul ℤ α]
    (store : ℤ → α → α) (p₁ p₂ p₃ p₄ : ℤ)
    (o c d s x U r t rr xx rx : α) : α :=
  let w := o-s
  let e := o-x
  let b := s*U*U
  let h := o+b
  let sq := b*b
  let V := U+(2:ℤ) • s*r
  let H := U+(4:ℤ) • x*t
  let T := V+(2:ℤ) • x*(t+(2:ℤ) • s*rx)
  let g := o-x*sq
  let m := h*(e*s*H*H+g)
  let q := o+d*s
  let K := q+(2:ℤ) • d*s*w
  let I := d*(K-((3:ℤ) • o-(4:ℤ) • s)*q)
  let L := s*w*w
  let A := L*q*q*V*V
  let B := (4:ℤ) • w-c*q*q*s
  let f := (2:ℤ) • e*x*t
  let K2 := K*K
  let K3 := K*K2
  let P := m*q*((B*K2+w*q*K*(o-(3:ℤ) • s)+(2:ℤ) • L*I)*V+(2:ℤ) • L*q*K*((3:ℤ) • r+(2:ℤ) • s*rr))
  let Q := (4:ℤ) • (g*K2+x*h*A)*K*(e*((6:ℤ) • t+(4:ℤ) • x*xx)-(2:ℤ) • (U+(2:ℤ) • x*t))
  let R := (4:ℤ) • q*q*K*h*L*V*H*e*T
  let D := B*q*h*h*x*A*V+(2:ℤ) • A*h*K*(U*(o+x*(o+(2:ℤ) • b))+f)+U*K3*((5:ℤ) • sq+(3:ℤ) • o+x*b*((3:ℤ) • o-(3:ℤ) • sq-(8:ℤ) • b))
  let E := f*K3*((2:ℤ) • b*((11:ℤ) • b-(9:ℤ) • o)*h+(8:ℤ) • s*t*U*((2:ℤ) • o+x*((5:ℤ) • sq-(2:ℤ) • b-(9:ℤ) • o))+(32:ℤ) • x*s*t*t*(o-x*((2:ℤ) • b+(3:ℤ) • o)))
  let res := h*(store p₁ P+store p₂ Q-store p₃ R+store p₄ D)+E
  res


theorem pair_bound {a : Point g} (p₁ p₂ p₃ p₄ : ℤ) (o c d s x U r t rr xx rx : Compute.Pair a)
    {m : ℕ} (hn : (projected replaceCode p₁ p₂ p₃ p₄
      o.code c.code d.code s.code x.code U.code r.code t.code rr.code xx.code rx.code).test 1 m) :
    |scaled o.real c.real d.real s.real x.real U.real r.real t.real rr.real xx.real rx.real| * m ≤
      (1:ℝ) := by
  let b := projected replacePair p₁ p₂ p₃ p₄ o c d s x U r t rr xx rx
  have he : b.code = projected replaceCode p₁ p₂ p₃ p₄
      o.code c.code d.code s.code x.code U.code r.code t.code rr.code xx.code rx.code := rfl
  have hh : b.code.test 1 m := by rw [he]; exact hn
  have hz := b.bound hh
  rw [Nat.cast_one] at hz
  exact hz

end Submission.Obl.Clifford__trialRealBound.Packed
