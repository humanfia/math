import Mathlib

/-! # Integer enclosures for finite differences

Use lower and upper endpoints separately. This is useful in the radial
term where a positive interval multiplies a negative interval. Each
enclosure also carries a bound on the divided difference at two points.
-/
set_option autoImplicit false
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Arithmetic

def scale : ℤ := 1000000000000

structure Segment where
  lo : ℤ
  hi : ℤ

/-- Choose a corner from the signs before multiplying. Two products are needed
only when both intervals straddle zero. -/
def down (a b c d : ℤ) : ℤ :=
  match a, c with
  | .ofNat _, .ofNat _ => a*c
  | .ofNat _, .negSucc _ => b*c
  | .negSucc _, .ofNat _ => a*d
  | .negSucc _, .negSucc _ =>
    match b, d with
    | .negSucc _, .negSucc _ => b*d
    | .negSucc _, .ofNat _ => a*d
    | .ofNat _, .negSucc _ => b*c
    | .ofNat _, .ofNat _ => min (a*d) (b*c)

theorem down_le {a b c d : ℤ} {x y : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hd : y ≤ d) : (down a b c d : ℝ) ≤ x*y := by
  have pos (n : ℕ) : (0 : ℝ) ≤ (Int.ofNat n : ℤ) := by simp
  have neg (n : ℕ) : ((Int.negSucc n : ℤ) : ℝ) ≤ 0 := by
    exact_mod_cast (show Int.negSucc n ≤ 0 by omega)
  cases a <;> cases c
  · rw [down,Int.cast_mul]
    exact mul_le_mul ha hc (pos _) ((pos _).trans ha)
  · rw [down,Int.cast_mul]
    exact (mul_le_mul_of_nonpos_right hb (neg _)).trans
      (mul_le_mul_of_nonneg_left hc ((pos _).trans ha))
  · rw [down,Int.cast_mul]
    exact (mul_le_mul_of_nonpos_left hd (neg _)).trans
      (mul_le_mul_of_nonneg_right ha ((pos _).trans hc))
  · cases b <;> cases d <;> simp only [down,Int.cast_min,Int.cast_mul]
    · rcases le_total 0 y with hy | hy
      · exact (min_le_left ..).trans ((mul_le_mul_of_nonpos_left hd (neg _)).trans
          (mul_le_mul_of_nonneg_right ha hy))
      · exact (min_le_right ..).trans ((mul_le_mul_of_nonneg_left hc (pos _)).trans
          (mul_le_mul_of_nonpos_right hb hy))
    · exact (mul_le_mul_of_nonneg_left hc (pos _)).trans
        (mul_le_mul_of_nonpos_right hb (hd.trans (neg _)))
    · exact (mul_le_mul_of_nonneg_right ha (pos _)).trans
        (mul_le_mul_of_nonpos_left hd (hb.trans (neg _)))
    · exact (mul_le_mul_of_nonpos_right hb (neg _)).trans
        (mul_le_mul_of_nonpos_left hd (hb.trans (neg _)))

theorem pos : (0:ℝ) < scale := by norm_num [scale]

theorem floor {a : ℤ} {x : ℝ} (h : a ≤ scale * x) : ((a/scale : ℤ) : ℝ) ≤ x := by
  apply le_of_mul_le_mul_left (le_trans _ h) pos
  have hmod := Int.emod_nonneg a (by decide : scale ≠ 0)
  have hl : scale*(a/scale) ≤ a := by linarith only [hmod,Int.emod_add_mul_ediv a scale]
  exact_mod_cast hl

namespace Segment

def Has (i : Segment) (x : ℝ) : Prop := i.lo ≤ scale*x ∧ scale*x ≤ i.hi

def exactInt (n : ℤ) : Segment := ⟨scale*n,scale*n⟩
def neg (i : Segment) : Segment := ⟨-i.hi,-i.lo⟩
def add (i j : Segment) : Segment := ⟨i.lo+j.lo,i.hi+j.hi⟩
def sub (i j : Segment) : Segment := i.add j.neg
def mul (i j : Segment) : Segment :=
  ⟨down i.lo i.hi j.lo j.hi / scale,-(down (-i.hi) (-i.lo) j.lo j.hi / scale)⟩

variable {i j : Segment} {x y : ℝ}

theorem exact_has (n : ℤ) : (exactInt n).Has n := by simp [Has,exactInt]
theorem Has.neg (h : i.Has x) : i.neg.Has (-x) := by
  simp only [Has,Segment.neg,Int.cast_neg,mul_neg,neg_le_neg_iff]
  exact ⟨h.2,h.1⟩

theorem Has.add (h : i.Has x) (g : j.Has y) : (i.add j).Has (x+y) := by
  simp only [Has,Segment.add,Int.cast_add,mul_add]
  exact ⟨add_le_add h.1 g.1,add_le_add h.2 g.2⟩

theorem Has.sub (h : i.Has x) (g : j.Has y) : (i.sub j).Has (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem Has.product (h : i.Has x) (g : j.Has y) :
    ((down i.lo i.hi j.lo j.hi / scale : ℤ):ℝ) ≤ scale*(x*y) := by
  apply floor
  exact (down_le h.1 h.2 g.1 g.2).trans_eq (by ring)

theorem Has.mul (h : i.Has x) (g : j.Has y) : (i.mul j).Has (x*y) := by
  refine ⟨h.product g,?_⟩
  simp only [Segment.mul,Int.cast_neg]
  have hn := h.neg.product g
  rw [neg_mul,mul_neg] at hn
  exact le_neg.mp hn

end Segment
structure Delta where
  vals : Segment
  slope : Segment

namespace Delta

def const (i : Segment) : Delta := ⟨i,Segment.exactInt 0⟩

scoped instance : Add Delta := ⟨fun a b => ⟨a.vals.add b.vals,a.slope.add b.slope⟩⟩
scoped instance : Neg Delta := ⟨fun a => ⟨a.vals.neg,a.slope.neg⟩⟩
scoped instance : Sub Delta := ⟨fun a b => a + -b⟩
scoped instance : Mul Delta := ⟨fun a b =>
  ⟨a.vals.mul b.vals,(a.vals.mul b.slope).add (a.slope.mul b.vals)⟩⟩
scoped instance (n : ℕ) : OfNat Delta n := ⟨const (Segment.exactInt n)⟩

def Has (a : Delta) (e x y : ℝ) :=
  a.vals.Has x ∧ a.vals.Has y ∧ ∃ d : ℝ, a.slope.Has d ∧ y-x = e*d

variable {a b : Delta} {e x y u v : ℝ}

theorem fixed {i : Segment} (h : i.Has x) (e : ℝ) : (const i).Has e x x :=
  ⟨h,h,0,by simpa [const] using Segment.exact_has 0,by ring⟩

theorem number (n : ℕ) (e : ℝ) :
    (const (Segment.exactInt n)).Has e (n:ℝ) n :=
  fixed (by simpa using Segment.exact_has (n:ℤ)) e

theorem Has.add (h : a.Has e x y) (g : b.Has e u v) :
    (a+b).Has e (x+u) (y+v) := by
  obtain ⟨hx,hy,d,hd,he⟩ := h
  obtain ⟨hu,hv,k,hk,hl⟩ := g
  exact ⟨hx.add hu,hy.add hv,d+k,hd.add hk,by linarith only [he,hl]⟩

theorem Has.neg (h : a.Has e x y) : (-a).Has e (-x) (-y) := by
  obtain ⟨hx,hy,d,hd,he⟩ := h
  exact ⟨hx.neg,hy.neg,-d,hd.neg,by linarith only [he]⟩

theorem Has.sub (h : a.Has e x y) (g : b.Has e u v) :
    (a-b).Has e (x-u) (y-v) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add g.neg

theorem Has.mul (h : a.Has e x y) (g : b.Has e u v) :
    (a*b).Has e (x*u) (y*v) := by
  obtain ⟨hx,hy,d,hd,he⟩ := h
  obtain ⟨hu,hv,k,hk,hl⟩ := g
  refine ⟨hx.mul hu,hy.mul hv,x*k+d*v,(hx.mul hk).add (hd.mul hv),?_⟩
  linear_combination x*hl + v*he

theorem Has.minimum (h : a.Has e x y) (hl : scale ≤ a.slope.lo) :
    e^2 ≤ e*(y-x) := by
  obtain ⟨d,hd,he⟩ := h.2.2
  have hm : 1 ≤ d := by
    apply le_of_mul_le_mul_left _ pos
    rw [mul_one]
    exact (Int.cast_le.mpr hl).trans hd.1
  rw [he,← mul_assoc,← sq]
  exact le_mul_of_one_le_right (sq_nonneg e) hm

end Delta

open scoped Delta

/-- Interpret the same expression in ℝ and in Delta by first evaluating it in
this type and then taking the three projections. -/
structure Enclosure (e : ℝ) where
  i : Delta
  x : ℝ
  y : ℝ
  valid : i.Has e x y

namespace Enclosure
variable {e : ℝ}

noncomputable scoped instance : Add (Enclosure e) :=
  ⟨fun a b => ⟨a.i+b.i,a.x+b.x,a.y+b.y,a.valid.add b.valid⟩⟩
noncomputable scoped instance : Neg (Enclosure e) :=
  ⟨fun a => ⟨-a.i,-a.x,-a.y,a.valid.neg⟩⟩
noncomputable scoped instance : Sub (Enclosure e) :=
  ⟨fun a b => ⟨a.i-b.i,a.x-b.x,a.y-b.y,a.valid.sub b.valid⟩⟩
noncomputable scoped instance : Mul (Enclosure e) :=
  ⟨fun a b => ⟨a.i*b.i,a.x*b.x,a.y*b.y,a.valid.mul b.valid⟩⟩
noncomputable scoped instance (n : ℕ) : OfNat (Enclosure e) n :=
  ⟨⟨Delta.const (Segment.exactInt n),n,n,Delta.number n e⟩⟩

end Enclosure

end Submission.Obl.Clifford__gaussianFirstBarrier.Arithmetic
