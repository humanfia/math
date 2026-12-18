import Submission.Obl.Clifford__gaussianFirstBarrier.Budget

/-! ## Componentwise bounds are preserved by the polynomial evaluation -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open Angle (Step)
open scoped Angle.Step N
variable {E K : N} {e k : ℝ}

structure Holds (a : Step E K) (x : Step e k) : Prop where
  start : a.start.Has x.start
  gap : a.gap.Has x.gap
  rate : a.rate.Has x.rate
  cost : a.cost.Has x.cost

namespace Holds
variable {a b : Step E K} {x y : Step e k}

theorem finish (h : Holds a x) (he : E.Has e) : a.finish.Has x.finish :=
  h.start.add (he.mul h.gap)

theorem slope (h : Holds a x) (he : E.Has e) (hk : K.Has k) : a.slope.Has x.slope :=
  h.rate.add (he.mul (h.cost.add (hk.mul h.gap)))

theorem neg (h : Holds a x) : Holds (-a) (-x) :=
  ⟨h.start.neg,h.gap.neg,h.rate.neg,h.cost.neg⟩

theorem add (h : Holds a x) (g : Holds b y) : Holds (a+b) (x+y) :=
  ⟨h.start.add g.start,h.gap.add g.gap,h.rate.add g.rate,h.cost.add g.cost⟩

theorem sub (h : Holds a x) (g : Holds b y) : Holds (a-b) (x-y) :=
  h.add g.neg

theorem mul (h : Holds a x) (g : Holds b y) (he : E.Has e) (hk : K.Has k) :
    Holds (a*b) (x*y) :=
  ⟨h.start.mul g.start,(h.start.mul g.gap).add (h.gap.mul (g.finish he)),
   (h.start.mul g.rate).add (h.rate.mul g.start),
   (((((h.finish he).mul g.cost).add (h.cost.mul (g.finish he))).add
     (h.gap.mul g.rate)).add (h.rate.mul g.gap)).add (((he.mul hk).mul h.gap).mul g.gap)⟩

theorem lit (n : ℕ) : Holds (OfNat.ofNat n : Step E K) (Step.fixed (n:ℝ) : Step e k) :=
  ⟨N.numeral n,N.numeral 0,N.numeral 0,N.numeral 0⟩
end Holds

structure Pair (he : E.Has e) (hk : K.Has k) where
  cap : Step E K
  val : Step e k
  ok : Holds cap val

namespace Pair
variable {he : E.Has e} {hk : K.Has k}
noncomputable scoped instance (n : ℕ) : OfNat (Pair he hk) n := ⟨⟨_,_,Holds.lit n⟩⟩
noncomputable scoped instance : Add (Pair he hk) := ⟨fun a b => ⟨_,_,a.ok.add b.ok⟩⟩
noncomputable scoped instance : Sub (Pair he hk) := ⟨fun a b => ⟨_,_,a.ok.sub b.ok⟩⟩
noncomputable scoped instance : Neg (Pair he hk) := ⟨fun a => ⟨_,_,a.ok.neg⟩⟩
noncomputable scoped instance : Mul (Pair he hk) := ⟨fun a b => ⟨_,_,a.ok.mul b.ok he hk⟩⟩

set_option maxHeartbeats 500000 in
theorem project_cap (p : Factors (Pair he hk)) :
    (terms p).map Pair.cap = terms (p.map Pair.cap) := by
  have ha (u v : Pair he hk) : (u+v).cap = u.cap + v.cap := rfl
  have hs (u v : Pair he hk) : (u-v).cap = u.cap - v.cap := rfl
  have hn (u : Pair he hk) : (-u).cap = -u.cap := rfl
  have hm (u v : Pair he hk) : (u*v).cap = u.cap * v.cap := rfl
  have h1 : (1 : Pair he hk).cap = 1 := rfl
  have h2 : (2 : Pair he hk).cap = 2 := rfl
  have h4 : (4 : Pair he hk).cap = 4 := rfl
  have h5 : (5 : Pair he hk).cap = 5 := rfl
  have h8 : (8 : Pair he hk).cap = 8 := rfl
  have h10 : (10 : Pair he hk).cap = 10 := rfl
  simp only [Terms.map,Factors.map,terms,ha,hs,hn,hm,h1,h2,h4,h5,h8,h10]

set_option maxHeartbeats 500000 in
theorem project_val (p : Factors (Pair he hk)) :
    (terms p).map Pair.val = terms (p.map Pair.val) := by
  have ha (u v : Pair he hk) : (u+v).val = u.val + v.val := rfl
  have hs (u v : Pair he hk) : (u-v).val = u.val - v.val := rfl
  have hn (u : Pair he hk) : (-u).val = -u.val := rfl
  have hm (u v : Pair he hk) : (u*v).val = u.val * v.val := rfl
  have h1 : (1 : Pair he hk).val = 1 := rfl
  have h2 : (2 : Pair he hk).val = 2 := rfl
  have h4 : (4 : Pair he hk).val = 4 := rfl
  have h5 : (5 : Pair he hk).val = 5 := rfl
  have h8 : (8 : Pair he hk).val = 8 := rfl
  have h10 : (10 : Pair he hk).val = 10 := rfl
  simp only [Terms.map,Factors.map,terms,ha,hs,hn,hm,h1,h2,h4,h5,h8,h10]
end Pair
open scoped Pair

structure Covers (u : Factors (Step E K)) (v : Factors (Step e k)) : Prop where
  r : Holds u.r v.r
  q : Holds u.q v.q
  x : Holds u.x v.x
  y : Holds u.y v.y
  w : Holds u.w v.w
  o : Holds u.o v.o
  a : Holds u.a v.a
  b : Holds u.b v.b
  c : Holds u.c v.c
  G : Holds u.G v.G
  U : Holds u.U v.U
  V : Holds u.V v.V
  i : Holds u.i v.i
  j : Holds u.j v.j
  h : Holds u.h v.h
  t : Holds u.t v.t

structure CoversOut (u : Terms (Step E K)) (v : Terms (Step e k)) : Prop where
  K : Holds u.K v.K
  D : Holds u.D v.D
  O : Holds u.O v.O
  X : Holds u.X v.X
  B : Holds u.B v.B
  Y : Holds u.Y v.Y
  L : Holds u.L v.L
  S : Holds u.S v.S

theorem Covers.result {u : Factors (Step E K)} {v : Factors (Step e k)}
    (h : Covers u v) (he : E.Has e) (hk : K.Has k) : CoversOut (terms u) (terms v) := by
  let a : Factors (Pair he hk) :=
    ⟨⟨_,_,h.r⟩,⟨_,_,h.q⟩,⟨_,_,h.x⟩,⟨_,_,h.y⟩,⟨_,_,h.w⟩,⟨_,_,h.o⟩,⟨_,_,h.a⟩,⟨_,_,h.b⟩,⟨_,_,h.c⟩,⟨_,_,h.G⟩,⟨_,_,h.U⟩,⟨_,_,h.V⟩,⟨_,_,h.i⟩,⟨_,_,h.j⟩,⟨_,_,h.h⟩,⟨_,_,h.t⟩⟩
  have h₁ : (terms a).map Pair.cap = terms u := by
    rw [Pair.project_cap,show a.map Pair.cap = u from rfl]
  have h₂ : (terms a).map Pair.val = terms v := by
    rw [Pair.project_val,show a.map Pair.val = v from rfl]
  rw [← h₁,← h₂]
  generalize terms a = b
  exact ⟨b.K.ok,b.D.ok,b.O.ok,b.X.ok,b.B.ok,b.Y.ok,b.L.ok,b.S.ok⟩

end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
