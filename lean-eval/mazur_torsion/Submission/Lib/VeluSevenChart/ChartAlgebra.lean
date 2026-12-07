import Submission.Lib.VeluSevenChart.PolynomialCheck
namespace Submission.Lib.VeluSevenChart
section Expressions
variable {S : Type*} [Mul S] [Add S] [Sub S] [Pow S ℕ]
  [OfNat S 0] [OfNat S 1] [OfNat S 2] [OfNat S 3] [OfNat S 4] [OfNat S 5]
  [OfNat S 7] [OfNat S 8] [OfNat S 16]
def tc (t : S) := t*(t-1)
def tb (t : S) := t*tc t
def qa (t : S) := (1-tc t)^2-4*tb t
def qb (t : S) := (0-8)*(1-tc t)*tb t
def qc (t : S) := 16*tb t^2
def q₁ (t : S) := 4*tb t
def q₂ (t : S) := 4*tc t
def cubic (a b c x : S) := x^3+a*x^2+b*x+c
def vt (a b q : S) := 2*(3*q^2+2*a*q+b)
def vu (a b c q : S) := 4*cubic a b c q
def vw (a b c q : S) := vu a b c q + q*vt a b q
def totalT (t : S) := vt (qa t) (qb t) 0 + vt (qa t) (qb t) (q₁ t) + vt (qa t) (qb t) (q₂ t)
def totalW (t : S) := vw (qa t) (qb t) (qc t) 0 + vw (qa t) (qb t) (qc t) (q₁ t)
  + vw (qa t) (qb t) (qc t) (q₂ t)
def newB (t : S) := qb t - 5*totalT t
def newC (t : S) := qc t - 4*qa t*totalT t - 7*totalW t
def den (t x : S) := x*(x-q₁ t)*(x-q₂ t)
def numTerm (a b c q x e : S) := e^2*(vt a b q*(x-q)+vu a b c q)
def derTerm (a b c q x e : S) := e^3*(vt a b q*(x-q)+2*vu a b c q)
def xNum (t x : S) :=
  let a := qa t
  let b := qb t
  let c := qc t
  x*(den t x)^2 +
    numTerm a b c 0 x ((x-q₁ t)*(x-q₂ t)) +
    numTerm a b c (q₁ t) x (x*(x-q₂ t)) +
    numTerm a b c (q₂ t) x (x*(x-q₁ t))
def yNum (t x : S) :=
  let a := qa t
  let b := qb t
  let c := qc t
  (den t x)^3 -
    derTerm a b c 0 x ((x-q₁ t)*(x-q₂ t)) -
    derTerm a b c (q₁ t) x (x*(x-q₂ t)) -
    derTerm a b c (q₂ t) x (x*(x-q₁ t))
def curveCheck (t x : S) :=
  let n := xNum t x
  let d := den t x
  cubic (qa t) (qb t) (qc t) x * yNum t x ^ 2 -
    (n^3 + qa t*n^2*d^2 + newB t*n*d^4 + newC t*d^6)
end Expressions
/-- A polynomial of degree at most two on a secant line, in the basis 1, x, x². -/
@[ext] structure Quad (S : Type*) where
  a : S
  b : S
  c : S
namespace Quad
variable {S : Type*} [Mul S] [Add S] [Sub S] [Pow S ℕ]
  [OfNat S 0] [OfNat S 1] [OfNat S 2] [OfNat S 3] [OfNat S 4] [OfNat S 8] [OfNat S 16]
def one : Quad S := ⟨1,0,0⟩
def plus (p q : Quad S) : Quad S := ⟨p.a+q.a, p.b+q.b, p.c+q.c⟩
def minus (p q : Quad S) : Quad S := ⟨p.a-q.a, p.b-q.b, p.c-q.c⟩
def scale (v : S) (p : Quad S) : Quad S := ⟨v*p.a,v*p.b,v*p.c⟩
/-- Multiply by x−q modulo x³=u x²+v x+w. -/
def step (r : Quad S) (q : S) (p : Quad S) : Quad S :=
  ⟨r.a*p.c-q*p.a, p.a+r.b*p.c-q*p.b, p.b+(r.c-q)*p.c⟩
def factors (r : Quad S) (qs : List S) (p : Quad S) := qs.foldl (fun acc q => step r q acc) p
def det (p q h : Quad S) : S :=
  p.a*(q.b*h.c-q.c*h.b) + p.b*(q.c*h.a-q.a*h.c) + p.c*(q.a*h.b-q.b*h.a)
def rel (t l m : S) : Quad S :=
  ⟨m^2-qc t, 2*l*m-qb t, l^2-qa t⟩
/-- The two terms from the pole q after multiplying by the common denominator cubed. -/
def poleX (r : Quad S) (T U q q' q'' : S) : Quad S :=
  let e := factors r [q',q'',q',q'',q',q''] one
  let s := step r q e
  plus (scale T (step r q s)) (scale U s)
def poleY (r : Quad S) (T U q q' q'' : S) : Quad S :=
  let e := factors r [q',q'',q',q'',q',q''] one
  plus (scale T (step r q e)) (scale (2*U) e)
def columns (t l m : S) : Quad S × Quad S × Quad S :=
  let r := rel t l m
  let a := qa t
  let b := qb t
  let c := qc t
  let i := q₁ t
  let j := q₂ t
  let t₀ := vt a b 0
  let t₁ := vt a b i
  let t₂ := vt a b j
  let u₀ := vu a b c 0
  let u₁ := vu a b c i
  let u₂ := vu a b c j
  let d := factors r [0,i,j,0,i,j,0,i,j] one
  let n := plus (plus (plus (step r 0 d) (poleX r t₀ u₀ 0 i j)) (poleX r t₁ u₁ i 0 j))
    (poleX r t₂ u₂ j 0 i)
  let g := minus (minus (minus d (poleY r t₀ u₀ 0 i j)) (poleY r t₁ u₁ i 0 j))
    (poleY r t₂ u₂ j 0 i)
  (d, n, plus (scale l (step r 0 g)) (scale m g))
def chordCheck (t l m : S) : S :=
  let h := columns t l m
  det h.1 h.2.1 h.2.2
end Quad
section Certificates
local instance (n : ℕ) : OfNat Formula n := ⟨.lit n⟩
local instance : Add Formula := ⟨.add⟩
local instance : Sub Formula := ⟨.sub⟩
local instance : Mul Formula := ⟨.mul⟩
local instance : Pow Formula ℕ := ⟨.pow⟩
variable {K : Type*} [Field K] (v : Fin 3 → K)
private theorem ev_lit (n : ℕ) : (OfNat.ofNat n : Formula).value v = (n : K) := rfl
private theorem ev_add (a b : Formula) : (a+b).value v = a.value v + b.value v := rfl
private theorem ev_sub (a b : Formula) : (a-b).value v = a.value v - b.value v := rfl
private theorem ev_mul (a b : Formula) : (a*b).value v = a.value v * b.value v := rfl
private theorem ev_pow (a : Formula) (n : ℕ) : (a^n).value v = a.value v ^ n := rfl
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem curve_identity [CharZero K] (t x : K) :
    curveCheck t x = 0 := by
  let e := curveCheck (Formula.var 0) (.var 1)
  have h := e.zero_of_check (by decide +kernel) t x 0
  simpa only [e, curveCheck, xNum, yNum, den, numTerm, derTerm, cubic, totalT, totalW, vt, vu, vw, newB, newC, qa, qb, qc, q₁, q₂, tb, tc, ev_add, ev_sub, ev_mul, ev_pow, ev_lit, Formula.value, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h
private def evQ (p : Quad Formula) : Quad K := ⟨p.a.value v,p.b.value v,p.c.value v⟩
open Quad in
private theorem ev_step (r : Quad Formula) (q : Formula) (p : Quad Formula) :
    evQ v (step r q p) = step (evQ v r) (q.value v) (evQ v p) := rfl
open Quad in
private theorem ev_factors (r : Quad Formula) (qs : List Formula) (p : Quad Formula) :
    evQ v (factors r qs p) = factors (evQ v r) (qs.map (Formula.value v)) (evQ v p) := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih => exact ih (step r q p)
private theorem ev_plus (p q : Quad Formula) : evQ v (p.plus q) = (evQ v p).plus (evQ v q) := rfl
private theorem ev_minus (p q : Quad Formula) : evQ v (p.minus q) = (evQ v p).minus (evQ v q) := rfl
private theorem ev_scale (s : Formula) (p : Quad Formula) : evQ v (Quad.scale s p) =
    Quad.scale (s.value v) (evQ v p) := rfl
private theorem ev0 : (0 : Formula).value v = (0:K) := by rw [ev_lit]; norm_num
private theorem ev1 : (1 : Formula).value v = (1:K) := by rw [ev_lit]; norm_num
private theorem ev2 : (2 : Formula).value v = (2:K) := by rw [ev_lit]; norm_num
private theorem ev3 : (3 : Formula).value v = (3:K) := by rw [ev_lit]; norm_num
private theorem ev4 : (4 : Formula).value v = (4:K) := by rw [ev_lit]; norm_num
private theorem ev8 : (8 : Formula).value v = (8:K) := by rw [ev_lit]; norm_num
private theorem ev16 : (16 : Formula).value v = (16:K) := by rw [ev_lit]; norm_num
open Quad in
private theorem ev_one : evQ v (one : Quad Formula) = one := by
  ext <;> simp only [evQ, one, ev0, ev1]
open Quad in
private theorem ev_poleX (r : Quad Formula) (T U q i j : Formula) :
    evQ v (poleX r T U q i j) = poleX (evQ v r) (T.value v) (U.value v) (q.value v)
      (i.value v) (j.value v) := by
  simp only [poleX, ev_plus, ev_scale, ev_step, ev_factors, ev_one, List.map_cons, List.map_nil]
open Quad in
private theorem ev_poleY (r : Quad Formula) (T U q i j : Formula) :
    evQ v (poleY r T U q i j) = poleY (evQ v r) (T.value v) (U.value v) (q.value v)
      (i.value v) (j.value v) := by
  simp only [poleY, ev_plus, ev_scale, ev_step, ev_factors, ev_one, List.map_cons, List.map_nil,
    ev_mul, ev2]
open Quad in
private theorem ev_rel (t l m : Formula) : evQ v (rel t l m) = rel (t.value v) (l.value v) (m.value v) := by
  ext <;> simp only [evQ, rel, qa, qb, qc, tb, tc, ev_sub, ev_mul, ev_pow, ev0, ev1, ev2, ev4, ev8, ev16]
open Quad in
private theorem ev_det (p q h : Quad Formula) :
    (det p q h).value v = det (evQ v p) (evQ v q) (evQ v h) := rfl
open Quad in
private theorem ev_chord (t l m : Formula) : (chordCheck t l m).value v =
    chordCheck (t.value v) (l.value v) (m.value v) := by
  simp only [chordCheck, columns, ev_det, ev_plus, ev_scale, ev_step, ev_minus, ev_factors,
    ev_one, ev_poleX, ev_poleY, ev_rel, List.map_cons, List.map_nil, vt, vu, cubic, q₁, q₂,
    qa, qb, qc, tb, tc, ev_add, ev_sub, ev_mul, ev_pow, ev0, ev1, ev2, ev3, ev4, ev8, ev16]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem chord_identity [CharZero K] (t l m : K) : Quad.chordCheck t l m = 0 := by
  let e := Quad.chordCheck (Formula.var 0) (.var 1) (.var 2)
  have h := e.zero_of_check (by decide +kernel) t l m
  exact (ev_chord ![t,l,m] (.var 0) (.var 1) (.var 2)).symm.trans h
end Certificates
end Submission.Lib.VeluSevenChart
