-- Adapted from LOT o022, x0063 commit 96ecac0, Clifford__angularGaussian/IntegerPoly.lean
import Mathlib

/-! # Integer coefficient checks on the nonnegative ray

On each radial interval a fractional linear change of variables sends the
interval to the nonnegative ray. The scalar differential inequality then
amounts to a polynomial sign test. Lists are in ascending order. -/

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__triangleSliceInner.Road.Poly

abbrev Coeff := List ℤ

def eval (t : ℝ) : Coeff → ℝ
  | [] => 0
  | x :: p => x + t * eval t p

def plus : Coeff → Coeff → Coeff
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: plus p q

def scale (x : ℤ) : Coeff → Coeff
  | [] => []
  | y :: q => (x*y) :: scale x q

def times : Coeff → Coeff → Coeff
  | [], _ => []
  | a :: p, q => plus (scale a q) (0 :: times p q)

def diff : Coeff → Coeff
  | [] => []
  | _ :: p => plus p (0 :: diff p)

theorem eval_plus (t : ℝ) (p q : Coeff) : eval t (plus p q) = eval t p + eval t q := by
  induction p generalizing q with
  | nil => simp [plus,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,eval]
    | cons b q => rw [plus,eval,ih,eval,eval,Int.cast_add]; ring

theorem eval_scale (t : ℝ) (x : ℤ) (p : Coeff) : eval t (scale x p) = x * eval t p := by
  induction p with
  | nil => simp [scale,eval]
  | cons a p ih => rw [scale,eval,ih,eval,Int.cast_mul]; ring

theorem eval_times (t : ℝ) (p q : Coeff) : eval t (times p q) = eval t p * eval t q := by
  induction p with
  | nil => simp [times,eval]
  | cons a p ih => rw [times,eval_plus,eval_scale,eval,ih,eval,Int.cast_zero]; ring

theorem eval_diff (t : ℝ) (p : Coeff) :
    HasDerivAt (fun y => eval y p) (eval t (diff p)) t := by
  induction p with
  | nil =>
    simp only [eval,diff]
    exact hasDerivAt_const _ _
  | cons a p ih =>
    simp only [diff,eval,eval_plus,Int.cast_zero,zero_add]
    simpa only [one_mul] using ((hasDerivAt_id' t).fun_mul ih).const_add (a:ℝ)

def nonneg (p : Coeff) : Bool := p.all (fun x => decide (0 ≤ x))

theorem eval_nonneg {p : Coeff} (h : nonneg p) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ eval t p := by
  induction p with
  | nil => exact le_rfl
  | cons x p ih =>
    simp [nonneg] at h
    rw [eval]
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg ht (ih (by simpa [nonneg] using h.2)))

end Submission.Obl.Clifford__triangleSliceInner.Road.Poly

namespace Submission.Obl.Clifford__triangleSliceInner.Road
open Submission.Obl.Clifford__triangleSliceInner.Road.Poly

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Cubic.enc (p : Cubic) : Coeff := [p.a,p.b,p.c,p.d]

def Cubic.hom (p : Cubic) (x y : ℝ) :=
  p.a * y^3 + p.b * x * y^2 + p.c * x^2 * y + p.d * x^3

def Cubic.positive (p : Cubic) : Bool :=
  decide (0 < p.a) && decide (0 < p.b) && decide (0 < p.c) && decide (0 < p.d)

theorem Cubic.hom_pos {p : Cubic} (hp : p.positive) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 < x+y) : 0 < p.hom x y := by
  simp only [positive,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := hp
  unfold hom
  rcases hx.eq_or_lt with e|e
  · subst x
    rw [zero_add] at h
    positivity
  · positivity

theorem Cubic.hom_eval (p : Cubic) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    p.hom x y = y^3 * eval (x/y) p.enc := by
  simp only [hom,enc,eval]
  field_simp
  ring

theorem Cubic.eval_pos {p : Cubic} (hp : p.positive) {t : ℝ} (ht : 0 ≤ t) :
    0 < eval t p.enc := by
  simpa only [Cubic.hom_eval _ _ one_pos,div_one,one_pow,one_mul] using
    (hom_pos hp ht zero_le_one (by linarith))

/-- All endpoints are divided by 55000. The last three fields encode
the lower bound W m² + 2 G m t − J t² on an angular section. -/
structure Cell where
  i : ℤ
  j : ℤ
  p : Cubic
  q : Cubic
  W : Cubic
  G : Cubic
  J : Cubic

namespace Cell

local infixl:65 " +ₚ " => plus
local infixl:70 " ⋆ₚ " => times

def test (c : Cell) : Coeff :=
  let R := [c.i,c.j]
  let S := [55000-c.i,55000-c.j]
  let Y := [(1:ℤ),3,3,1]
  let D := 55000*(c.j-c.i)
  let p := c.p.enc
  let q := c.q.enc
  let form := c.W.enc ⋆ₚ q ⋆ₚ q +ₚ scale 2 (c.G.enc ⋆ₚ p ⋆ₚ q) +ₚ scale (-1) (c.J.enc ⋆ₚ p ⋆ₚ p)
  let B := (scale 4 S +ₚ scale (-1) R) ⋆ₚ p ⋆ₚ q
  let T := (diff p ⋆ₚ q +ₚ scale (-1) (p ⋆ₚ diff q))
  scale D (form ⋆ₚ S) +ₚ scale (-100000000) (Y ⋆ₚ (scale D B +ₚ scale 2 (R ⋆ₚ S ⋆ₚ S ⋆ₚ T)))

def check (c : Cell) : Bool :=
  decide (c.i < c.j) && c.q.positive && nonneg c.test

def a (c : Cell) := (c.i : ℝ)/55000
def b (c : Cell) := (c.j : ℝ)/55000
def R (c : Cell) (t : ℝ) := (c.i : ℝ) + t*c.j
def S (c : Cell) (t : ℝ) := (55000-(c.i : ℝ)) + t*(55000-c.j)
def D (c : Cell) := 55000*((c.j:ℝ)-c.i)

variable {c : Cell} {t : ℝ}

theorem width (hc : c.check) : c.a < c.b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  unfold a b
  exact div_lt_div_of_pos_right (by exact_mod_cast hc.1.1) (by norm_num)

theorem pos (hc : c.check) : c.q.positive := by
  simp only [check,Bool.and_eq_true] at hc
  exact hc.1.2

theorem raw (hc : c.check) (ht : 0 ≤ t) :
    let p := eval t c.p.enc
    let q := eval t c.q.enc
    let w := eval t c.W.enc
    let g := eval t c.G.enc
    let j := eval t c.J.enc
    let d := eval t (diff c.p.enc)*q - p*eval t (diff c.q.enc)
    0 ≤ c.D * ((w*q*q + 2*(g*p*q) - j*p*p)*c.S t) -
      100000000 * ((1+t)^3 * (c.D*((4*c.S t-c.R t)*p*q) + 2*(c.R t*c.S t*c.S t*d))) := by
  simp only [check,Bool.and_eq_true] at hc
  have he := eval_nonneg hc.2 ht
  have hY : eval t [(1:ℤ),3,3,1] = (1+t)^3 := by simp [eval]; ring
  have hR : eval t [c.i,c.j] = c.R t := by simp [eval,R]
  have hS : eval t [55000-c.i,55000-c.j] = c.S t := by simp [eval,S]
  have hD : ((55000*(c.j-c.i):ℤ) : ℝ) = c.D := by simp [D]
  rw [test] at he
  simp only [eval_plus,eval_scale,eval_times,hY,hR,hS,hD] at he
  norm_num only [Int.cast_neg, Int.cast_ofNat, neg_mul, one_mul,← sub_eq_add_neg] at he
  exact he

end Cell
end Submission.Obl.Clifford__triangleSliceInner.Road
