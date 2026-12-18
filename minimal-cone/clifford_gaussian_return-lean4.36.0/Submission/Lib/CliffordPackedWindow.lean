-- Adapted from: here:o022
-- x0063, c47a791 on x0063-center.
import Submission.Lib.CliffordPacked
import Submission.Lib.CliffordRanges

/-! # Taylor models of the window center and its two derivatives

Each radial row depends only on t. Compute the value and derivative
simultaneously using the Chebyshev recurrence at 2t²−1, then combine
the rows against the corresponding angular basis in z. -/

open Submission.Lib.CliffordAngular.Angular (dr dt)
open Submission.Lib.CliffordAngular.Spectral (cheb)
open Submission.Lib.CliffordWindow (center coeff)
open Submission.Lib.CliffordRanges (arg row)
open Submission.Lib.CliffordPacked
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordPackedWindow

abbrev grid : Grid := ⟨5,7⟩
abbrev M := Model grid

def nat (n : ℕ) : M := Model.atom grid (n*K) 0 0
def rat (i : ℤ) (d : ℕ) : M := Model.frac grid i.toNat (-i).toNat d
def sq (t : M) := t.mul t

theorem nat_has (P : Point) (n : ℕ) : (nat n).Has P n :=
  Model.atom_has _ _ (by simp)

theorem rat_has (P : Point) (i : ℤ) {d : ℕ} (hd : 0 < d) :
    (rat i d).Has P ((i:ℝ)/d) := by
  have he : (i.toNat:ℝ) - ((-i).toNat:ℝ) = i := by
    exact_mod_cast (show (i.toNat:ℤ) - ((-i).toNat:ℤ) = i by omega)
  rw [← he]
  exact Model.frac_has _ _ _ _ hd

theorem sq_has {P : Point} {t : M} {x : ℝ} (h : t.Has P x) : (sq t).Has P (x^2) := h.sq

structure Pair where
  v : M
  d : M

namespace Pair

def Has (a : Pair) (P : Point) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  a.v.Has P (f x) ∧ a.d.Has P (deriv f x) ∧ DifferentiableAt ℝ f x

def add (a b : Pair) := Pair.mk (a.v.add b.v) (a.d.add b.d)
def sub (a b : Pair) := Pair.mk (a.v.sub b.v) (a.d.sub b.d)
def mul (a b : Pair) := Pair.mk (a.v.mul b.v) ((a.d.mul b.v).add (a.v.mul b.d))
def scale (a : Pair) (b : M) := Pair.mk (a.v.mul b) (a.d.mul b)
def two (a : Pair) := Pair.mk (a.v.times 2) (a.d.times 2)
def zero := Pair.mk (nat 0) (nat 0)
def one := Pair.mk (nat 1) (nat 0)
def input (t : M) := Pair.mk t (nat 1)
def coord (t : M) := Pair.mk (((sq t).times 2).sub (nat 1)) (t.times 4)

variable {P : Point} {a b : Pair} {x y : ℝ} {f g : ℝ → ℝ}

theorem Has.add (ha : a.Has P f x) (hb : b.Has P g x) :
    (a.add b).Has P (fun z => f z + g z) x := by
  have h := ha.2.2.hasDerivAt.fun_add hb.2.2.hasDerivAt
  exact ⟨ha.1.add hb.1,h.deriv.symm ▸ ha.2.1.add hb.2.1,h.differentiableAt⟩

theorem Has.sub (ha : a.Has P f x) (hb : b.Has P g x) :
    (a.sub b).Has P (fun z => f z - g z) x := by
  have h := ha.2.2.hasDerivAt.fun_sub hb.2.2.hasDerivAt
  exact ⟨ha.1.sub hb.1,h.deriv.symm ▸ ha.2.1.sub hb.2.1,h.differentiableAt⟩

theorem Has.mul (ha : a.Has P f x) (hb : b.Has P g x) :
    (a.mul b).Has P (fun z => f z * g z) x := by
  have h := ha.2.2.hasDerivAt.fun_mul hb.2.2.hasDerivAt
  exact ⟨ha.1.mul hb.1,h.deriv.symm ▸ (ha.2.1.mul hb.1).add (ha.1.mul hb.2.1),h.differentiableAt⟩

theorem Has.scale (ha : a.Has P f x) {s : M} (hs : s.Has P y) :
    (a.scale s).Has P (fun z => f z * y) x := by
  have h := ha.2.2.hasDerivAt.mul_const y
  exact ⟨ha.1.mul hs,h.deriv.symm ▸ ha.2.1.mul hs,h.differentiableAt⟩

theorem Has.two (ha : a.Has P f x) : a.two.Has P (fun z => 2*f z) x := by
  have h := ha.2.2.hasDerivAt.const_mul 2
  refine ⟨?_,?_,h.differentiableAt⟩
  · simpa only [Nat.cast_ofNat,Pair.two] using ha.1.times_left 2
  · rw [h.deriv]
    simpa only [Nat.cast_ofNat,Pair.two] using ha.2.1.times_left 2

theorem zero_has (P : Point) (x : ℝ) : zero.Has P (fun _ => 0) x := by
  have h : (nat 0).Has P 0 := by simpa using nat_has P 0
  refine ⟨h,?_,differentiableAt_const _⟩
  rw [deriv_const]; exact h

theorem one_has (P : Point) (x : ℝ) : one.Has P (fun _ => 1) x := by
  refine ⟨?_,?_,differentiableAt_const _⟩
  · simpa [one] using nat_has P 1
  · rw [deriv_const]; simpa [one] using nat_has P 0

theorem input_has {t : M} (ht : t.Has P x) : (input t).Has P (fun z => z) x := by
  refine ⟨ht,?_,(hasDerivAt_id' x).differentiableAt⟩
  rw [(hasDerivAt_id' x).deriv]; simpa [input] using nat_has P 1

theorem coord_has {t : M} (ht : t.Has P x) :
    (coord t).Has P (fun z => 2*z^2-1) x := by
  have h : HasDerivAt (fun z : ℝ => 2*z^2-1) (4*x) x := by
    convert (((hasDerivAt_id' x).pow 2).const_mul 2).sub_const 1 using 1
    norm_num; ring
  refine ⟨?_,?_,h.differentiableAt⟩
  · simpa only [coord,sq,Nat.cast_ofNat,Nat.cast_one] using
      (ht.sq.times_left 2).sub (nat_has P 1)
  · rw [h.deriv]; simpa only [coord,Nat.cast_ofNat] using ht.times_left 4

def series (t : M) (n : ℕ) : Pair × Pair :=
  Nat.rec (motive := fun _ => Pair × Pair) (one,coord t)
    (fun _ a => (a.2,(((coord t).two).mul a.2).sub a.1)) n

def basis (t : M) (n : ℕ) := (series t n).1

theorem basis_has {t : M} (ht : t.Has P x) (n : ℕ) :
    (basis t n).Has P (cheb (n*2)) x := by
  rw [show cheb (n*2) = fun z => cheb n (2*z^2-1) from
    funext (Submission.Lib.CliffordRanges.Shift.double n)]
  induction n using Nat.twoStepInduction with
  | zero =>
    change one.Has P _ _
    simpa only [cheb,Nat.cast_zero,Polynomial.Chebyshev.T_zero,Polynomial.eval_one]
      using one_has P x
  | one =>
    change (coord t).Has P _ _
    simpa only [cheb,Nat.cast_one,Polynomial.Chebyshev.T_one,Polynomial.eval_X]
      using coord_has ht
  | more n ih ih' =>
    change ((((coord t).two).mul (basis t (n+1))).sub (basis t n)).Has P _ x
    convert ((coord_has ht).two.mul ih').sub ih using 1
    funext z
    delta cheb
    push_cast
    rw [Polynomial.Chebyshev.T_add_two]
    simp

def total : (n : ℕ) → (Fin n → Pair) → Pair
  | 0, _ => zero
  | n+1, s => (s 0).add (total n fun i => s i.succ)

theorem total_has {n : ℕ} {s : Fin n → Pair} {F : Fin n → ℝ → ℝ}
    (h : ∀ i, (s i).Has P (F i) x) : (total n s).Has P (fun z => ∑ i, F i z) x := by
  induction n with
  | zero => simpa [total] using zero_has P x
  | succ n ih =>
    simp only [total,Fin.sum_univ_succ]
    exact (h 0).add (ih (s := fun i => s i.succ) (F := fun i => F i.succ) fun i => h i.succ)

def radialRow (t : M) (i : Fin 12) :=
  (input t).mul (total 20 fun j => (basis t j.val).scale (rat (coeff i j) 1000000000))

theorem row_has {t : M} (ht : t.Has P x) (i : Fin 12) :
    (radialRow t i).Has P (fun z => row i z / 1000000000) x := by
  have hr (j : Fin 20) : (rat (coeff i j) 1000000000).Has P ((coeff i j:ℝ)/1000000000) := by
    simpa only [Nat.cast_ofNat] using rat_has P (coeff i j) (show 0 < 1000000000 by decide)
  have hh := (input_has ht).mul
    (total_has (n := 20) (fun j => (basis_has ht j.val).scale (hr j)))
  unfold radialRow
  convert hh using 1
  funext z
  simp only [row,mul_div_assoc,Finset.sum_div]

end Pair

def sum : (n : ℕ) → (Fin n → M) → M
  | 0, _ => nat 0
  | n+1, f => (f 0).add (sum n fun i => f i.succ)

theorem sum_has {P : Point} {n : ℕ} {f : Fin n → M} {v : Fin n → ℝ}
    (h : ∀ i, (f i).Has P (v i)) : (sum n f).Has P (∑ i, v i) := by
  induction n with
  | zero => simpa [sum] using nat_has P 0
  | succ n ih =>
    rw [sum,Fin.sum_univ_succ]
    exact (h 0).add (ih (f := fun i => f i.succ) (v := fun i => v i.succ) (fun i => h i.succ))

structure Jet where
  b : M
  a : M
  c : M

def Jet.Has (w : Jet) (P : Point) (b a c : ℝ) :=
  w.b.Has P b ∧ w.a.Has P a ∧ w.c.Has P c

def centerJet (t z : M) : Jet :=
  let R := Pair.radialRow t
  let S := fun i : Fin 12 => Pair.basis z i.val
  ⟨sum 12 (fun i => (R i).v.mul (S i).v),
    (t.mul ((nat 1).sub (sq t))).mul (sum 12 (fun i => (R i).d.mul (S i).v)),
    sum 12 (fun i => (R i).v.mul (S i).d)⟩

theorem center_has {P : Point} {t Z : M} {r z : ℝ}
    (hr : 0 < r) (ht : t.Has P (arg r)) (hz : Z.Has P z) :
    (centerJet t Z).Has P (center (r,z)) (2*r*(1-r)*dr center (r,z)) (dt center (r,z)) := by
  have hs (i : Fin 12) := Pair.basis_has hz i.val
  have hv (i : Fin 12) := (Pair.row_has ht i).1
  have hd (i : Fin 12) : (Pair.radialRow t i).d.Has P (deriv (row i) (arg r)/1000000000) := by
    have hi := (Pair.row_has ht i).2.1
    rw [((Submission.Lib.CliffordRanges.row_d i (arg r)).div_const 1000000000).deriv] at hi
    exact hi
  have hu : ((nat 1).sub (sq t)).Has P (1-(arg r)^2) := by
    simpa only [sq,Nat.cast_one] using (nat_has P 1).sub ht.sq
  simp only [Jet.Has,centerJet,Submission.Lib.CliffordRanges.center_formula hr,
    Submission.Lib.CliffordRanges.radial_formula hr,Submission.Lib.CliffordRanges.angular_formula hr,
    Finset.sum_div]
  refine ⟨?_,(ht.mul hu).mul ?_,?_⟩
  · simpa only [div_mul_eq_mul_div] using
      sum_has (n := 12) (fun i => (hv i).mul (hs i).1)
  · simpa only [div_mul_eq_mul_div] using
      sum_has (n := 12) (fun i => (hd i).mul (hs i).1)
  · simpa only [div_mul_eq_mul_div] using
      sum_has (n := 12) (fun i => (hv i).mul (hs i).2.1)

def enclose (t z : M) : Jet :=
  let s := centerJet t z
  ⟨s.b.spread 11258999069,s.a.spread 112589990685,s.c.spread 112589990685⟩

theorem enclose_has {P : Point} {t Z : M} {r z : ℝ}
    (hr : 0 < r) (ht : t.Has P (arg r)) (hz : Z.Has P z) {b a c : ℝ}
    (hb : |b - center (r,z)| ≤ 1/100000)
    (ha : |a - 2*r*(1-r)*dr center (r,z)| ≤ 1/10000)
    (hc : |c - dt center (r,z)| ≤ 1/10000) :
    (enclose t Z).Has P b a c := by
  obtain ⟨h₁,h₂,h₃⟩ := center_has hr ht hz
  exact ⟨h₁.spread (e := 11258999069) (by delta K; norm_num; linarith),
    h₂.spread (e := 112589990685) (by delta K; norm_num; linarith),
    h₃.spread (e := 112589990685) (by delta K; norm_num; linarith)⟩

end Submission.Lib.CliffordPackedWindow
