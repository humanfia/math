import Submission.Lib.CliffordRanges.Shift
import Submission.Lib.CliffordWindowBounds

/-! # Kernel-evaluable bounds on the three entries of the Clifford window

The radial input is an interval for t = √(8r/(1+7r)). Both t and z
use Chebyshev polynomials of even order. Translate each radial row to the
midpoint of its interval before differentiating or evaluating it. Angular
factors are shared among all radial intervals.
-/
open Submission.Lib.CliffordAngular.Angular hiding sq eval
open Submission.Lib.CliffordAngular.Spectral
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordWindowBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordRanges
open Shift

def row (i : Fin 12) (t : ℝ) :=
  t * (∑ j : Fin 20, cheb (j.val*2) t * (coeff i j : ℝ))

def arg (r : ℝ) := √(coord r)

def rowPoly (T : Box) (i : Fin 12) :=
  shift T (combine 20 fun j => scale (coeff i j) (chebRow T (j.val*2)))

attribute [local irreducible] Covers shift combine chebRow
theorem row_spec (T : Box) (i : Fin 12) : Covers T.mid (rowPoly T i) (row i) := by
  delta rowPoly row
  refine Covers.shift (l := combine 20 fun j => scale (coeff i j) (chebRow T (j.val*2))) (a := T) (f := fun t => ∑ j : Fin 20, cheb (j.val*2) t * (coeff i j : ℝ)) ?_
  exact combine_spec (c := T.mid) (p := fun j : Fin 20 => scale (coeff i j) (chebRow T (j.val*2)))
    (F := fun j t => cheb (j.val*2) t * coeff i j)
    (fun j => (chebRow_spec T (j.val*2)).scale (coeff i j))

def sumBox : (n : ℕ) → (Fin n → Box) → Box
  | 0, _ => Box.zero
  | n+1, f => (f 0).add (sumBox n fun i => f i.succ)

theorem sumBox_has {n : ℕ} {a : Fin n → Box} {x : Fin n → ℝ}
    (h : ∀ i, (a i).Has (x i)) : (sumBox n a).Has (∑ i, x i) := by
  induction n with
  | zero => simpa [sumBox] using Box.zero_has
  | succ n ih =>
    rw [sumBox,Fin.sum_univ_succ]
    exact (h 0).add (ih (a := fun i => a i.succ) (x := fun i => x i.succ)
      (fun i => h i.succ))

theorem center_formula {r : ℝ} (hr : 0 < r) (z : ℝ) :
    center (r,z) =
      (∑ i : Fin 12, row i (arg r) * cheb (i.val*2) z) / 1000000000 := by
  have hp : 0 ≤ coord r := by delta coord; positivity
  rw [center_eq]
  delta P row arg
  simp only [double,Real.sq_sqrt hp,← mul_div_assoc, Finset.mul_sum,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem center_diff {r : ℝ} (hr : 0 < r) (z : ℝ) : DifferentiableAt ℝ center (r,z) := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => coord p.1) (r,z) := by
    delta coord
    fun_prop (disch := dsimp; positivity)
  have hp : 0 < coord r := by delta coord; positivity
  rw [show Submission.Lib.CliffordWindow.center = (fun p : ℝ × ℝ => √(coord p.1) * P (coord p.1) p.2)
    from funext fun p => center_eq p.1 p.2]
  exact (hd.sqrt hp.ne').mul ((smooth.differentiable (by simp) _).comp
    (f := fun p : ℝ × ℝ => (coord p.1,p.2)) _ (hd.prodMk differentiableAt_snd))

theorem arg_speed {r : ℝ} (hr : 0 < r) :
    ∃ v, HasDerivAt arg v r ∧ 2*r*(1-r)*v = arg r*(1-(arg r)^2) := by
  have hn : 1+7*r ≠ 0 := by positivity
  have hp : 0 < coord r := by delta coord; positivity
  have h := hasDerivAt_id' r
  have hd := ((h.const_mul 8).fun_div ((h.const_mul 7).const_add 1) hn).sqrt hp.ne'
  refine ⟨_,hd,?_⟩
  delta arg coord
  delta coord at hp
  have := Real.sqrt_pos.mpr hp
  rw [Real.sq_sqrt hp.le]
  field_simp
  rw [Real.sq_sqrt (show (0:ℝ) ≤ r * 8 / (1 + r * 7) by positivity)]
  field_simp
  ring

theorem row_d (i : Fin 12) (t : ℝ) : HasDerivAt (row i) (deriv (row i) t) t := by
  have h (j : Fin 20) := ((cheb_smooth (j.val*2)).differentiable (by simp) t)
  delta row
  exact ((hasDerivAt_id' t).differentiableAt.mul (DifferentiableAt.fun_sum
    (fun j _ => (h j).mul_const (coeff i j : ℝ)))).hasDerivAt

theorem angular_formula {r : ℝ} (hr : 0 < r) (z : ℝ) :
    dt center (r,z) =
      (∑ i : Fin 12, row i (arg r) * deriv (cheb (i.val*2)) z) / 1000000000 := by
  have hd : HasDerivAt (fun t => center (r,t)) (dt center (r,z)) z :=
    (center_diff hr z).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const _ r).prodMk (hasDerivAt_id' z))
  simp only [center_formula hr] at hd
  exact hd.unique ((HasDerivAt.fun_sum (fun i _ =>
    (((cheb_smooth _).differentiable (by simp) z).hasDerivAt).const_mul _)).div_const _)

theorem radial_formula {r : ℝ} (hr : 0 < r) (z : ℝ) :
    2*r*(1-r)*dr center (r,z) =
      arg r*(1-(arg r)^2) *
      ((∑ i : Fin 12, deriv (row i) (arg r) * cheb (i.val*2) z) / 1000000000) := by
  have hd : HasDerivAt (fun x => center (x,z)) (dr center (r,z)) r :=
    (center_diff hr z).hasFDerivAt.comp_hasDerivAt (l := center) (f := fun x => (x,z)) r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const _ z))
  obtain ⟨v,hv,hs⟩ := arg_speed hr
  have h (i : Fin 12) := ((row_d i (arg r)).comp r hv).mul_const (cheb (i.val*2) z)
  have he := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h i).div_const 1000000000
  have hw : dr center (r,z) =
      (∑ i : Fin 12, deriv (row i) (arg r)*v*cheb (i.val*2) z) / 1000000000 := by
    apply hd.unique
    apply he.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with t ht
    exact center_formula ht z
  rw [hw, ← hs,← mul_div_assoc,← mul_div_assoc, Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

def radial (T : Box) (i : Fin 12) : Box × Box :=
  let p := eval T.err (rowPoly T i)
  (p.1.byNat 1000000000,p.2.byNat 1000000000)
def angular (Z : Box) (i : Fin 12) := eval Z.err (chebRow Z (i.val*2))

theorem radial_has {T : Box} {t : ℝ} (ht : T.Has t) (i : Fin 12) :
    (radial T i).1.Has (row i t / 1000000000) ∧
    (radial T i).2.Has (deriv (row i) t / 1000000000) := by
  obtain ⟨h,k,_⟩ := (row_spec T i).eval ht.err
  exact ⟨by simpa [radial] using h.byNat (show 0 < 1000000000 by decide),
    by simpa [radial] using k.byNat (show 0 < 1000000000 by decide)⟩

theorem angular_has {Z : Box} {z : ℝ} (hz : Z.Has z) (i : Fin 12) :
    (angular Z i).1.Has (cheb (i.val*2) z) ∧
    (angular Z i).2.Has (deriv (cheb (i.val*2)) z) := by
  obtain ⟨h,k,_⟩ := (chebRow_spec Z (i.val*2)).eval hz.err
  exact ⟨h,k⟩

structure Jet where
  b : Box
  a : Box
  c : Box
deriving Repr

def Jet.Has (J : Jet) (b a c : ℝ) : Prop := J.b.Has b ∧ J.a.Has a ∧ J.c.Has c

def tabulate (T Z : Box) : Jet :=
  let x := radial T
  let y := angular Z
  let u := T.mul (Box.one.sub (T.mul T))
  ⟨sumBox 12 fun i => (x i).1.mul (y i).1, u.mul (sumBox 12 fun i => (x i).2.mul (y i).1),
    sumBox 12 fun i => (x i).1.mul (y i).2⟩

def enclose (T Z : Box) : Jet :=
  let j := tabulate T Z
  ⟨j.b.spread 10000000000,j.a.spread 100000000000,j.c.spread 100000000000⟩

attribute [local irreducible] sumBox eval rowPoly

theorem tabulate_has {r z : ℝ} {T Z : Box} (hr : 0 < r) (ht : T.Has (arg r)) (hz : Z.Has z) :
    (tabulate T Z).Has (center (r,z)) (2*r*(1-r)*dr center (r,z)) (dt center (r,z)) := by
  rw [center_formula hr, radial_formula hr, angular_formula hr]
  simp only [Finset.sum_div,mul_div_right_comm (row _ _),mul_div_right_comm (deriv _ _)]
  refine ⟨?_,?_,?_⟩
  · exact sumBox_has fun i => (radial_has ht i).1.mul (angular_has hz i).1
  · rw [sq]
    exact (ht.mul (Box.one_has.sub (ht.mul ht))).mul
      (sumBox_has fun i => (radial_has ht i).2.mul (angular_has hz i).1)
  · exact sumBox_has fun i => (radial_has ht i).1.mul (angular_has hz i).2

theorem enclose_has {r z : ℝ} {A : Function2} (h : Window A)
    (hr : 0 < r) (hr' : r ≤ 1) (hz : |z| ≤ 1)
    {T Z : Box} (ht : T.Has (arg r)) (hZ : Z.Has z) :
    (enclose T Z).Has (shape A (r,z)) (2*r*(1-r)*dr (shape A) (r,z)) (dt (shape A) (r,z)) := by
  obtain ⟨u,v,w⟩ := h r z hr hr' hz
  rw [mul_sub] at v
  obtain ⟨a,b,c⟩ := tabulate_has hr ht hZ
  exact ⟨a.spread (m := 10000000000) (by norm_num [K]; linarith),
    b.spread (m := 100000000000) (by norm_num [K]; linarith),
    c.spread (m := 100000000000) (by norm_num [K]; linarith)⟩

def argBox (l u d : ℕ) : Box :=
  (Box.bracket (8*l*K/(d+7*l)) (8*u*K/(d+7*u)+1)).root 0

theorem argBox_has {l u d : ℕ} (hd : 0 < d) {r : ℝ}
    (hl : (l:ℝ)/d ≤ r) (hu : r ≤ (u:ℝ)/d) : (argBox l u d).Has (arg r) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hr : 0 ≤ r := le_trans (by positivity) hl
  have hp : 0 ≤ coord r := by delta coord; positivity
  apply Box.Has.root _ (by rw [Nat.cast_zero]; exact mul_nonneg hp (Nat.cast_nonneg _))
  rw [div_le_iff₀ hd'] at hl
  rw [le_div_iff₀ hd'] at hu
  apply Box.bracket_has
  · have he := (Box.round_bounds (8*l*K) (d+7*l) (by omega)).1
    push_cast at he
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < d+7*l by positivity)
    refine he.trans ?_
    delta coord
    rw [mul_right_comm _ (K:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    field_simp
    linarith
  · have he := (Box.round_bounds (8*u*K) (d+7*u) (by omega)).2
    push_cast at he ⊢
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < d+7*u by positivity)
    refine le_trans ?_ he
    delta coord
    rw [mul_right_comm _ (K:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    field_simp
    linarith

end Submission.Lib.CliffordRanges
