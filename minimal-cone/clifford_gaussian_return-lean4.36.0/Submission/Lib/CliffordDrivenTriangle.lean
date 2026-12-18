-- Adapted from: here:o076
import Mathlib
import Submission.Lib.CliffordStripSpeed
import Submission.Lib.CliffordNewton
import Submission.Lib.CliffordStripPrincipal

/-! # The driven linearized equation in (r,q) coordinates

For W = qV, the theorem `equation` gives a second order equation with
explicit principal part, even at the origin. Its quadratic form is bounded
above and below by a diagonal expression in radial and angular directions.
At each edge the missing derivative has an inward drift with a uniform
positive lower bound in absolute value.
-/

open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Data Jet jet read record dr dt)
open Submission.Lib.CliffordProfile (scale)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripSpeed (speedSq_pos)
open Submission.Lib.CliffordStripModel
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordNewton (entries entries_add entries_smul tt dd jet_T jet_D)
noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordDrivenTriangle

variable {A V f : Shape} {t d l : ℝ} {p : Pair} {k : ℕ}

theorem tt_eq (q : ℝ) (X : Jet) :
    tt q X = Cylinder.prod (Cylinder.tAxis q) X := rfl
theorem dd_eq (r q : ℝ) (X : Jet) :
    dd r q X =
      let H := Cylinder.prod (Cylinder.rAxis r) (Cylinder.prod X X)
      tt q ⟨1-H.y,-H.a,-H.b,-H.c,-H.d,-H.e⟩ := rfl
theorem record_eq (l : ℝ) (X : Jet) (r q : ℝ) :
    record l X r q = ![l,r,q,X.y,X.a,X.b,X.c,X.d,X.e] := rfl
theorem read_eq (v : Data) :
    read v = ⟨v 3,v 4,v 5,v 6,v 7,v 8⟩ := rfl

abbrev Cart := ℝ × Data × Data

def addJ (X Y : Jet) (s : ℝ) : Jet :=
  ⟨X.y+s*Y.y,X.a+s*Y.a,X.b+s*Y.b,X.c+s*Y.c,X.d+s*Y.d,X.e+s*Y.e⟩

/-- The jet of −2rA multiplying the variation of T to give that of D. -/
def mv (r : ℝ) (P : Jet) : Jet :=
  Cylinder.prod (Cylinder.rAxis r) ⟨-2*P.y,-2*P.a,-2*P.b,-2*P.c,-2*P.d,-2*P.e⟩

def state (t : ℝ) (A : Shape) (p : Pair) : Cart :=
  (t,record 0 (jet (T A) p) p.1 p.2,record 0 (jet (D A) p) p.1 p.2)
def velocity (r : ℝ) (P W : Jet) (d : ℝ) : Cart :=
  (d, record 0 W 0 0, record 0 (Cylinder.prod (mv r P) W) 0 0)

def square (l r : ℝ) (U Z : Jet) :=
  let n := detN U Z
  let x := (r,U.y,Z.y)
  n.pair n x + bias l r * (n.ax x)^2

def source (l : ℝ) (f : Shape) (r : ℝ) (U Z : Jet) :=
  f (r,U.y) * Real.sqrt (square l r U Z)^3

def opJ (l : ℝ) (f : Shape) (r : ℝ) (Y : Cart) :=
  let U := read Y.2.1
  let Z := read Y.2.2
  (-graph l r U Z) + Y.1 * (source l f r U Z)

def linear (l : ℝ) (f : Shape) (t : ℝ) (A : Shape) (p : Pair) (W : Jet) (d : ℝ) :=
  fderiv ℝ (opJ l f p.1) (state t A p) (velocity p.1 (jet A p) W d)

theorem unscale (ha : ContDiff ℝ ∞ A) (hp : p ∈ domain) :
    detN (jet (T A) p) (jet (D A) p) = scaleN (1+p.1*A p^2) (normal A p) ∧
    cross (detN (jet (T A) p) (jet (D A) p)) (project A p) =
      ⟨1,dr (T A) p,dr (D A) p⟩ := by
  rcases ((abs_nonneg _).trans hp.1).eq_or_lt with h|h
  · obtain ⟨hu,hv⟩ := Scalar.derivative ha p
    simp [detN,cross,jet,hu,hv,scaleN,normal,project,← h]
    ring
  exact Scalar.covectors h ha p.2

theorem square_eq (ha : ContDiff ℝ ∞ A) (hp : p ∈ domain) (l : ℝ) :
    square l p.1 (jet (T A) p) (jet (D A) p) =
      (1+p.1*A p^2)^2 * speedSq l A p := by
  have he := (unscale ha hp).1
  unfold square
  rw [he]
  simp only [scaleN,speedSq,data,Coeff.pair,Coeff.ax,jet]
  ring

theorem opJ_eq (ha : ContDiff ℝ ∞ A) (hp : p ∈ domain) (k : ℕ) (f : Shape) (t : ℝ) :
    opJ (scale k) f p.1 (state t A p) = -(1+p.1*A p^2)^3 * defect k f t A p := by
  have hr := (abs_nonneg _).trans hp.1
  change -graph _ p.1 (jet (T A) p) (jet (D A) p) +
    t * source _ f p.1 (jet (T A) p) (jet (D A) p) = _
  obtain ⟨hn,hc⟩ := unscale ha hp
  rw [graph_eq _ _ _ _ _ _ _ hn hc,← Scalar.bend_eq ha]
  unfold source
  rw [square_eq ha hp,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  delta defect scalar
  simp only [jet,data]
  ring

/-- Quadratic correction in the D-coordinate. -/
def quadratic (r q : ℝ) (W : Jet) :=
  let X := Cylinder.prod (Cylinder.rAxis r) (Cylinder.prod W W)
  tt q ⟨-X.y,-X.a,-X.b,-X.c,-X.d,-X.e⟩

set_option maxHeartbeats 1000000 in
theorem state_path (ha : ContDiff ℝ ∞ A) (hv : ContDiff ℝ ∞ V) (p : Pair) (t d s : ℝ) :
    state (t+s*d) (A+s • V) p =
      state t A p + s • velocity p.1 (jet A p) (jet (T V) p) d +
        s^2 • ((0,0,record 0 (quadratic p.1 p.2 (jet V p)) 0 0) : Cart) := by
  have hs : ContDiff ℝ ∞ (A+s • V) := ha.add (contDiff_const.smul hv)
  have hj : jet (A+s • V) p = addJ (jet A p) (jet V p) s := by
    have h := entries_add (B := s • V) ha (contDiff_const.smul hv) p
    rw [entries_smul hv] at h
    exact congrArg Submission.Lib.CliffordNewton.read h
  unfold state
  rw [jet_T hs,jet_D hs,jet_T ha,jet_D ha,jet_T hv,hj]
  ext i <;> try fin_cases i
  all_goals simp [velocity,record_eq,addJ,tt_eq,dd_eq,Cylinder.rAxis,Cylinder.tAxis,Cylinder.prod,
    mv,quadratic]
  all_goals ring

theorem state_deriv (ha : ContDiff ℝ ∞ A) (hv : ContDiff ℝ ∞ V)
    (p : Pair) (t d : ℝ) :
    HasDerivAt (fun u : ℝ => state (t+u*d) (A+u • V) p)
      (velocity p.1 (jet A p) (jet (T V) p) d) 0 := by
  rw [funext (state_path ha hv p t d)]
  have hi := hasDerivAt_id' (0:ℝ)
  let Q : Cart := (0,0,record 0 (quadratic p.1 p.2 (jet V p)) 0 0)
  have hh := ((hi.smul_const (velocity p.1 (jet A p) (jet (T V) p) d)).const_add
    (state t A p)).add ((hi.pow 2).smul_const Q)
  rw [one_smul,show (2:ℕ) - 1 = 1 by decide,pow_one,mul_zero,zero_mul,zero_smul,add_zero] at hh
  exact hh

set_option maxHeartbeats 2500000 in
theorem opJ_smooth (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A)
    (hp : p ∈ domain) (hpos : 0 < speedSq l A p) (t : ℝ) :
    ContDiffAt ℝ ∞ (opJ l f p.1) (state t A p) := by
  have hg : ContDiff ℝ ∞ (fun Y : Cart => graph l p.1 (read Y.2.1) (read Y.2.2)) := by
    clear hf ha
    simp only [graph,contract,detN,bend,adj,radialForm,zeroth,action,Coeff.shift,
      Coeff.ax,Coeff.pair,Coeff.diff,read_eq]
    fun_prop
  have hq : ContDiff ℝ ∞ (fun Y : Cart => square l p.1 (read Y.2.1) (read Y.2.2)) := by
    clear hf ha
    simp only [square,detN,Coeff.ax,Coeff.pair,read_eq]
    fun_prop
  have hq0 : square l p.1 (read (state t A p).2.1) (read (state t A p).2.2) ≠ 0 := by
    change square l p.1 (jet (T A) p) (jet (D A) p) ≠ 0
    rw [square_eq ha hp]
    have hr := (abs_nonneg _).trans hp.1
    positivity
  have he : ContDiff ℝ ∞ (fun Y : Cart => f (p.1,(read Y.2.1).y)) :=
    by
      apply hf.comp (contDiff_const.prodMk _)
      clear hf ha
      simp only [read_eq]
      fun_prop
  exact hg.contDiffAt.neg.add (contDiffAt_fst.mul
    (he.contDiffAt.mul ((hq.contDiffAt.sqrt hq0).pow 3)))

/-- Differentiating the prescribed equation in the graph coordinates is
valid right up to the boundary. -/
theorem driven (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A) (he : Solves k f t A)
    (hv : Linearized k f t A V d) (hp : p ∈ domain) (hpos : 0 < speedSq (scale k) A p) :
    linear (scale k) f t A p (jet (T V) p) d = 0 := by
  have hc := (opJ_smooth hf ha hp hpos t).differentiableAt (by simp)
  have hz : HasDerivAt (fun u : ℝ => opJ (scale k) f p.1 (state (t+u*d) (A+u • V) p))
      (linear (scale k) f t A p (jet (T V) p) d) 0 := by
    have h := state_deriv ha hv.1.1 p t d
    have hh := hc.hasFDerivAt
    rw [show state t A p = state (t+0*d) (A+(0:ℝ) • V) p by simp] at hh
    have hc' := hh.comp_hasDerivAt 0 h
    rw [zero_mul,add_zero,zero_smul,add_zero] at hc'
    exact hc'
  have hpath : HasDerivAt (fun u : ℝ => (A+u • V) p) (V p) 0 := by
    have h := ((hasDerivAt_id' (0:ℝ)).mul_const (V p)).const_add (A p)
    rw [one_mul] at h
    exact h
  have hb : HasDerivAt (fun u : ℝ => -(1+p.1*(A+u • V) p^2)^3) _ 0 :=
    ((((hpath.pow 2).const_mul p.1).const_add 1).pow 3).neg
  have hr := (abs_nonneg _).trans hp.1
  have hn (s : ℝ) : -(1+p.1*(A+s • V) p^2)^3 ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hh := hz.div hb (hn 0)
  have hh' := hh.congr_of_eventuallyEq (f₁ := fun u => defect k f (t+u*d) (A+u • V) p)
    (.of_forall fun u => by
      rw [Pi.div_apply,opJ_eq (A := A+u • V) (ha.add (contDiff_const.smul hv.1.1)) hp,
        mul_div_cancel_left₀ _ (hn u)])
  have h0 := (hv.2 p hp).symm.trans hh'.deriv
  simp only [zero_smul,zero_mul,add_zero,opJ_eq ha hp,he p hp,mul_zero,sub_zero] at h0
  have hn' : -(1+p.1*A p^2)^3 ≠ 0 := neg_ne_zero.mpr (by positivity)
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right
    (pow_ne_zero _ hn'))).resolve_right hn'

end Submission.Lib.CliffordDrivenTriangle
end

/-! # Principal part of the driven Jacobi equation

The prescribed curvature has no effect on the principal form. In (r,q)
coordinates the form is the sum of a radial contribution, an angular
contribution and a nonnegative square.
-/

open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Data Jet jet read record dr dt)
open Submission.Lib.CliffordProfile (scale)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripSpeed (speedSq_pos)
open Submission.Lib.CliffordStripModel
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordNewton (tt dd jet_T jet_D)
noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordDrivenTriangle

variable {A V f : Shape} {t d l : ℝ} {p : Pair}

def K (r a : ℝ) := 1 + r*a^2
def gap (q a : ℝ) := 1 - q^2*a^4
def ang (q a c : ℝ) := a + 2*q*c
def rad (q b : ℝ) := 2*q*b

def weight (l r : ℝ) := (1-r)*(1-r+l*r)

def principal (l r q a b c C M E : ℝ) :=
  let h := K r a
  let w := weight l r
  4*h*gap q a*(r*C + q*M + r*E + (bias l r + a^2*w)*(r^2*C + r*q*M + q^2*E)) +
    4*h^2*w*(r^2-q^2)*(ang q a c^2*C - ang q a c*rad q b*M + rad q b^2*E)

def atLine (l : ℝ) (f : Shape) (t r q : ℝ) (P W : Jet) (d s : ℝ) :=
  let X := addJ (tt q P) W s
  let Y := addJ (dd r q P) (Cylinder.prod (mv r P) W) s
  (-graph l r X Y) + (t+s*d)*source l f r X Y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem principal_line (l : ℝ) (f : Shape) (t r q : ℝ) (P : Jet) (C M E s : ℝ) :
    let G := atLine l f t r q P ⟨0,0,0,C,M,E⟩ 0
    G s = G 0 + s * principal l r q P.y P.a P.b C M E := by
  simp only [atLine,source,square,graph,contract,radialForm,bend,adj,detN,addJ,
    tt_eq,dd_eq,Cylinder.rAxis,Cylinder.tAxis,Cylinder.prod,mv,bias,principal,K,gap,ang,rad,
    weight,mul_zero,zero_mul,add_zero,zero_add]
  ring

theorem linear_of_line (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A)
    (hp : p ∈ domain) (hpos : 0 < speedSq l A p) (W : Jet) (B : ℝ)
    (h : ∀ s, atLine l f t p.1 p.2 (jet A p) W d s =
        atLine l f t p.1 p.2 (jet A p) W d 0 + s * B) :
    linear l f t A p W d = B := by
  let u := state t A p
  let v := velocity p.1 (jet A p) W d
  have he (s : ℝ) : opJ l f p.1 (u + s • v) =
      atLine l f t p.1 p.2 (jet A p) W d s := by
    have hl : read (u + s • v).2.1 = addJ (jet (T A) p) W s := rfl
    have hr : read (u + s • v).2.2 =
        addJ (jet (D A) p) (Cylinder.prod (mv p.1 (jet A p)) W) s := rfl
    unfold opJ
    rw [hl,hr,jet_T ha,jet_D ha]
    rfl
  have hd := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u
  have hc := (opJ_smooth hf ha hp hpos t).differentiableAt (by simp)
  have hg : HasDerivAt (fun s : ℝ => opJ l f p.1 (u+s • v)) (linear l f t A p W d) 0 := by
    have hh : HasFDerivAt (opJ l f p.1) (fderiv ℝ (opJ l f p.1) u) (u+(0:ℝ) • v) := by
      rw [zero_smul,add_zero]
      exact hc.hasFDerivAt
    rw [one_smul] at hd
    exact hh.comp_hasDerivAt 0 hd
  rw [funext he,funext h] at hg
  have h' := ((hasDerivAt_id' (0:ℝ)).mul_const B).const_add
    (atLine l f t p.1 p.2 (jet A p) W d 0)
  rw [one_mul] at h'
  exact hg.unique h'

theorem parameter_line (l : ℝ) (f : Shape) (t r q : ℝ) (P : Jet) (s : ℝ) :
    let G := atLine l f t r q P ⟨0,0,0,0,0,0⟩ 1
    G s = G 0 + s * source l f r (tt q P) (dd r q P) := by
  simp only [atLine,addJ,Cylinder.prod,mul_zero,add_zero,mul_one]
  ring

def potential (l : ℝ) (f : Shape) (t : ℝ) (A : Shape) (p : Pair) :=
  linear l f t A p ⟨1,0,0,0,0,0⟩ 0
def driftR (l : ℝ) (f : Shape) (t : ℝ) (A : Shape) (p : Pair) :=
  linear l f t A p ⟨0,1,0,0,0,0⟩ 0
def driftQ (l : ℝ) (f : Shape) (t : ℝ) (A : Shape) (p : Pair) :=
  linear l f t A p ⟨0,0,1,0,0,0⟩ 0
def rhs (l : ℝ) (f : Shape) (A : Shape) (p : Pair) :=
  -source l f p.1 (jet (T A) p) (jet (D A) p)
def matrix (l : ℝ) (A : Shape) (p : Pair) :=
  principal l p.1 p.2 (A p) (dr A p) (dt A p)

theorem decompose (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A)
    (hp : p ∈ domain) (hpos : 0 < speedSq l A p) (t : ℝ) (W : Jet) (d : ℝ) :
    linear l f t A p W d =
      potential l f t A p * W.y + driftR l f t A p * W.a + driftQ l f t A p * W.b +
        matrix l A p W.c W.d W.e - d * rhs l f A p := by
  have h₁ : linear l f t A p ⟨0,0,0,W.c,W.d,W.e⟩ 0 = matrix l A p W.c W.d W.e :=
    linear_of_line hf ha hp hpos _ _ (principal_line l f t p.1 p.2 (jet A p) W.c W.d W.e)
  have h₂ : linear l f t A p ⟨0,0,0,0,0,0⟩ 1 = -rhs l f A p := by
    rw [rhs,neg_neg,jet_T ha,jet_D ha]
    exact linear_of_line hf ha hp hpos _ _ (parameter_line l f t p.1 p.2 (jet A p))
  let v := velocity p.1 (jet A p)
  have he : v W d =
      W.y • v ⟨1,0,0,0,0,0⟩ 0 + W.a • v ⟨0,1,0,0,0,0⟩ 0 + W.b • v ⟨0,0,1,0,0,0⟩ 0 +
        v ⟨0,0,0,W.c,W.d,W.e⟩ 0 + d • v ⟨0,0,0,0,0,0⟩ 1 := by
    ext i <;> try fin_cases i
    all_goals simp [v,velocity,record_eq,Cylinder.prod]
    all_goals ring
  dsimp only [v] at he
  unfold potential driftR driftQ
  unfold linear at h₁ h₂ ⊢
  rw [he,map_add,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,h₁,h₂]
  simp only [smul_eq_mul]
  ring

/-- The linear PDE on qV, with explicit principal part, for use at the
derivative peaks. -/
theorem equation {m : ℕ} {c : ℝ} (hm : 1 ≤ m) (hc : 0 < c)
    (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A) (hw : Margins c A)
    (he : Solves m f t A) (hv : Linearized m f t A V d) (hp : p ∈ domain) :
    let l := scale m
    let W := jet (T V) p
    potential l f t A p * W.y + driftR l f t A p * W.a + driftQ l f t A p * W.b +
      matrix l A p W.c W.d W.e = d * rhs l f A p := by
  have hscale : 0 ≤ scale m := inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hm))
  have hpos := speedSq_pos hscale hc ha hw hp
  have h := driven hf ha he hv hp hpos
  rw [decompose hf ha hp hpos,sub_eq_zero] at h
  exact h

end Submission.Lib.CliffordDrivenTriangle
end

/-! # Inward drift on the boundary of the triangle

For the two sides and the rim, the variations of the conormal length in
the normal direction vanish. This leaves an explicit first-order term
independent of the prescription, even at the three vertices.
-/

open Set
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Jet jet dr dt)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripSpeed (speedSq_pos)
open Submission.Lib.CliffordStripModel
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordNewton (tt dd jet_T jet_D)
noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordDrivenTriangle

variable {A f : Shape} {t l r q : ℝ} {p : Pair}

def length (l r q : ℝ) (P : Jet) := square l r (tt q P) (dd r q P)

def sideSlope (l r q : ℝ) (P : Jet) := 8 * length l r q P
def rimSlope (l q : ℝ) (P : Jet) := -2 * (1+l) * K 1 P.y * length l 1 q P

set_option maxRecDepth 5000
set_option maxHeartbeats 10000000 in
theorem side_line (l : ℝ) (f : Shape) (t r : ℝ) (P : Jet) (s j : ℝ)
    (hj : j = 1 ∨ j = -1) :
    let G := atLine l f t r (j*r) P ⟨0,1,-j,0,0,0⟩ 0
    G s = G 0 + s * sideSlope l r (j*r) P := by
  have he (u : ℝ) :
      square l r (addJ (tt (j*r) P) ⟨0,1,-j,0,0,0⟩ u)
        (addJ (dd r (j*r) P) (Cylinder.prod (mv r P) ⟨0,1,-j,0,0,0⟩) u) =
        length l r (j*r) P := by
    rcases hj with rfl|rfl <;>
      simp only [square,length,detN,addJ,tt_eq,dd_eq,Cylinder.rAxis,Cylinder.tAxis,
        Cylinder.prod,mv,Coeff.pair,Coeff.ax] <;> ring
  simp only [atLine,source,he,sideSlope]
  rcases hj with rfl|rfl <;>
    simp only [graph,contract,radialForm,bend,adj,detN,addJ,tt_eq,dd_eq,Cylinder.rAxis,
      Cylinder.tAxis,Cylinder.prod,mv,length,square,zeroth,action,Coeff.pair,Coeff.ax,
      Coeff.diff,Coeff.shift,mul_zero,zero_mul,add_zero,zero_add] <;> ring

set_option maxHeartbeats 5000000 in
theorem rim_line (l : ℝ) (f : Shape) (t q : ℝ) (P : Jet) (s : ℝ) :
    let G := atLine l f t 1 q P ⟨0,1,0,0,0,0⟩ 0
    G s = G 0 + s * rimSlope l q P := by
  have he (u : ℝ) :
      square l 1 (addJ (tt q P) ⟨0,1,0,0,0,0⟩ u)
        (addJ (dd 1 q P) (Cylinder.prod (mv 1 P) ⟨0,1,0,0,0,0⟩) u) =
        length l 1 q P := by
    simp only [square,length,detN,addJ,tt_eq,dd_eq,Cylinder.rAxis,Cylinder.tAxis,
      Cylinder.prod,mv,Coeff.pair,Coeff.ax,bias]
    ring
  simp only [atLine,source,he,rimSlope]
  simp only [graph,contract,radialForm,bend,adj,detN,addJ,tt_eq,dd_eq,Cylinder.rAxis,
    Cylinder.tAxis,Cylinder.prod,mv,length,square,zeroth,action,Coeff.pair,Coeff.ax,
    Coeff.diff,Coeff.shift,bias,drift,extra,K,mul_zero,zero_mul,add_zero,zero_add]
  ring

end Submission.Lib.CliffordDrivenTriangle
end

open Set
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Jet jet dr dt)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripSpeed (speedSq_pos)
open Submission.Lib.CliffordStripModel
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordNewton (tt dd jet_T jet_D)
noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordDrivenTriangle

variable {A f : Shape} {t l r q : ℝ} {p : Pair}

theorem length_split (l r q : ℝ) (P : Jet) :
    r * length l r q P =
      K r P.y * (r * gap q P.y + (r^2-q^2) * ang q P.y P.b^2 +
        weight l r * K r P.y * (q * ang q P.y P.b + r * rad q P.a)^2) := by
  simp only [length,square,tt_eq,dd_eq,detN,Cylinder.tAxis,Cylinder.rAxis,Cylinder.prod,
    Coeff.pair,Coeff.ax,bias,K,gap,weight,rad,ang]
  ring

theorem determinant (l r q : ℝ) (P : Jet) :
    let B := principal l r q P.y P.a P.b
    B 1 0 0 * B 0 0 1 - (B 0 1 0)^2 =
      16 * K r P.y^2 * gap q P.y * weight l r * (r^2-q^2) * length l r q P := by
  have he : length l r q P =
      K r P.y * (gap q P.y + r*ang q P.y P.b^2 + r*rad q P.a^2 +
        2*q*ang q P.y P.b*rad q P.a +
        (bias l r + P.y^2 * weight l r)*(r*rad q P.a + q*ang q P.y P.b)^2) := by
    simp only [length,square,tt_eq,dd_eq,detN,Cylinder.tAxis,Cylinder.rAxis,Cylinder.prod,
      Coeff.pair,Coeff.ax,bias,K,gap,weight,rad,ang]
    ring
  have hi : 1+r*(bias l r + P.y^2 * weight l r) = K r P.y * weight l r := by
    delta weight bias K
    ring
  simp only [he,principal]
  linear_combination (16 * K r P.y^2 * gap q P.y^2 * (r^2-q^2)) * hi

def radialAngular (l r q a X Y : ℝ) :=
  (r^2-q^2)*Y^2 + K r a * weight l r * (r*X+q*Y)^2

theorem principal_lower_square (l r q a b c X Y : ℝ) :
    r * principal l r q a b c (X^2) (2*X*Y) (Y^2) =
      4*K r a*gap q a*radialAngular l r q a X Y +
        4*r*K r a^2*weight l r*(r^2-q^2)*(ang q a c*X-rad q b*Y)^2 := by
  delta principal radialAngular K weight bias
  ring

theorem principal_upper_square (l r q : ℝ) (P : Jet) (X Y : ℝ) :
    let N := radialAngular l r q P.y X Y
    let J := ang q P.y P.b
    r * (4 * length l r q P * N - r * principal l r q P.y P.a P.b (X^2) (2*X*Y) (Y^2)) =
      4 * K r P.y * ((r^2-q^2)*J*Y +
        weight l r * K r P.y * (q*J+r*rad q P.a)*(r*X+q*Y))^2 := by
  dsimp only
  rw [principal_lower_square,mul_sub,← mul_assoc r, mul_left_comm r 4, length_split]
  delta radialAngular
  ring

theorem geometric_bounds (hl : 0 ≤ l) (hp : (r,q) ∈ domain) :
    0 ≤ r ∧ 0 ≤ r^2-q^2 ∧ 0 ≤ weight l r := by
  obtain ⟨hq,hr⟩ : |q| ≤ r ∧ r ≤ 1 := hp
  have h := (abs_nonneg _).trans hq
  have hsq := pow_le_pow_left₀ (abs_nonneg q) hq 2
  rw [sq_abs] at hsq
  have hs := sub_nonneg.mpr hr
  exact ⟨h, sub_nonneg.mpr hsq, mul_nonneg hs (add_nonneg hs (mul_nonneg hl h))⟩

theorem length_bound (hl : 0 ≤ l) (hp : (r,q) ∈ domain)
    (P : Jet) (hP : |q| * P.y^2 ≤ 1-1/100) :
    0.0199 ≤ K r P.y * gap q P.y ∧ K r P.y * gap q P.y ≤ length l r q P := by
  obtain ⟨hr,hb,hw⟩ := geometric_bounds hl hp
  have hg : 0.0199 ≤ gap q P.y := by
    exact (show (0.0199:ℝ) ≤ 199/10000 by norm_num).trans
      (Submission.Lib.CliffordStripPrincipal.margin (p := P) hP)
  have hk : 1 ≤ K r P.y := le_add_of_nonneg_right (by positivity)
  have hk' := zero_le_one.trans hk
  refine ⟨hg.trans (le_mul_of_one_le_left (by linarith) hk),?_⟩
  rcases hr.eq_or_lt with he|hr
  · have hq : |q| ≤ r := hp.1
    have e : q = 0 := abs_nonpos_iff.mp (hq.trans he.ge)
    simp [← he,e,K,gap,length,square,tt_eq,dd_eq,detN,Cylinder.tAxis,Cylinder.rAxis,Cylinder.prod,
      Coeff.pair,Coeff.ax]
  apply le_of_mul_le_mul_left _ hr
  rw [length_split,mul_left_comm r]
  apply mul_le_mul_of_nonneg_left _ hk'
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem ellipticity (hl : 0 ≤ l) (hp : (r,q) ∈ domain)
    (P : Jet) (hP : |q| * P.y^2 ≤ 1-1/100) (X Y : ℝ) :
    let N := radialAngular l r q P.y X Y
    let B := r * principal l r q P.y P.a P.b (X^2) (2*X*Y) (Y^2)
    0.0796*N ≤ B ∧ B ≤ 4 * length l r q P * N := by
  obtain ⟨hr,hb,hw⟩ := geometric_bounds hl hp
  have hk : 0 ≤ K r P.y := by unfold K; positivity
  dsimp only
  constructor
  · rw [principal_lower_square]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    apply mul_le_mul_of_nonneg_right _ (by unfold radialAngular; positivity)
    linarith only [(length_bound hl hp P hP).1]
  rcases hr.eq_or_lt with he|hr
  · have hq : |q| ≤ r := hp.1
    have e : q = 0 := abs_nonpos_iff.mp (hq.trans he.ge)
    simp [← he,e,radialAngular]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hr
  rw [principal_upper_square]
  positivity

theorem side_drift (hl : 0 ≤ l) (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A)
    (hw : Margins (1/100) A) (t : ℝ) {j : ℝ} (hj : j = 1 ∨ j = -1)
    (hp : (r,j*r) ∈ domain) :
    driftR l f t A (r,j*r) - j * driftQ l f t A (r,j*r) =
      8 * length l r (j*r) (jet A (r,j*r)) ∧
    0.1592 ≤ driftR l f t A (r,j*r) - j * driftQ l f t A (r,j*r) := by
  have hs := speedSq_pos hl (by norm_num) ha hw hp
  have he : linear l f t A (r,j*r) ⟨0,1,-j,0,0,0⟩ 0 =
      sideSlope l r (j*r) (jet A (r,j*r)) :=
    linear_of_line hf ha hp hs _ _ (fun s => side_line l f t r _ s j hj)
  rw [decompose hf ha hp hs] at he
  simp only [mul_zero,mul_one,zero_add,zero_mul,mul_neg,add_zero,sub_zero,
    matrix,principal,sideSlope] at he
  rw [← sub_eq_add_neg,mul_comm (driftQ _ _ _ _ _) j] at he
  have h := length_bound hl hp (jet A (r,j*r)) (hw.upper _ hp)
  exact ⟨he,by rw [he]; linarith [h.1.trans h.2]⟩

theorem rim_drift (hl : 0 ≤ l) (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A)
    (hw : Margins (1/100) A) (t : ℝ) (hp : (1,q) ∈ domain) :
    driftR l f t A (1,q) = -2*(1+l)*K 1 (A (1,q))*length l 1 q (jet A (1,q)) ∧
      driftR l f t A (1,q) ≤ -0.0398 := by
  have hs := speedSq_pos hl (by norm_num) ha hw hp
  have he : driftR l f t A (1,q) = -2*(1+l)*K 1 (A (1,q))*length l 1 q (jet A (1,q)) :=
    linear_of_line hf ha hp hs _ _ (rim_line l f t q (jet A (1,q)))
  refine ⟨he,?_⟩
  have h := length_bound hl hp (jet A (1,q)) (hw.upper _ hp)
  have hk : 1 ≤ K 1 (A (1,q)) := le_add_of_nonneg_right (by positivity)
  have hh : 0.0199 ≤ (1+l)*K 1 (A (1,q))*length l 1 q (jet A (1,q)) :=
    (h.1.trans h.2).trans (le_mul_of_one_le_left (by linarith [h.1.trans h.2])
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hl) hk))
  rw [he]
  linarith only [hh]

end Submission.Lib.CliffordDrivenTriangle
end
