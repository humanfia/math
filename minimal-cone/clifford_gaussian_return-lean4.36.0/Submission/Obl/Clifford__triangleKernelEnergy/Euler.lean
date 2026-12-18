import Submission.Lib.CliffordWindow

/-! # Euler identity in the fixed triangle strip

The divergence is computed off shell. This permits differentiating the
identity in a parameter even when only the base graph is a solution.
The two axis derivatives of the area are recorded separately. -/

open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle.Cylinder
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordWindow hiding strip
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__triangleKernelEnergy.Euler

def weight (r : ℝ) := r * rho r

def M (b : Function2) (p : ℝ × ℝ) :=
  area (radial 0 p.1) p.2 (b p) (dr b p) (dt b p)

def X (b : Function2) (p : ℝ × ℝ) :=
  weight p.1 * radial 0 p.1 * p.2^2 * (1+b p^2)^2 * dr b p

def Y (b : Function2) (p : ℝ × ℝ) :=
  weight p.1 * 2 * p.2 * (1+b p^2) * (1-p.2^2) * (b p+2*p.2*dt b p)

def S (b : Function2) (p : ℝ × ℝ) :=
  weight p.1 * source (radial 0 p.1) p.2 (b p) (dr b p) (dt b p)

def fluxR (b : Function2) (p : ℝ × ℝ) := X b p / √(M b p)
def fluxZ (b : Function2) (p : ℝ × ℝ) := Y b p / √(M b p)

def first (b v : Function2) (p : ℝ × ℝ) :=
  (S b p * v p + X b p * dr v p + Y b p * dt v p) / √(M b p)

variable {b v : ℝ × ℝ → ℝ} {r z : ℝ}

theorem weight_radial (hr : r < 1) :
    HasDerivAt (fun x => weight x * radial 0 x) (weight r * driftR 0 r) r := by
  have x := hasDerivAt_id' r
  have u := x.const_sub 1
  have t := u.const_mul 2
  have h : 1-r ≠ 0 := by linarith
  have e := (t.inv (by dsimp; positivity)).neg.exp
  have w := x.fun_mul (e.fun_div (t.fun_pow 3) (by dsimp; positivity))
  have B := (((x.fun_pow 2).const_mul 4).fun_mul u).fun_mul (u.fun_add (x.const_mul 0))
  apply (w.fun_mul B).congr_deriv
  dsimp only [weight,rho,driftR,Pi.neg_apply,Pi.inv_apply]
  field_simp
  ring

theorem dR (hb : DifferentiableAt ℝ b (r,z)) :
    HasDerivAt (fun t => b (t,z)) (dr b (r,z)) r :=
  hb.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r z))

theorem dZ (hb : DifferentiableAt ℝ b (r,z)) :
    HasDerivAt (fun t => b (r,t)) (dt b (r,z)) z :=
  hb.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z r).prodMk (hasDerivAt_id' z))

theorem cross {p : ℝ × ℝ} (hb : ContDiffAt ℝ ∞ b p) :
    dt (dr b) p = dr (dt b) p := by
  have hd := (hb.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hs := hb.isSymmSndFDerivAt (by simp)
  unfold dt dr
  rw [fderiv_clm_apply hd (differentiableAt_const _),fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hs.eq (0,1) (1,0)

def halfR (r z : ℝ) (p : Jet) :=
  let h := 1+p.y^2
  halfDeriv 0 r*z^2*h^2*p.a^2 + source (radial 0 r) z p.y p.a p.b * p.a +
    radial 0 r*z^2*h^2*p.a*p.c + 2*z*h*(1-z^2)*(p.y+2*z*p.b)*p.d/2

def halfZ (r z : ℝ) (p : Jet) :=
  let h := 1+p.y^2
  let v := p.y+2*z*p.b
  h*(-z*v^2+(1-z^2)*v*2*p.b-z*p.y^4)+radial 0 r*z*h^2*p.a^2+
    source (radial 0 r) z p.y p.a p.b * p.b + radial 0 r*z^2*h^2*p.a*p.d/2 +
    2*z*h*(1-z^2)*v*p.e

def xR (r z : ℝ) (p : Jet) :=
  let h := 1+p.y^2
  driftR 0 r*z^2*h^2*p.a+radial 0 r*z^2*(4*h*p.y*p.a^2+h^2*p.c)

def yZ (z : ℝ) (p : Jet) :=
  let h := 1+p.y^2
  let v := p.y+2*z*p.b
  2*h*(1-3*z^2)*v + 4*z*p.y*p.b*(1-z^2)*v + 2*z*h*(1-z^2)*(3*p.b+2*z*p.e)

theorem axesR (hr : r < 1) (hb : ContDiffAt ℝ ∞ b (r,z)) :
    HasDerivAt (fun t => X b (t,z)) (weight r * xR r z (jet b (r,z))) r ∧
    HasDerivAt (fun t => M b (t,z)) (2 * halfR r z (jet b (r,z))) r := by
  have x := hasDerivAt_id' r
  have u := x.const_sub 1
  have B := (((x.fun_pow 2).const_mul 4).fun_mul u).fun_mul (u.fun_add (x.const_mul 0))
  have y := dR (hb.differentiableAt (by simp))
  have a := dR (b := dr b) (diff_D hb (1,0))
  have c := dR (b := dt b) (diff_D hb (0,1))
  have h := (y.fun_pow 2).const_add 1
  have v := y.fun_add (c.const_mul (2*z))
  have e := (((weight_radial hr).mul_const (z^2)).fun_mul (h.fun_pow 2)).fun_mul a
  have m := (h.fun_mul ((((v.fun_pow 2).const_mul (1-z^2)).add_const 1).fun_sub
    ((y.fun_pow 4).const_mul (z^2)))).fun_add
    (((B.mul_const (z^2)).fun_mul (h.fun_pow 2)).fun_mul (a.fun_pow 2))
  refine ⟨e.congr_deriv ?_,m.congr_deriv ?_⟩
  · dsimp only [xR,jet]
    ring
  · dsimp only [halfR,jet,source,halfDeriv,radial]
    rw [cross hb]
    ring

theorem axesZ (hb : ContDiffAt ℝ ∞ b (r,z)) :
    HasDerivAt (fun t => Y b (r,t)) (weight r * yZ z (jet b (r,z))) z ∧
    HasDerivAt (fun t => M b (r,t)) (2 * halfZ r z (jet b (r,z))) z := by
  have t := hasDerivAt_id' z
  have y := dZ (hb.differentiableAt (by simp))
  have a := dZ (b := dr b) (diff_D hb (1,0))
  have c := dZ (b := dt b) (diff_D hb (0,1))
  have h := (y.fun_pow 2).const_add 1
  have w := (t.fun_pow 2).const_sub 1
  have v := y.fun_add ((t.const_mul 2).fun_mul c)
  have e := ((((t.const_mul (weight r*2)).fun_mul h).fun_mul w).fun_mul v)
  have m := (h.fun_mul (((w.fun_mul (v.fun_pow 2)).add_const 1).fun_sub
    ((t.fun_pow 2).fun_mul (y.fun_pow 4)))).fun_add
    ((((t.fun_pow 2).const_mul (radial 0 r)).fun_mul (h.fun_pow 2)).fun_mul (a.fun_pow 2))
  refine ⟨e.congr_deriv ?_,m.congr_deriv ?_⟩
  · dsimp only [yZ,jet]
    ring
  · dsimp only [halfZ,jet,source]
    rw [cross hb]
    ring

theorem flux_smooth {p : ℝ × ℝ} (hr : p.1 < 1) (hb : ContDiffAt ℝ ∞ b p)
    (hm : 0 < M b p) :
    ContDiffAt ℝ ∞ (fluxR b) p ∧ ContDiffAt ℝ ∞ (fluxZ b) p := by
  have ha : ContDiffAt ℝ ∞ (dr b) p :=
    (hb.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hc : ContDiffAt ℝ ∞ (dt b) p :=
    (hb.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hw : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => weight q.1) p := by
    have hn : 2*(1-p.1) ≠ 0 := by linarith
    have ht := pow_ne_zero 3 hn
    unfold weight rho
    fun_prop
  have hs : ContDiffAt ℝ ∞ (fun q => √(M b q)) p :=
    (show ContDiffAt ℝ ∞ (M b) p by unfold M area radial; fun_prop).sqrt hm.ne'
  have hX : ContDiffAt ℝ ∞ (X b) p := by unfold X radial; fun_prop
  have hY : ContDiffAt ℝ ∞ (Y b) p := by unfold Y; fun_prop
  exact ⟨hX.div hs (Real.sqrt_pos.mpr hm).ne',hY.div hs (Real.sqrt_pos.mpr hm).ne'⟩

theorem quotient {x u w : ℝ} {f g : ℝ → ℝ}
    (hf : HasDerivAt f u x) (hg : HasDerivAt g (2*w) x) (h : 0 < g x) :
    HasDerivAt (fun t => f t / √(g t)) ((u*g x - f x*w)/(g x * √(g x))) x := by
  have ht := Real.sqrt_pos.mpr h
  refine (hf.fun_div (hg.sqrt h.ne') ht.ne').congr_deriv ?_
  rw [Real.sq_sqrt h.le]
  field_simp
  linear_combination u * Real.sq_sqrt h.le

def defect (b : Function2) (p : ℝ × ℝ) :=
  weight p.1 * (p.2 * (1 + b p ^ 2)) * op 0 p.1 p.2 (jet b p) / (M b p * √(M b p))

theorem algebra (b : Function2) (r z : ℝ) :
    let p := (r,z)
    let J := jet b p
    (weight r * xR r z J * M b p - X b p * halfR r z J) +
    (weight r * yZ z J * M b p - Y b p * halfZ r z J) =
    S b p * M b p - weight r * (z*(1+b p^2)) * op 0 r z J := by
  intro p J
  have he := euler_eq (radial 0 r) (driftR 0 r) (halfDeriv 0 r) z r J
  change _ = -(z*(1+b p^2)) * op 0 r z J at he
  rw [show S b p * M b p - weight r * (z*(1+b p^2)) * op 0 r z J =
    S b p * M b p + weight r * (-(z*(1+b p^2)) * op 0 r z J) by ring, ← he]
  dsimp only [M,S,X,Y,xR,yZ,halfR,halfZ,euler,J,jet,p]
  ring

theorem divergence (hr : r < 1) (hb : ContDiffAt ℝ ∞ b (r,z))
    (hm : 0 < M b (r,z)) :
    dr (fluxR b) (r,z) + dt (fluxZ b) (r,z) =
    S b (r,z) / √(M b (r,z)) - defect b (r,z) := by
  obtain ⟨hR,hZ⟩ := flux_smooth hr hb hm
  obtain ⟨hx,hmr⟩ := axesR hr hb
  obtain ⟨hy,hmz⟩ := axesZ hb
  rw [(dR (hR.differentiableAt (by simp))).unique (quotient hx hmr hm),
      (dZ (hZ.differentiableAt (by simp))).unique (quotient hy hmz hm)]
  rw [← add_div,algebra,sub_div]
  congr 1
  have ht := Real.sqrt_pos.mpr hm
  field_simp

theorem product (hr : r < 1) (hb : ContDiffAt ℝ ∞ b (r,z))
    (hm : 0 < M b (r,z)) (hv : DifferentiableAt ℝ v (r,z)) :
    dr (fluxR b * v) (r,z) + dt (fluxZ b * v) (r,z) =
      first b v (r,z) - defect b (r,z) * v (r,z) := by
  obtain ⟨hR,hZ⟩ := flux_smooth hr hb hm
  have f := hR.differentiableAt (by simp)
  have g := hZ.differentiableAt (by simp)
  rw [(dR (f.mul hv)).unique ((dR f).fun_mul (dR hv)),
    (dZ (g.mul hv)).unique ((dZ g).fun_mul (dZ hv))]
  dsimp only [first]
  conv_lhs =>
    arg 1; arg 2; arg 1; unfold fluxR
  conv_lhs =>
    arg 2; arg 2; arg 1; unfold fluxZ
  linear_combination v (r,z) * divergence hr hb hm

end Submission.Obl.Clifford__triangleKernelEnergy.Euler
