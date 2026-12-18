import Submission.Lib.CliffordTip
import Submission.Lib.CliffordSquare

/-! # Radial response in the square coordinates at Gaussian scale -/

open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordTriangle.Cylinder (jet_prod jet_congr jet_comp jet_fst jet_snd)
open Submission.Lib.CliffordSquare
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordStripTrials (Margins domain)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSliceFit

variable {A B f g : ℝ × ℝ → ℝ} {r x z : ℝ} {p : ℝ × ℝ}

def Represents (A f : ℝ × ℝ → ℝ) : Prop := ∀ r z, A (r,r*z) = f (r,z^2)

theorem represent (ha : ContDiff ℝ ∞ A) (he : ∀ r q, A (r,-q) = A (r,q)) :
    ∃ f, ContDiff ℝ ∞ f ∧ Represents A f := by
  let G (p : ℝ × ℝ × ℝ) := A (p.2.1,p.2.1*p.1)
  have hG : ContDiff ℝ ∞ G := by dsimp [G]; fun_prop
  obtain ⟨w,hw,hw'⟩ := Submission.Lib.CliffordEven.Seeley.evenFactorization G hG
    (by intro a b y; simp only [G,mul_neg,he])
  exact ⟨_,hw.comp (contDiff_snd.prodMk (contDiff_fst.prodMk (contDiff_const (c := 0)))),
    fun r z => hw' z r 0⟩

def E (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := eqn 1 0 p.1 p.2 (jet f p)

def weight (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  h p.1 (f p)^2 * N p.1 p.2 (f p) (f p + 4*p.2*dt f p)

theorem weight_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (weight f) := by
  have ht := dt_smooth hf
  delta weight N gap h
  fun_prop

theorem weight_pos (hm : Represents A f) (hw : Window A) (hr : r ∈ I) (hx : x ∈ I) :
    0 < weight f (r,x) := by
  have hs := Real.sq_sqrt hx.1
  have hp : (r,r*√x) ∈ domain := by
    refine ⟨?_,hr.2⟩
    dsimp
    rw [abs_mul,abs_of_nonneg hr.1,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right hr.1 (Real.sqrt_le_one.mpr hx.2)
  have hu := Submission.Lib.CliffordWindowBounds.upper hw hp.2 hp.1
  change |r*√x| * A (r,r*√x) ^ 2 ≤ 993/1000 at hu
  rw [hm r,hs] at hu
  have h₁ : (|r*√x| * f (r,x) ^ 2)^2 < 1 := by
    have hh := pow_le_pow_left₀ (by positivity) hu 2
    linarith
  rw [mul_pow,sq_abs,mul_pow,hs] at h₁
  have hg : 0 < gap r x (f (r,x)) := by delta gap; nlinarith
  exact mul_pos (sq_pos_of_pos (h_pos hr _))
    (add_pos_of_pos_of_nonneg hg (mul_nonneg (mul_nonneg hr.1 (sub_nonneg.mpr hx.2))
      (sq_nonneg _)))

theorem jet_shape (hf : ContDiff ℝ ∞ f) (hm : Represents A f)
    {a : ℝ} (ha : 0 < a) (z : ℝ) :
    jet (shape A) (a^2,z) = adapt a z (jet f (a^2,z^2)) := by
  open Submission.Lib.CliffordTriangle.Cylinder in
    have hs : shape A = fun p => rootCoord p * even f p := by
      funext p
      exact congrArg (√p.1 * ·) (hm _ _)
    have hc : ContDiff ℝ ∞ (even f) := hf.comp (contDiff_fst.prodMk (contDiff_snd.pow 2))
    have hq : ContDiffAt ℝ ∞ rootCoord (a^2,z) := contDiffAt_fst.sqrt (by dsimp; positivity)
    rw [hs,jet_prod hq hc.contDiffAt,jet_root ha,even_jet hf.contDiffAt]
    simp only [Submission.Lib.CliffordTriangle.Cylinder.prod,adapt,scaled,Jet.mk.injEq]
    refine ⟨by ring,?_,?_,?_,?_,?_⟩ <;> field_simp <;> ring

def bumpJet (P : Jet) (t : ℝ) : Jet := ⟨P.y,P.a,P.b,P.c+t,P.d,P.e⟩

theorem response (f : ℝ × ℝ → ℝ) (r x t : ℝ) :
    eqn 1 0 r x (bumpJet (jet f (r,x)) t) =
      E f (r,x) + 4*r^2*(1-r)^2 * weight f (r,x)*t := by
  rw [E,CliffordSquare.principal,CliffordSquare.principal]
  simp only [bumpJet,CliffordSquare.coeff,symbol,weight,jet]
  delta K
  ring

theorem lift_response (hf : ContDiff ℝ ∞ f) (hm : Represents A f)
    (hr : 0 < r) (z t : ℝ) :
    op 0 r z (bumpJet (jet (shape A) (r,z)) (√r*t)) =
      -(z*√r) * (E f (r,z^2) + 4*r^2*(1-r)^2 * weight f (r,z^2)*t) := by
  obtain ⟨a,ha,rfl⟩ : ∃ a : ℝ, 0 < a ∧ r = a^2 :=
    ⟨_,Real.sqrt_pos.mpr hr,(Real.sq_sqrt hr.le).symm⟩
  rw [Real.sqrt_sq ha.le,jet_shape hf hm ha,← response]
  have e (P : Jet) : bumpJet (adapt a z P) (a*t) = adapt a z (bumpJet P t) := by
    simp only [adapt,scaled,bumpJet,Jet.mk.injEq]
    exact ⟨trivial,trivial,trivial,by field_simp; ring,trivial,trivial⟩
  rw [e,equation ha.ne']

theorem dr_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    dr (f+g) = dr f + dr g := by
  ext p
  delta dr
  rw [fderiv_add (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

theorem dt_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    dt (f+g) = dt f + dt g := by
  ext p
  delta dt
  rw [fderiv_add (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

def plus (P Q : Jet) : Jet := ⟨P.y+Q.y,P.a+Q.a,P.b+Q.b,P.c+Q.c,P.d+Q.d,P.e+Q.e⟩

theorem jet_sum (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) :
    jet (f+g) p = plus (jet f p) (jet g p) := by
  have hd (v : ℝ × ℝ) :
      (fun y => fderiv ℝ (f+g) y v) =ᶠ[𝓝 p] fun y =>
        fderiv ℝ f y v + fderiv ℝ g y v := by
    filter_upwards [Submission.Lib.CliffordTriangle.Cylinder.nearby hf,
      Submission.Lib.CliffordTriangle.Cylinder.nearby hg] with y hy hz
    rw [fderiv_add hy hz]
    rfl
  have ht : dt (f+g) =ᶠ[𝓝 p] dt f + dt g := hd _
  have hr : dr (f+g) =ᶠ[𝓝 p] dr f + dr g := hd _
  have he₁ := hr.fderiv_eq (𝕜 := ℝ)
  have he₂ := ht.fderiv_eq (𝕜 := ℝ)
  have d1 : DifferentiableAt ℝ (dr f) p := (d_smooth hf _).differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ (dr g) p := (d_smooth hg _).differentiableAt (by simp)
  have d3 : DifferentiableAt ℝ (dt f) p := (d_smooth hf _).differentiableAt (by simp)
  have d4 : DifferentiableAt ℝ (dt g) p := (d_smooth hg _).differentiableAt (by simp)
  rw [fderiv_add d1 d2] at he₁
  rw [fderiv_add d3 d4] at he₂
  simp only [jet,plus,Jet.mk.injEq,hr.eq_of_nhds,ht.eq_of_nhds,Pi.add_apply]
  refine ⟨trivial,trivial,trivial,?_,?_,?_⟩
  · exact congrArg (fun w : ℝ × ℝ →L[ℝ] ℝ => w (1,0)) he₁
  · have hu := DFunLike.congr_fun he₁ (0,1)
    have hv := DFunLike.congr_fun he₂ (1,0)
    change dt (dr (f+g)) p = dt (dr f) p + dt (dr g) p at hu
    change dr (dt (f+g)) p = dr (dt f) p + dr (dt g) p at hv
    rw [hu,hv]
    ring
  · exact congrArg (fun w : ℝ × ℝ →L[ℝ] ℝ => w (0,1)) he₂

end Submission.Lib.CliffordSliceFit
