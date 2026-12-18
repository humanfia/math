import Submission.Lib.CliffordSliceFit.Jet

/-! # The value and first derivative of the residual on the rim -/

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

abbrev Args := (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)

def eval (v : Args) :=
  eqn 1 0 v.1.1 v.1.2 ⟨v.2.1.1,v.2.1.2,v.2.2.1,0,0,v.2.2.2⟩

set_option maxHeartbeats 900000 in
theorem eval_smooth : ContDiff ℝ ∞ eval := by
  delta eval eqn expand base mass P N h gap K D H
  fun_prop

def state (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Args :=
  (p,(f p,dr f p),dt f p,dt (dt f) p)

theorem state_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (state f) :=
  contDiff_id.prodMk ((hf.prodMk (dr_smooth hf)).prodMk
    ((dt_smooth hf).prodMk (dt_smooth (dt_smooth hf))))

def high (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  4*p.1^2 * weight f p * dr (dr f) p -
  8*p.1^2*p.2*(1-p.2)*h p.1 (f p)^2*(f p + 4*p.2*dt f p)*(f p+2*p.1*dr f p)*
    (dt (dr f) p + dr (dt f) p)

theorem high_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (high f) := by
  have h₁ := weight_smooth hf
  have h₂ := dr_smooth hf
  have h₃ := dt_smooth hf
  have h₄ := dr_smooth h₂
  have h₅ := dt_smooth h₂
  have h₆ := dr_smooth h₃
  delta high h
  fun_prop

theorem E_split (f : ℝ × ℝ → ℝ) :
    E f = fun p => (1-p.1)^2 * high f p + eval (state f p) := by
  ext p
  rw [E,eval,CliffordSquare.principal,CliffordSquare.principal]
  simp only [CliffordSquare.coeff,symbol,state,jet,high,weight]
  delta K
  ring

theorem E_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (E f) := by
  rw [E_split]
  exact (((contDiff_const.sub contDiff_fst).pow 2).mul (high_smooth hf)).add
    (eval_smooth.comp (state_smooth hf))

theorem rim (f : ℝ × ℝ → ℝ) (x t : ℝ) :
    eval ((1,x),(f (1,x),dr f (1,x)+t),dt f (1,x),dt (dt f) (1,x)) =
      E f (1,x) - 2 * weight f (1,x) * t := by
  rw [E_split]
  simp only [eval,state,eqn,expand,base,mass,P,weight]
  delta K D H
  ring

theorem E_rim (f : ℝ × ℝ → ℝ) (x : ℝ) :
    E f (1,x) = eval (state f (1,x)) := by
  rw [E_split]
  simp

def velocity (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Args :=
  ((1,0),(dr f p,dr (dr f) p),dr (dt f) p,dr (dt (dt f)) p)

theorem dr_rim (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    dr (E f) (1,x) = fderiv ℝ eval (state f (1,x)) (velocity f (1,x)) := by
  let S := state f (1,x)
  have hs : HasDerivAt (fun t => state f (t,x)) (velocity f (1,x)) 1 :=
    ((hasDerivAt_id' (1 : ℝ)).prodMk (hasDerivAt_const _ x)).prodMk
    (((along_r hf.contDiffAt).prodMk (along_r (dr_smooth hf).contDiffAt)).prodMk
      ((along_r (dt_smooth hf).contDiffAt).prodMk
        (along_r (dt_smooth (dt_smooth hf)).contDiffAt)))
  have he := ((eval_smooth.differentiable (by simp)) S).hasFDerivAt.comp_hasDerivAt
    (f := fun t => state f (t,x)) 1 hs
  have hh := (((hasDerivAt_id' (1 : ℝ)).const_sub 1).fun_pow 2).fun_mul
    (along_r (x := x) (high_smooth hf).contDiffAt)
  have hq := along_r (x := x) (r := 1) (E_smooth hf).contDiffAt
  rw [E_split] at hq ⊢
  simpa [S] using hq.unique (hh.fun_add he)

theorem dr_response (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : state g (1,x) = state f (1,x)) {t : ℝ}
    (hv : velocity g (1,x) = velocity f (1,x) + ((0,0),(0,t),0,0)) :
    dr (E g) (1,x) = dr (E f) (1,x) - 2 * weight f (1,x) * t := by
  rw [dr_rim hf,dr_rim hg,hs,hv,map_add]
  have hd : HasDerivAt (fun u : ℝ =>
      ((1,x),(f (1,x),dr f (1,x)+u*t),dt f (1,x),dt (dt f) (1,x)))
      (((0,0),(0,t),0,0) : Args) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).mul_const t).const_add (dr f (1,x))
    rw [one_mul] at h
    exact (hasDerivAt_const _ _).prodMk (((hasDerivAt_const _ _).prodMk h).prodMk
      (hasDerivAt_const _ _))
  have he := ((eval_smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 hd
  simp only [Function.comp_def,rim,zero_mul,add_zero] at he
  have hr := (((hasDerivAt_id' (0 : ℝ)).mul_const t).const_mul
    (2 * weight f (1,x))).const_sub (E f (1,x))
  have hu := he.unique hr
  rw [one_mul] at hu
  exact (congrArg (_ + ·) hu).trans (sub_eq_add_neg _ _).symm

def shift (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := (p.1-1) * f p

theorem shift_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (shift f) :=
  (contDiff_fst.sub contDiff_const).mul hf

theorem dr_shift (hf : ContDiff ℝ ∞ f) : dr (shift f) = f + shift (dr f) := by
  ext ⟨r,x⟩
  have h := along_r (r := r) (x := x) (shift_smooth hf).contDiffAt
  simpa [shift] using h.unique (((hasDerivAt_id' r).sub_const 1).fun_mul
    (along_r (x := x) hf.contDiffAt))

theorem dt_shift (hf : ContDiff ℝ ∞ f) : dt (shift f) = shift (dt f) := by
  ext ⟨r,x⟩
  exact (along_x (shift_smooth hf).contDiffAt).unique
    ((along_x hf.contDiffAt).const_mul (r-1))

theorem step₁ (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    E (f + shift g) (1,x) = E f (1,x) - 2 * weight f (1,x) * g (1,x) := by
  rw [E_rim,← rim,state,dr_add hf (shift_smooth hg),dt_add hf (shift_smooth hg),
    dr_shift hg,dt_shift hg,dt_add (dt_smooth hf) (shift_smooth (dt_smooth hg)),
    dt_shift (dt_smooth hg)]
  simp [shift]

theorem step₂ (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    E (f + shift (shift g)) (1,x) = E f (1,x) ∧
    dr (E (f + shift (shift g))) (1,x) = dr (E f) (1,x) -
      2 * weight f (1,x) * (2 * g (1,x)) := by
  have hg₁ := shift_smooth hg
  have hg₂ := shift_smooth hg₁
  constructor
  · rw [step₁ hf hg₁]
    simp [shift]
  apply dr_response (g := f + shift (shift g)) hf (hf.add hg₂)
  · rw [state,state,dr_add hf hg₂,dt_add hf hg₂,dr_shift hg₁,dt_shift hg₁,
      dt_add (dt_smooth hf) (shift_smooth (dt_smooth hg₁)),dt_shift (dt_smooth hg₁)]
    simp [shift]
  · rw [velocity,velocity,dr_add hf hg₂,dt_add hf hg₂,
      dr_add (dr_smooth hf) (dr_smooth hg₂),dr_add (dt_smooth hf) (dt_smooth hg₂),
      dt_add (dt_smooth hf) (dt_smooth hg₂),
      dr_add (dt_smooth (dt_smooth hf)) (dt_smooth (dt_smooth hg₂)),
      dr_shift hg₁,dt_shift hg₁,dr_add hg₁ (shift_smooth (dr_smooth hg₁)),
      dr_shift (dr_smooth hg₁),dr_shift hg,dr_shift (dt_smooth hg₁),
      dt_shift (dt_smooth hg₁), dr_shift (dt_smooth (dt_smooth hg₁)),
      dt_shift hg,dt_shift (dt_smooth hg)]
    simp [shift,two_mul]

end Submission.Lib.CliffordSliceFit
