import Submission.Lib.CliffordSliceFit.Rim

/-! # Endpoint compatibility and smooth division -/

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

def affine (p : ℝ × ℝ) := 1 + p.1 / 16

theorem affine_smooth : ContDiff ℝ ∞ affine := by delta affine; fun_prop

theorem affine_jet (p : ℝ × ℝ) : jet affine p = ⟨1+p.1/16,1/16,0,0,0,0⟩ := by
  have hr : dr affine = fun _ => 1/16 := by
    ext ⟨r,x⟩
    exact (along_r affine_smooth.contDiffAt).unique
      (((hasDerivAt_id' r).div_const 16).const_add 1)
  have ht : dt affine = fun _ => 0 := by
    ext ⟨r,x⟩
    exact (along_x affine_smooth.contDiffAt).unique (hasDerivAt_const _ _)
  rw [jet,hr,ht]
  delta dr dt
  simp [affine]

def poly (r x : ℝ) : ℝ :=
    (-39/16) * r^0 * x^0 +
    (-37/8) * r^1 * x^0 +
    (-107/32) * r^1 * x^1 +
    (-1133/512) * r^2 * x^0 +
    (49/512) * r^2 * x^1 +
    (1487/4096) * r^3 * x^0 +
    (10815/1024) * r^3 * x^1 +
    (1827/4096) * r^4 * x^0 +
    (17329/2048) * r^4 * x^1 +
    (6675/65536) * r^5 * x^0 +
    (-64559/131072) * r^5 * x^1 +
    (10435/1048576) * r^6 * x^0 +
    (-361383/131072) * r^6 * x^1 +
    (209/524288) * r^7 * x^0 +
    (-2768257/2097152) * r^7 * x^1 +
    (-45/33554432) * r^8 * x^0 +
    (-10762705/33554432) * r^8 * x^1 +
    (-147/268435456) * r^9 * x^0 +
    (-3167841/67108864) * r^9 * x^1 +
    (-3/268435456) * r^10 * x^0 +
    (-1191577/268435456) * r^10 * x^1 +
    (-2304785/8589934592) * r^11 * x^1 +
    (-43305/4294967296) * r^12 * x^1 +
    (-14721/68719476736) * r^13 * x^1 +
    (-135/68719476736) * r^14 * x^1

set_option maxHeartbeats 1800000 in
theorem affine_eq (r x : ℝ) : E affine (r,x) = r^2 * poly r x := by
  rw [E,affine_jet]
  simp only [eqn,expand,base,mass,P,h,N,gap,poly]
  delta K D H
  ring

theorem tip_pos (hf : ContDiff ℝ ∞ f) (hm : Represents A f)
    (ha : A =ᶠ[𝓝 (0,0)] affine) (hx : 0 < x) :
    E f (0,x) = 0 ∧ dr (E f) (0,x) = 0 := by
  have he : f =ᶠ[𝓝 (0,x)] affine := by
    have hc : Continuous (fun p : ℝ × ℝ => (p.1,p.1*√p.2)) := by fun_prop
    have hu : Tendsto (fun p : ℝ × ℝ => (p.1,p.1*√p.2)) (𝓝 (0,x)) (𝓝 (0,0)) := by
      simpa using hc.tendsto (0,x)
    filter_upwards [hu.eventually ha,continuousAt_snd.eventually (lt_mem_nhds hx)]
      with p hp hq
    rw [hm,Real.sq_sqrt hq.le] at hp
    exact hp
  have hq : E f =ᶠ[𝓝 (0,x)] E affine := by
    filter_upwards [he.eventuallyEq_nhds] with p hp
    rw [E,E,jet_congr hp]
  have hc : ContDiff ℝ ∞ (fun r => poly r x) := by delta poly; fun_prop
  have hh := ((hasDerivAt_id' (0:ℝ)).fun_pow 2).fun_mul
    ((hc.differentiable (by simp) 0).hasDerivAt)
  have hd := along_r (x := x) (r := 0) (E_smooth hf).contDiffAt
  have hs : (fun t => E f (t,x)) =ᶠ[𝓝 (0:ℝ)] fun t => t^2*poly t x := by
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hq] with t ht
    exact ht.trans (affine_eq t x)
  constructor
  · simpa using hs.eq_of_nhds
  · simpa using hd.unique (hh.congr_of_eventuallyEq hs)

theorem tip (hf : ContDiff ℝ ∞ f) (hm : Represents A f)
    (ha : A =ᶠ[𝓝 (0,0)] affine) (hx : x ∈ I) :
    E f (0,x) = 0 ∧ dr (E f) (0,x) = 0 := by
  rcases hx.1.eq_or_lt with rfl|hp
  · have he : ∀ᶠ y in 𝓝[>] (0:ℝ), E f (0,y) = 0 ∧ dr (E f) (0,y) = 0 :=
      eventually_mem_nhdsWithin.mono fun _ hy => tip_pos hf hm ha hy
    have hd := (continuous_const (y := (0:ℝ))).prodMk (continuous_id (X := ℝ))
    exact ⟨tendsto_nhds_unique (((E_smooth hf).continuous.comp hd).continuousWithinAt)
        (tendsto_const_nhds.congr' (he.mono fun _ h => h.1.symm)),
      tendsto_nhds_unique (((dr_smooth (E_smooth hf)).continuous.comp hd).continuousWithinAt)
        (tendsto_const_nhds.congr' (he.mono fun _ h => h.2.symm))⟩
  exact tip_pos hf hm ha hp

theorem divide (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ r x, f (r,x) = f (a,x) + (r-a)*g (r,x) := by
  let F (p : ℝ × ℝ × ℝ) := f (p.1+a,p.2.1) - f (a,p.2.1)
  have hs : ContDiff ℝ ∞ F := by dsimp [F]; fun_prop
  obtain ⟨u,hu,he⟩ := Submission.Lib.CliffordEven.Seeley.divide_axis hs
    (by intro y; simp [F])
  refine ⟨fun p => 2*u (p.1-a,p.2,0),by fun_prop,?_⟩
  intro r x
  have h := he (r-a,x,0)
  simp only [F,sub_add_cancel,smul_eq_mul] at h
  linarith

def Vanishes (f : ℝ × ℝ → ℝ) (a : ℝ) :=
  ∀ x ∈ I, f (a,x) = 0 ∧ dr f (a,x) = 0

theorem double (hf : ContDiff ℝ ∞ f) {a : ℝ} (hv : Vanishes f a) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ I, ∀ r, f (r,x) = (r-a)^2*g (r,x) := by
  obtain ⟨u,hu,he⟩ := divide hf a
  obtain ⟨v,hv',he'⟩ := divide hu a
  refine ⟨v,hv',?_⟩
  intro x hx r
  have h := (((hasDerivAt_id' a).sub_const a).fun_mul
    (along_r (x := x) hu.contDiffAt)).const_add (f (a,x))
  have hh := (along_r (r := a) (x := x) hf.contDiffAt).unique
    (h.congr_of_eventuallyEq (Eventually.of_forall fun t => he t x))
  rw [(hv x hx).2] at hh
  simp only [one_mul,sub_self,zero_mul,add_zero] at hh
  rw [he,he',(hv x hx).1,← hh]
  ring

theorem endpoints (hf : ContDiff ℝ ∞ f) (h₀ : Vanishes f 0) (h₁ : Vanishes f 1) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ r x, x ∈ I → f (r,x) = r^2*(1-r)^2*g (r,x) := by
  obtain ⟨u,hu,he⟩ := double hf h₀
  obtain ⟨v,hv,hv'⟩ := double hf h₁
  refine ⟨fun p => (1+2*p.1)*u p + (3-2*p.1)*v p,by fun_prop,?_⟩
  intro r x hx
  linear_combination ((1+2*r)*(1-r)^2) * he x hx r + ((3-2*r)*r^2) * hv' x hx r

end Submission.Lib.CliffordSliceFit
