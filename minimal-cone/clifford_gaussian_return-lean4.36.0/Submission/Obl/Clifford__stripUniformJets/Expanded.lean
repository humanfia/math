import Submission.Obl.Clifford__stripUniformJets.Meridian
import Submission.Obl.Clifford__stripUniformJets.Words

/-! # Two independent squared coordinates

Replace the squares of coordinates 1 and 3 by free real variables.
At a meridian a regular graph direction remains regular for the expanded
formula. Keeping coordinates 0 and 2 fixed gives polynomial inputs for
which the expanded function is exactly G(r,t) − z.
-/

open CliffordGaussianReturn Filter Set
open scoped Topology ContDiff
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordSamples (Word partials basis coord)
open Submission.Lib.CliffordJacobi (space timeDir dir dir_dir)
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets Submission.Lib.CliffordCollarForm
open Submission.Obl.Clifford__collarJetBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripUniformJets
open CliffordAngular.Angular CliffordTriangle.Triangle
open CliffordStripTrials (Low)
open CliffordStationary (mass)
open CliffordPolynomial (lift)
open CliffordPolynomial (embed)
variable {c M l : ℝ} {ι : Type}
open CliffordAngular.BlockGraph CliffordAngular
open CliffordJacobi (rescale rescale_snd)
open Submission.Obl.Clifford__gaussianGeometryLimit (lift_rescale)
open CliffordJets (radius normalize radius_smooth normalize_smooth lift_embed)
open Words (squares squares_fixed squares_sm sqAt sq_diff sq_fixed)
namespace Expanded
variable {p : Point} {i : Fin 5} {G : Function2} {U : Profile} {w : Plane}

def rad (p : Point) := p.1 0^2 + p.1 1 + (p.1 2^2 + p.1 3) + p.1 4^2
def diff (p : Point) := p.1 0^2 + p.1 1 - (p.1 2^2 + p.1 3)
def factor (p : Point) := √(rad p + p.2)
def E (G : Function2) (p : Point) :=
  factor p * (G ((factor p)⁻¹^2 * rad p,(factor p)⁻¹ * p.1 4) - (factor p)⁻¹^2 * diff p)

theorem rad_sm : ContDiff ℝ ∞ rad := by unfold rad; fun_prop
theorem E_sm (hg : ContDiff ℝ ∞ G) (hp : 0 < rad p + p.2) :
    ContDiffAt ℝ ∞ (E G) p := by
  have hr := rad_sm.contDiffAt (x := p)
  have hd : ContDiffAt ℝ ∞ diff p := by unfold diff; fun_prop
  have hf : ContDiffAt ℝ ∞ factor p := (hr.add contDiffAt_snd).sqrt hp.ne'
  have hne : factor p ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hi := hf.inv hne
  have ht : ContDiffAt ℝ ∞ (fun p : Point => p.1 4) p := by fun_prop
  exact hf.mul ((hg.contDiffAt.comp p (((hi.pow 2).mul hr).prodMk (hi.mul ht))).sub
    ((hi.pow 2).mul hd))

theorem sq_coords (p : Point) :
    rad (squares p) = dot p.1 p.1 ∧ diff (squares p) = bX p.1 ∧
      (squares p).1 4 = p.1 4 ∧ (squares p).2 = p.2 := by
  simp [squares,sqAt,rad,diff,bX,normX,coord,space,axis]

theorem pull (G : Function2) : E G ∘ squares = lift (surface G) := by
  funext p
  obtain ⟨hr,hd,ht,hs⟩ := sq_coords p
  have he : factor (squares p) = radius p := by rw [factor,hr,hs]; rfl
  change E G (squares p) = radius p * surface G (normalize p)
  rw [E,he,hr,hd,ht,surface,coordinates,Mode.radius,CliffordJets.normalize,dot_left,dot_right,
    Pi.smul_apply,smul_eq_mul]
  have hb (a : ℝ) : bX (a • p.1) = a^2 * bX p.1 := by
    simp only [bX,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sub,mul_add]
  rw [hb,pow_two,mul_assoc]

theorem commute (z : Point × ℝ) (h₁ : i ≠ 1) (h₃ : i ≠ 3) :
    squares (Graph.base i z) = Graph.base i (squares z.1,z.2) := by
  have hc {j} (hj : i ≠ j) (p : Point) (t : ℝ) :
      sqAt j (Graph.base i (p,t)) = Graph.base i (sqAt j p,t) := by
    have hi : coord i (space j) = 0 := by simp [coord,space,axis,hj]
    have hj' : coord j (space i) = 0 := by simp [coord,space,axis,Ne.symm hj]
    simp only [sqAt,Graph.base,map_add,map_sub,map_smul,hi,hj',smul_zero,add_zero,sub_zero]
    abel
  rw [squares,Function.comp_apply,Function.comp_apply,hc h₃,hc h₁]

theorem grad (hg : ContDiff ℝ ∞ G) (hp : 0 < mass p) (hz : p.1 1 = 0 ∧ p.1 3 = 0)
    (h₁ : i ≠ 1) (h₃ : i ≠ 3) :
    gx (lift (surface G)) p i = gx (E G) p i := by
  have hm : 0 < rad (squares p) + (squares p).2 := by
    rw [(sq_coords p).1,(sq_coords p).2.2.2]; exact hp
  have hd : fderiv ℝ squares p (space i) = space i := by
    change fderiv ℝ squares p (basis (some i)) = _
    rw [squares,fderiv_comp p ((Words.sq_sm _).differentiable (by simp) _)
      ((Words.sq_sm _).differentiable (by simp) _),ContinuousLinearMap.comp_apply,
      sq_diff,ite_eq_right (by simpa),sq_diff,ite_eq_right (by simpa)]
    rfl
  unfold gx
  rw [← pull,fderiv_comp p ((E_sm hg hm).differentiableAt (by simp))
    (squares_sm.differentiable (by simp) p),ContinuousLinearMap.comp_apply,squares_fixed hz]
  exact congrArg (fderiv ℝ (E G) p) hd

def input (x : X) (z : Plane × ℝ) : Point :=
  (![x 0,(z.1.1-z.1.2^2+z.2)/2-x 0^2,x 2,(z.1.1-z.1.2^2-z.2)/2-x 2^2,z.1.2],1-z.1.1)

theorem input_sm : ContDiff ℝ ∞ (fun y : X × Plane × ℝ => input y.1 y.2) := by
  refine ContDiff.prodMk (contDiff_pi.mpr ?_) (by fun_prop)
  intro j
  fin_cases j <;> simp <;> fun_prop

theorem smooth_input (x : X) : ContDiff ℝ ∞ (input x) :=
  input_sm.comp (contDiff_const.prodMk contDiff_id)

theorem input_eq (x : X) (z : Plane × ℝ) :
    rad (input x z) = z.1.1 ∧ diff (input x z) = z.2 := by
  constructor <;> simp [rad,diff,input] <;> ring

theorem eval_input (G : Function2) (x : X) :
    E G ∘ input x = fun z => G z.1 - z.2 := by
  funext z
  have hf : factor (input x z) = 1 := by
    rw [factor,(input_eq x z).1]
    simp [input]
  rw [Function.comp_apply,E,hf,(input_eq x z).1,(input_eq x z).2]
  simp [input]

theorem center {s : Sol c M} (hw : Phys s.G w) :
    input (s.mid w) (w,s.G w) = embed (s.mid w) := by
  let x := s.mid w
  obtain ⟨ha,hb⟩ := s.mid_eq hw
  have he : dot x x = w.1 := congrArg Prod.fst ha
  have h₁ := he
  rw [normX] at h₁
  change bX x = _ at hb
  rw [bX] at hb
  have ht : x 4 = w.2 := rfl
  have hx : x 1 = 0 := rfl
  have hy : x 3 = 0 := rfl
  rw [ht,hx,hy] at h₁
  rw [hx,hy] at hb
  change input x (w,s.G w) = embed x
  apply Prod.ext
  · ext j
    fin_cases j <;> simp [input,embed,ht,hx,hy] <;> linarith
  · exact congrArg (1 - ·) he.symm

theorem simple (hg : ContDiff ℝ ∞ G) (hp : 0 < mass p) (hz : p.1 1 = 0 ∧ p.1 3 = 0)
    (h₁ : i ≠ 1) (h₃ : i ≠ 3) (h : lift (surface G) p = 0)
    (hi : gx (lift (surface G)) p i ≠ 0) :
    Simple (E G ∘ Graph.base i) (p,-p.1 i) := by
  let m := fun y : Point => rad y + y.2
  have hm : 0 < m p := by
    have ht := (sq_coords p).1
    rw [squares_fixed hz] at ht
    unfold m
    rwa [ht]
  have hc : Continuous (m ∘ Graph.base i) :=
    (rad_sm.continuous.add continuous_snd).comp (Graph.base_smooth i).continuous
  have hd : 0 < (m ∘ Graph.base i) (p,-p.1 i) := by
    rwa [Function.comp_apply,Graph.centered]
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hd)] with z h
    exact (E_sm hg h).comp z (Graph.base_smooth _).contDiffAt
  · rw [Function.comp_apply,Graph.centered]
    rw [← pull,Function.comp_apply,squares_fixed hz] at h
    exact h
  · rw [Graph.slope_diff i (E_sm hg hd),neg_ne_zero,Graph.centered,← grad hg hp hz h₁ h₃]
    exact hi

theorem pull_root (hz : p.1 1 = 0 ∧ p.1 3 = 0) (h₁ : i ≠ 1) (h₃ : i ≠ 3)
    (hu : Root (E G ∘ Graph.base i) (p,-p.1 i) U) :
    Root (lift (surface G) ∘ Graph.base i) (p,-p.1 i) (U ∘ squares) := by
  have ht := squares_sm.continuous.tendsto p
  rw [squares_fixed hz] at ht
  have hs : ContDiffAt ℝ ∞ U (squares p) := by rw [squares_fixed hz]; exact hu.sm
  refine ⟨by rw [Function.comp_apply,squares_fixed hz]; exact hu.self,
    hs.comp p squares_sm.contDiffAt,?_⟩
  filter_upwards [ht.eventually hu.zero] with y hy
  simp only [Function.comp_apply,← pull,commute _ h₁ h₃]
  exact hy

theorem root_zero {H : Profile} (hs : Simple (H ∘ Graph.base i) (p,-p.1 i))
    (hu : Root (H ∘ Graph.base i) (p,-p.1 i) U) :
    ∀ᶠ y in 𝓝 p, H y = 0 → Graph.graph i U y = 0 := by
  obtain ⟨V,hv,he⟩ := hs.local_root
  have hc : Continuous fun y : Point => (y,-y.1 i) := by fun_prop
  filter_upwards [(hc.tendsto p).eventually he,hs.unique hu hv] with y hy hh h
  have hz : (H ∘ Graph.base i) (y,-y.1 i) = 0 := by rwa [Function.comp_apply,Graph.centered]
  change y.1 i + U y = 0
  rw [show U y = V y from hh,show V y = -y.1 i from (hy hz).self,add_neg_cancel]

end Expanded

structure Patch (c M : ℝ) where
  s : Sol c M
  w : Plane
  phys : Phys s.G w
  i : Fin 5
  first : i ≠ 1
  third : i ≠ 3
  ne : gx s.H (embed (s.mid w)) i ≠ 0
  U : Profile
  root : Root (Expanded.E s.G ∘ Graph.base i) (embed (s.mid w),-s.mid w i) U

namespace Patch
open Expanded
variable (a : Patch c M)

def x := a.s.mid a.w
def p := embed a.x
def Z := Graph.graph a.i a.U ∘ input a.x

theorem mem : a.p ∈ unitSection ∧ a.s.H a.p = 0 := a.s.mid_mem a.phys
theorem positive : 0 < mass a.p := CliffordJets.pos_embed _
theorem spare : a.p.1 1 = 0 ∧ a.p.1 3 = 0 := a.s.spare a.w
theorem center_eq : input a.x (a.w,a.s.G a.w) = a.p := center a.phys

theorem regular : Simple (Expanded.E a.s.G ∘ Graph.base a.i) (a.p,-a.p.1 a.i) :=
  simple a.s.sg a.positive a.spare a.first a.third a.mem.2 a.ne

theorem near : ∀ᶠ y in 𝓝 a.p, ContDiffAt ℝ ∞ a.U y :=
  (a.regular.near a.root).mono fun _ h => h.sm

theorem pull_branch : Root (a.s.H ∘ Graph.base a.i) (a.p,-a.p.1 a.i) (a.U ∘ squares) :=
  pull_root a.spare a.first a.third a.root

theorem Z_sm : ∀ᶠ z in 𝓝 (a.w,a.s.G a.w), ContDiffAt ℝ ∞ a.Z z := by
  have ht := (smooth_input a.x).continuous.tendsto (a.w,a.s.G a.w)
  rw [a.center_eq] at ht
  filter_upwards [ht.eventually a.near] with z hz
  exact (Graph.graph_sm _ hz).comp z (smooth_input _).contDiffAt

theorem Z_zero : ∀ᶠ y in 𝓝 a.w, a.Z (y,a.s.G y) = 0 := by
  have ht := ((smooth_input a.x).continuous.comp (continuous_id.prodMk a.s.sg.continuous)).tendsto a.w
  simp only [Function.comp_apply,id_eq,a.center_eq] at ht
  filter_upwards [ht.eventually (root_zero a.regular a.root)] with y hy
  apply hy
  exact (congrFun (eval_input a.s.G a.x) (y,a.s.G y)).trans (sub_self _)

theorem Z_diff : gx a.s.H a.p a.i * fderiv ℝ a.Z (a.w,a.s.G a.w) (0,1) = -1 := by
  let W := Expanded.E a.s.G
  let V := Graph.graph a.i a.U
  let f := input a.x
  let z := (a.w,a.s.G a.w)
  have he : f z = a.p := a.center_eq
  have hg : gx a.s.H a.p a.i = gx W a.p a.i :=
    grad a.s.sg a.positive a.spare a.first a.third
  have hs : ContDiffAt ℝ ∞ W a.p := by
    rw [← he]
    refine E_sm a.s.sg ?_
    rw [show rad (f z) = a.w.1 from (input_eq a.x z).1]
    change 0 < a.w.1 + (1-a.w.1)
    linarith
  have hc : Graph.lift a.i a.U a.p = a.p := by
    rw [Graph.lift,show a.U a.p = -a.p.1 a.i from a.root.self,Graph.centered]
  have ha : Graph.At a.i W a.U a.p :=
    ⟨a.root.sm,by rwa [hc],a.root.zero,by rw [hc,← hg]; exact a.ne⟩
  have hd := ha.grad
  rw [hc,← hg] at hd
  have hf := (smooth_input a.x).differentiable (by simp) z
  have h₁ : DifferentiableAt ℝ W (f z) := by rw [he]; exact hs.differentiableAt (by simp)
  have h₂ : DifferentiableAt ℝ V (f z) := by
    rw [he]; exact (Graph.graph_sm _ a.root.sm).differentiableAt (by simp)
  have hz : fderiv ℝ (W ∘ f) z (0,1) = -1 := by
    rw [show W ∘ f = _ from eval_input a.s.G a.x]
    have hu := ((a.s.sg.differentiable (by simp) z.1).hasFDerivAt.comp z
      hasFDerivAt_fst).sub hasFDerivAt_snd
    erw [hu.fderiv]
    simp
  change _ * fderiv ℝ (V ∘ f) z (0,1) = _
  rw [fderiv_comp z h₁ hf,ContinuousLinearMap.comp_apply,he,hd,smul_apply,smul_eq_mul] at hz
  rw [fderiv_comp z h₂ hf,ContinuousLinearMap.comp_apply,he]
  exact hz
end Patch
end Submission.Obl.Clifford__stripUniformJets
