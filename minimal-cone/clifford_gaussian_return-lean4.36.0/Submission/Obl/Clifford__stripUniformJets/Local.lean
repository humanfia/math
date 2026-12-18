import Submission.Obl.Clifford__stripUniformJets.Peak
import Submission.Obl.Clifford__stripUniformJets.Jets

/-! # Local implicit graphs of the zero set

We use uniqueness of smooth root germs so that adjacent charts agree.
The Hessian of the defining function restricted to tangent directions
transfers the principal part of the equation to each graph.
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

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : E × ℝ → ℝ} {z : E × ℝ} {u v : E → ℝ}

structure Root (H : E × ℝ → ℝ) (z : E × ℝ) (u : E → ℝ) : Prop where
  self : u z.1 = z.2
  sm : ContDiffAt ℝ ∞ u z.1
  zero : ∀ᶠ y in 𝓝 z.1, H (y,u y) = 0

structure Simple (H : E × ℝ → ℝ) (z : E × ℝ) : Prop where
  sm : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ H y
  zero : H z = 0
  ne : fderiv ℝ H z (0,1) ≠ 0

theorem Simple.local_root (h : Simple H z) :
    ∃ u, Root H z u ∧ ∀ᶠ y in 𝓝 z, H y = 0 → Root H y u := by
  have root {w} (hw : Simple H w) :
      ∃ v, Root H w v ∧ ∀ᶠ y in 𝓝 w, H y = 0 → v y.1 = y.2 := by
    have hi : (fderiv ℝ H w ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
      refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ _ hw.ne).toContinuousLinearEquiv,
        ContinuousLinearMap.ext_ring ?_⟩
      change _ * (1 : ℝ) = _
      exact mul_one _
    have hs := hw.sm.self_of_nhds
    refine ⟨_,⟨hs.implicitFunction_apply_self (by simp) hi,
      hs.contDiffAt_implicitFunction _ hi,?_⟩,?_⟩
    · simpa only [hw.zero] using hs.eventually_apply_implicitFunction (by simp) hi
    · filter_upwards [hs.eventually_apply_eq_iff_implicitFunction (by simp) hi]
        with y hy hz using hy.mp (hz.trans hw.zero.symm)
  obtain ⟨u,hu,he⟩ := root h
  refine ⟨u,hu,?_⟩
  have ht := (h.sm.self_of_nhds.continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := ((0,1) : E × ℝ)))
  filter_upwards [h.sm.eventually_nhds,he.eventually_nhds,ht.eventually_ne h.ne,
    continuousAt_fst.eventually hu.zero.eventually_nhds] with y hy he' hn hz h₀
  obtain ⟨v,hv,_⟩ := root (w := y) ⟨hy,h₀,hn⟩
  have ht : Tendsto (fun x => (x,v x)) (𝓝 y.1) (𝓝 y) := by
    simpa only [hv.self,Prod.mk.eta,id_eq] using (continuousAt_id.prodMk_nhds hv.sm.continuousAt)
  have hh : u =ᶠ[𝓝 y.1] v := by
    filter_upwards [ht.eventually he',hv.zero] with x hx h using hx h
  exact ⟨he'.self_of_nhds h₀,hv.sm.congr_of_eventuallyEq hh,hz⟩

theorem Simple.unique (h : Simple H z) (hu : Root H z u) (hv : Root H z v) :
    u =ᶠ[𝓝 z.1] v := by
  obtain ⟨w,_,he⟩ := h.local_root
  have hw {f} (hf : Root H z f) : w =ᶠ[𝓝 z.1] f := by
    have ht : Tendsto (fun x => (x,f x)) (𝓝 z.1) (𝓝 z) := by
      simpa only [hf.self,Prod.mk.eta,id_eq] using
        (continuousAt_id.prodMk_nhds hf.sm.continuousAt)
    filter_upwards [ht.eventually he,hf.zero] with x hx h using (hx h).self
  exact (hw hu).symm.trans (hw hv)

theorem Simple.near (h : Simple H z) (hu : Root H z u) :
    ∀ᶠ y in 𝓝 z.1, Root H (y,u y) u := by
  obtain ⟨w,hw,he⟩ := h.local_root
  have ht : Tendsto (fun x => (x,u x)) (𝓝 z.1) (𝓝 z) := by
    simpa only [hu.self,Prod.mk.eta,id_eq] using (continuousAt_id.prodMk_nhds hu.sm.continuousAt)
  filter_upwards [ht.eventually he,hu.zero.eventually_nhds,
    (h.unique hu hw).eventually_nhds] with y hy hz hh
  exact ⟨rfl,(hy hz.self_of_nhds).sm.congr_of_eventuallyEq hh,hz⟩

end

namespace Graph
open Submission.Obl.Clifford__interiorJetBounds.ChartEqn
open CliffordElliptic (dd)
variable {i : Fin 5} {p : Point} {H U V : Profile}

def base (i : Fin 5) (z : Point × ℝ) := z.1 - (coord i z.1 + z.2) • space i
def lift (i : Fin 5) (U : Profile) (p : Point) := base i (p,U p)
def graph (i : Fin 5) (U : Profile) : Profile := (coord i : Profile) + U

theorem base_smooth (i : Fin 5) : ContDiff ℝ ∞ (base i) := by unfold base; fun_prop
theorem base_time (i : Fin 5) (z : Point × ℝ) : (base i z).2 = z.1.2 := by
  simp [base,space]

theorem base_diff (i : Fin 5) (z : Point × ℝ) :
    fderiv ℝ (base i) z (0,1) = -space i := by
  have hd := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have hh := hd.sub ((((coord i).hasFDerivAt.comp z hd).add
    hasFDerivAt_snd).smul_const (space i))
  erw [hh.fderiv]
  simp

theorem slope_diff {z : Point × ℝ} (i : Fin 5) (hs : ContDiffAt ℝ ∞ H (base i z)) :
    fderiv ℝ (H ∘ base i) z (0,1) = -gx H (base i z) i := by
  rw [fderiv_comp _ (hs.differentiableAt (by simp)) ((base_smooth i).differentiable
    (by simp) z),ContinuousLinearMap.comp_apply,base_diff,map_neg]
  rfl

theorem lift_sm (i : Fin 5) (hu : ContDiffAt ℝ ∞ U p) : ContDiffAt ℝ ∞ (lift i U) p :=
  (base_smooth i).contDiffAt.comp p (contDiffAt_id.prodMk hu)

theorem graph_sm (i : Fin 5) (hu : ContDiffAt ℝ ∞ U p) : ContDiffAt ℝ ∞ (graph i U) p :=
  (coord i).contDiff.contDiffAt.add hu

theorem lift_diff (hu : DifferentiableAt ℝ U p) (i : Fin 5) (v : Point) :
    fderiv ℝ (lift i U) p v = v - fderiv ℝ (graph i U) p v • space i := by
  have h : DifferentiableAt ℝ (graph i U) p := (coord i).differentiableAt.add hu
  exact DFunLike.congr_fun ((hasFDerivAt_id p).sub (h.hasFDerivAt.smul_const (space i))).fderiv v

theorem lift_dd (hu : ContDiffAt ℝ ∞ U p) (i : Fin 5) (v : Point) :
    fderiv ℝ (fderiv ℝ (lift i U)) p v v = -(dd (graph i U) p v v) • space i := by
  let G := graph i U
  have hv : (fun y => fderiv ℝ (lift i U) y v) =ᶠ[𝓝 p]
      (fun y => v - dir v G y • space i) :=
    (near_diff hu).mono fun _ h => lift_diff h i v
  have hc := ((deriv_smooth (lift_sm i hu)).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const v p)
  have hg : DifferentiableAt ℝ (dir v G) p :=
    (CliffordJacobi.dir_smooth (graph_sm i hu) v).differentiableAt (by simp)
  have he := DFunLike.congr_fun ((hc.congr_of_eventuallyEq hv.symm).unique
    ((hg.hasFDerivAt.smul_const (space i)).const_sub v)) v
  simp only [add_apply,ContinuousLinearMap.comp_apply,zero_apply,map_zero,zero_add,
    ContinuousLinearMap.flip_apply,_root_.neg_apply,ContinuousLinearMap.smulRight_apply] at he
  rw [neg_smul,dd,← dir_dir (graph_sm i hu)]
  exact he

open Bernstein (dilation)

structure At (i : Fin 5) (H U : Profile) (p : Point) : Prop where
  sm : ContDiffAt ℝ ∞ U p
  outer : ContDiffAt ℝ ∞ H (lift i U p)
  zero : H ∘ lift i U =ᶠ[𝓝 p] (0 : Profile)
  ne : gx H (lift i U p) i ≠ 0

namespace At
variable (h : At i H U p)
include h

theorem grad :
    fderiv ℝ H (lift i U p) = gx H (lift i U p) i • fderiv ℝ (graph i U) p := by
  apply ContinuousLinearMap.ext
  intro v
  have he := DFunLike.congr_fun (h.zero.fderiv_eq (𝕜 := ℝ)) v
  rw [fderiv_comp p (h.outer.differentiableAt (by simp))
    ((lift_sm i h.sm).differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
    lift_diff (h.sm.differentiableAt (by simp)),map_sub,map_smul,smul_eq_mul,
    show fderiv ℝ (0 : Profile) p = 0 by simp,zero_apply,sub_eq_zero] at he
  rw [smul_apply,smul_eq_mul,mul_comm]
  exact he

theorem one : fderiv ℝ (graph i U) p (space i) = 1 := by
  apply mul_left_cancel₀ h.ne
  rw [mul_one,← smul_eq_mul,← smul_apply,← h.grad]
  rfl

theorem flat : fderiv ℝ U p (space i) = 0 := by
  have he := h.one
  rw [graph,fderiv_add (coord i).differentiableAt (h.sm.differentiableAt (by simp)),
    (coord i).fderiv,add_apply] at he
  simpa [coord,space,axis] using he

theorem euler (he : fderiv ℝ H (lift i U p) (dilation (lift i U p)) = 0) :
    fderiv ℝ U p (dilation p) = U p := by
  have hd : dilation (space i) = space i := by simp [dilation,space]
  rw [h.grad,smul_apply,smul_eq_mul,mul_eq_zero] at he
  have hv := he.resolve_left h.ne
  change fderiv ℝ (graph i U) p (dilation (p - graph i U p • space i)) = 0 at hv
  rw [map_sub,map_smul,hd,map_sub,map_smul,h.one,smul_eq_mul,mul_one,
    graph,fderiv_add (coord i).differentiableAt (h.sm.differentiableAt (by simp)),
    (coord i).fderiv,add_apply,sub_eq_zero] at hv
  exact add_left_cancel (show coord i p + _ = coord i p + U p from hv)

theorem hess (v : Point) : let w := v - fderiv ℝ (graph i U) p v • space i
    dd H (lift i U p) w w = gx H (lift i U p) i * dd (graph i U) p v v := by
  have hz : dd (H ∘ lift i U) p v v = 0 := by
    rw [dd,h.zero.fderiv.fderiv_eq]
    simp
  rw [dd_comp (lift_sm i h.sm) h.outer,lift_dd h.sm,lift_diff (h.sm.differentiableAt (by simp)),
    map_smul,smul_eq_mul,neg_mul,neg_add_eq_zero] at hz
  rw [mul_comm]
  exact hz.symm

theorem eqn {l : ℝ} (he : equation l H (lift i U p) = 0) :
    (law i).eval l 0 U p = 0 := by
  let g := gx H (lift i U p) i
  let D := fderiv ℝ (graph i U) p
  have hm : μ l (lift i U p) = μ l p := by
    funext j
    cases j <;> simp [μ,lift,base_time]
  have hp : paired l (lift i U p) (g • D) (dd H (lift i U p)) =
      g^3 * paired l p D (dd (graph i U) p) := by
    rw [paired,paired,hm,mul_left_comm (g^3),Finset.mul_sum _ _ (g^3)]
    apply congrArg ((2:ℝ)⁻¹ * ·)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have ht : tang (g • D) a b = g • tang D a b := by
      simp only [tang,smul_apply,smul_eq_mul,mul_smul,smul_sub]
    have hv : D (tang D a b) = 0 := by simp [tang,mul_comm]
    have hh := h.hess (tang D a b)
    change dd H _ (_ - D _ • _) (_ - D _ • _) = g * _ at hh
    rw [hv,zero_smul,sub_zero] at hh
    rw [ht,map_smul,map_smul,smul_apply,hh]
    simp only [smul_eq_mul]
    ring
  have hr : rest l (lift i U p) (g • D) = g^3 * rest l p D := by
    have hn : nSq l (lift i U p) (g • D) = g^2 * nSq l p D := by
      rw [nSq,nSq,hm,Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [smul_apply,smul_eq_mul]; ring
    rw [rest,hn,rest,smul_apply,smul_eq_mul,show (lift i U p).2 = p.2 from base_time ..]
    ring
  have hh := h.hess (space i)
  simp only [h.one,one_smul,sub_self,map_zero] at hh
  have hz := (mul_eq_zero.mp hh.symm).resolve_left h.ne
  have hd : dd (graph i U) p = dd U p := by
    change dd (fun y => coord i y + U y) p = _
    rw [dd_add (coord i).contDiff.contDiffAt h.sm]
    rw [dd,show fderiv ℝ (coord i) = fun _ => coord i from funext fun _ => (coord i).fderiv]
    simp
  rw [hd] at hz
  rw [equation_parts h.outer,h.grad,hp,hr,← mul_add] at he
  rw [law_eq h.sm,hz,add_zero,← show graph i U = (coord i : Profile) + U from rfl,equation_parts (graph_sm i h.sm)]
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 3 h.ne)

end At
end Graph
end Submission.Obl.Clifford__stripUniformJets
