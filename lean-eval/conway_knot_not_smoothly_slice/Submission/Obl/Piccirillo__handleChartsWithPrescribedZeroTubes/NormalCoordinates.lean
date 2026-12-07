import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes.Clock

namespace Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

open Function Set Filter Quaternion LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.PantsBlock (Tube)
open Submission.Obl.Piccirillo__existsZeroFraming
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__compressZeroFramingInCollar (tubeDomain tubeDomain_subset collar_open attach_unit)
open scoped Topology ContinuousMap ContDiff

noncomputable section

private theorem commute_iff_parallel (q : ℍ) (v : R3) (hv : v ≠ 0) :
    q * quatOf v = quatOf v * q ↔ ∃ k : ℝ, k • v = vecOf q := by
  constructor
  · intro h
    have hI := congrArg QuaternionAlgebra.imI h
    have hJ := congrArg QuaternionAlgebra.imJ h
    have hK := congrArg QuaternionAlgebra.imK h
    simp only [Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] at hI hJ hK
    change q.re * v 0 + q.imI * 0 + q.imJ * v 2 - q.imK * v 1 =
      0 * q.imI + v 0 * q.re + v 1 * q.imK - v 2 * q.imJ at hI
    change q.re * v 1 - q.imI * v 2 + q.imJ * 0 + q.imK * v 0 =
      0 * q.imJ - v 0 * q.imK + v 1 * q.re + v 2 * q.imI at hJ
    change q.re * v 2 + q.imI * v 1 - q.imJ * v 0 + q.imK * 0 =
      0 * q.imK + v 0 * q.imJ - v 1 * q.imI + v 2 * q.re at hK
    have cross (i j : Fin 3) : vecOf q i * v j = vecOf q j * v i := by
      fin_cases i <;> fin_cases j <;> simp [vecOf]
      all_goals linarith only [hI,hJ,hK]
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hn
      exact hv (by ext i; exact hn i)
    refine ⟨vecOf q i / v i, ?_⟩
    ext j
    change vecOf q i / v i * v j = vecOf q j
    rw [div_mul_eq_mul_div, div_eq_iff hi]
    exact cross i j
  · rintro ⟨k,h⟩
    have eq : q = (q.re : ℍ) + k • quatOf v := by
      rw [← map_smul,h]
      exact Quaternion.ext q _ (by simp [quatOf]) (by simp [quatOf,vecOf]) (by simp [quatOf,vecOf]) (by simp [quatOf,vecOf])
    conv_lhs => rw [eq,add_mul,smul_mul_assoc,coe_mul_eq_smul]
    conv_rhs => rw [eq,mul_add,mul_smul_comm,mul_coe_eq_smul]

namespace TubeData

variable {J : Knot} {t : Tube} (d : TubeData J t)

include d in
theorem core_inside (x : Clock) : core J x ∈ t '' tubeDomain :=
  ⟨(d.clock x,0),⟨d.clock_mem x,by change radius 0 < 2; rw [radius_zero]; norm_num⟩,d.mark x⟩

theorem at_core (x : Clock) : d.q (core J x) = (d.clock x,0) := by
  rw [← d.mark x]
  exact d.left_inv ⟨d.clock_mem x,by change radius 0 < 2; rw [radius_zero]; norm_num⟩

def normalCoord (x : R3) : R3 →L[ℝ] Plane :=
  ContinuousLinearMap.snd ℝ Plane Plane ∘L fderiv ℝ d.q x

def fiber (x : Clock) : Plane → R3 := fun v => t (d.clock x,v)

theorem fiber_smooth (hz : IsZeroFraming J t) (x : Clock) : ContDiffAt ℝ ∞ (d.fiber x) 0 := by
  have hm := tubeDomain_subset (show (d.clock x,0) ∈ tubeDomain from ⟨d.clock_mem x,by
    change radius 0 < 2; rw [radius_zero]; norm_num⟩)
  have sa := hz.1.contDiffAt (collar_open.mem_nhds hm)
  have hh := (sa.comp (0 : Plane) (contDiffAt_const (c := d.clock x) |>.prodMk contDiffAt_id)).fst
  exact hh.congr_of_eventuallyEq (Eventually.of_forall (fun v => (congrArg Prod.fst (attach_unit t (d.clock_mem x) v)).symm))

theorem normal_fiber (hz : IsZeroFraming J t) (x : Clock) (v : Plane) :
    d.normalCoord (core J x) (fderiv ℝ (d.fiber x) 0 v) = v := by
  have hq : DifferentiableAt ℝ d.q (d.fiber x 0) := by
    change DifferentiableAt ℝ d.q (t (d.clock x,0))
    rw [d.mark]
    exact (d.q_smooth _ (d.core_inside x)).differentiableAt (by decide)
  have h := (hq.hasFDerivAt.comp 0 ((d.fiber_smooth hz x).differentiableAt (by decide)).hasFDerivAt).snd
  have eq : (fun v => (d.q (d.fiber x v)).2) =ᶠ[𝓝 (0 : Plane)] id := by
    filter_upwards [radius_cont.continuousAt.eventually_lt_const (show radius 0 < 2 by rw [radius_zero]; norm_num)] with z hz'
    exact congrArg Prod.snd (d.left_inv (show (d.clock x,z) ∈ tubeDomain from ⟨d.clock_mem x,hz'⟩))
  have df := h.fderiv.symm.trans (eq.fderiv_eq.trans (fderiv_id (𝕜 := ℝ)))
  change (fderiv ℝ d.q (core J x) (fderiv ℝ (d.fiber x) 0 v)).2 = v
  rw [← d.mark x]
  exact congrArg (fun A : Plane →L[ℝ] Plane => A v) df

theorem fiber_first (hz : IsZeroFraming J t) (x : Clock) : d.W (0,x) = fderiv ℝ (d.fiber x) 0 (1,0) := by
  have eq : (fun w => attach t (d.clock x,w)) = fun w => (d.fiber x w,(0:ℝ)) :=
    funext (attach_unit t (d.clock_mem x))
  have h := d.first x
  rw [eq, (((d.fiber_smooth hz x).differentiableAt (by decide)).hasFDerivAt.prodMk
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0:Plane))).fderiv] at h
  exact congrArg Prod.fst h

theorem normal_velocity (x : Clock) : d.normalCoord (core J x) (coreVelocity J x) = 0 := by
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective x
  have hq := (d.q_smooth _ (d.core_inside s)).differentiableAt (by decide)
  have e : (fun s => (d.q (J.curve s)).2) = fun _ => (0:Plane) :=
    funext fun a => congrArg Prod.snd (d.at_core a)
  have h := (hq.hasFDerivAt.snd.comp_hasDerivAt s ((J.smooth.differentiable (by decide) s).hasDerivAt)).deriv
  change deriv (fun s => (d.q (J.curve s)).2) s = _ at h
  rw [e,deriv_const] at h
  exact h.symm

def quotient : C(Clock,ℍ →L[ℝ] ℂ) where
  toFun x := (Complex.equivRealProdCLM.symm : Plane →L[ℝ] ℂ) ∘L d.normalCoord (core J x) ∘L vecOf
  continuous_toFun := continuous_const.clm_comp ((continuous_const.clm_comp
    (continuous_iff_continuousAt.mpr fun x => ((d.q_smooth _ (d.core_inside x)).continuousAt_fderiv
      (by decide)).comp (core J).continuous.continuousAt)).clm_comp continuous_const)

theorem quotient_ker (hz : IsZeroFraming J t) (x : Clock) (q : ℍ) :
    d.quotient x q = 0 ↔ q * (knotSecants J).tan x = (knotSecants J).tan x * q := by
  let v := coreVelocity J x
  have hv : v ≠ 0 := by obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective x; exact J.immersion s
  let L := d.normalCoord (core J x)
  have sur : Surjective L := fun z => ⟨_,d.normal_fiber hz x z⟩
  have dim := L.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top] at dim
  norm_num [Plane,Module.finrank_prod,R3,finrank_euclideanSpace_fin] at dim
  have ke : L.ker = ℝ ∙ v := eq_span_singleton_of_mem_of_finrank_eq_one (by omega)
    (d.normal_velocity x) hv
  have hn : ‖quatOf v‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (quat_ne_zero hv))
  rw [knot_tan]
  change Complex.equivRealProdCLM.symm (L (vecOf q)) = 0 ↔ q * (‖quatOf v‖⁻¹ • quatOf v) = (‖quatOf v‖⁻¹ • quatOf v) * q
  rw [map_eq_zero_iff _ Complex.equivRealProdCLM.symm.injective, mul_smul_comm,smul_mul_assoc,
    (smul_right_injective ℍ hn).eq_iff,commute_iff_parallel _ _ hv]
  change vecOf q ∈ L.ker ↔ _
  rw [ke,Submodule.mem_span_singleton]

end TubeData
end
end Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
