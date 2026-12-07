-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/CellEnergy.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.ConvexPoincare
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.BandEnergy
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.BoxGrid

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.CellEnergy

open Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open HessianGradient SpectralBands MeasureTheory Set Filter Metric
open scoped ContDiff Topology ENNReal

noncomputable section

local instance : (volume : Measure BoxSpace).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _

private def cutoff : ContDiffBump (0 : BoxSpace) := ⟨5/4,3/2,by norm_num,by norm_num⟩

private def shrink (p : BoxSpace) := cutoff p • p

private theorem shrink_mem (p : BoxSpace) : shrink p ∈ ball 0 2 := by
  simp only [mem_ball,dist_zero_right]
  by_cases hp : ‖p‖ < 3/2
  · calc
      ‖shrink p‖ = cutoff p * ‖p‖ := by rw [shrink,norm_smul,Real.norm_of_nonneg cutoff.nonneg]
      _ ≤ 1*‖p‖ := mul_le_mul_of_nonneg_right cutoff.le_one (norm_nonneg _)
      _ < 2 := by linarith
  · have hr : cutoff.rOut ≤ dist p 0 := by
      rw [dist_zero_right]
      exact le_of_not_gt hp
    rw [shrink,cutoff.zero_of_le_dist hr,zero_smul,norm_zero]
    norm_num

private theorem shrink_id {p : BoxSpace} (hp : p ∈ closedBall 0 1) : shrink =ᶠ[𝓝 p] id := by
  simp only [mem_closedBall,dist_zero_right] at hp
  have h := cutoff.eventuallyEq_one_of_mem_ball (x := p) (by
    simp only [mem_ball,dist_zero_right]; change ‖p‖ < 5/4; linarith)
  filter_upwards [h] with q hq
  simp [shrink,show cutoff q = 1 from hq]

private theorem box_finrank : Module.finrank ℝ BoxSpace = 3 := by
  simp [BoxSpace,Module.finrank_prod,Complex.finrank_real_complex]

/-- The scalar Poincaré inequality needs regularity only on the double box. -/
theorem local_poincare {K : Set BoxSpace} (hK : IsCompact K) (hc : Convex ℝ K) (hsub : K ⊆ closedBall 0 1)
    {f : BoxSpace → ℝ} (hf : ContDiffOn ℝ 1 f (ball 0 2)) (hm : (∫ p in K, f p) = 0)
    {R : ℝ} (hR : ∀ x ∈ K, ∀ y ∈ K, ‖y-x‖ ≤ R) :
    (∫ p in K, (f p)^2) ≤ 16*R^2 * ∫ p in K, ‖fderiv ℝ f p‖^2 := by
  by_cases hzero : volume K = 0
  · simp [Measure.restrict_eq_zero.mpr hzero]
  have hvol : 0 < volume.real K := ENNReal.toReal_pos hzero hK.measure_lt_top.ne
  let F := f ∘ shrink
  have hs : ContDiff ℝ 1 shrink := cutoff.contDiff.smul contDiff_id
  have hF : ContDiff ℝ 1 F := contDiffOn_univ.mp (hf.comp hs.contDiffOn (fun p _ => shrink_mem p))
  have he (p) (hp : p ∈ K) : F =ᶠ[𝓝 p] f := (shrink_id (hsub hp)).fun_comp f
  have he₀ := setIntegral_congr_fun (μ := volume) hK.measurableSet (fun p hp => (he p hp).self_of_nhds)
  have he₁ := setIntegral_congr_fun (μ := volume) hK.measurableSet (fun p hp => congrArg (·^2) (he p hp).self_of_nhds)
  have he₂ := setIntegral_congr_fun (μ := volume) hK.measurableSet (fun p hp => congrArg (fun D : BoxSpace →L[ℝ] ℝ => ‖D‖^2) (he p hp).fderiv_eq)
  simpa only [he₁,he₂] using ConvexPoincare.mean_zero_energy volume box_finrank hK hc hvol F hF (he₀.trans hm) hR

/-- The eight real coordinates whose squares give the physical norm of a variation. -/
def coord : Fin 8 → Variation →L[ℝ] ℝ :=
  let s := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp spinPart
  let t := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp spinPart
  ![(ContinuousLinearMap.proj 0).comp formPart,(ContinuousLinearMap.proj 1).comp formPart,
    (ContinuousLinearMap.proj 2).comp formPart,Complex.reCLM.comp s,Complex.imCLM.comp s,
    Complex.reCLM.comp t,Complex.imCLM.comp t,gaugePart]

theorem metric_coords (v : Variation) : fiberPair v v = ∑ i, (coord i v)^2 := by
  rw [fiberPair_self]
  norm_num [coord,Fin.sum_univ_succ,Complex.sq_norm,Complex.normSq_apply]
  ring

def constant : ℝ := 16 * ∑ i, ‖coord i‖^2

theorem constant_nonneg : 0 ≤ constant := by unfold constant; positivity

/-- The eight-component Poincaré estimate on a chart cell uses only the mean of the variation. -/
theorem variation_poincare {K : Set BoxSpace} (hK : IsCompact K) (hc : Convex ℝ K)
    (hsub : K ⊆ closedBall 0 1) {V : BoxSpace → Variation} (hV : ContDiffOn ℝ 1 V (ball 0 2))
    (hm : (∫ x in K, V x) = 0) {R : ℝ} (hR : ∀ x ∈ K, ∀ y ∈ K, ‖y-x‖ ≤ R) :
    (∫ p in K, fiberPair (V p) (V p)) ≤ constant*R^2*(∫ p in K, ‖fderiv ℝ V p‖^2) := by
  have hwide : K ⊆ ball (0:BoxSpace) 2 := hsub.trans (closedBall_subset_ball (by norm_num))
  have hVi := (hV.continuousOn.mono hwide).integrableOn_compact (μ := volume) hK
  have hD := hV.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
  have hI := ((hD.norm.pow 2).mono hwide).integrableOn_compact (μ := volume) hK
  let q (i : Fin 8) (x : BoxSpace) := coord i (V x)
  have hq (i) : ContDiffOn ℝ 1 (q i) (ball 0 2) := (coord i).contDiff.comp_contDiffOn hV
  have hP (i : Fin 8) : (∫ p in K, (q i p)^2) ≤ 16*R^2*(‖coord i‖^2*(∫ p in K, ‖fderiv ℝ V p‖^2)) := by
    have hmean : (∫ p in K, q i p) = 0 := by rw [show (∫ p in K, q i p) = _ from (coord i).integral_comp_comm hVi,hm,map_zero]
    apply (local_poincare hK hc hsub (hq i) hmean hR).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← integral_const_mul]
    apply integral_mono_ae (((((hq i).continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).norm.pow 2).mono hwide).integrableOn_compact (μ := volume) hK) (hI.const_mul _)
    apply ae_restrict_of_forall_mem hK.measurableSet
    intro p hp
    have hd := ((hV p (hwide hp)).contDiffAt (isOpen_ball.mem_nhds (hwide hp))).differentiableAt (by norm_num)
    have heq : fderiv ℝ (q i) p = (coord i).comp (fderiv ℝ V p) := ((coord i).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
    change ‖fderiv ℝ (q i) p‖^2 ≤ ‖coord i‖^2*‖fderiv ℝ V p‖^2
    rw [heq,← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (coord i |>.opNorm_comp_le _)
  calc
    _ = ∫ p in K, ∑ i, (q i p)^2 := by simp only [metric_coords,q]
    _ = ∑ i, ∫ p in K, (q i p)^2 := integral_finsetSum _ fun i _ => (show IntegrableOn (fun p => (q i p)^2) K volume from ((hq i).continuousOn.fun_pow 2 |>.mono hwide).integrableOn_compact hK)
    _ ≤ ∑ i, 16*R^2*(‖coord i‖^2*(∫ p in K, ‖fderiv ℝ V p‖^2)) := Finset.sum_le_sum (fun i _ => hP i)
    _ = _ := by rw [← Finset.mul_sum,← Finset.sum_mul]; unfold constant; ring

end
end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.CellEnergy
