import Submission.Obl.Surgery__cutTorusClutchingPeriod.Spoke
import Submission.Obl.Surgery__cutTorusClutchingPeriod.GraphChart
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Cover

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Spoke

open Submission.Lib TetrahedronIntegral TetrahedronDegree Configuration__tetrahedronSignedAreaFormula
open MeasureTheory Set Function
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def liftBase (h : Base → Base) (z : Base × Y) : Base × Y := (h z.1,z.2)

theorem smooth_liftBase {h : Base → Base} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (liftBase (Y := Y) h) := (hh.comp contDiff_fst).prodMk contDiff_snd

theorem interior_liftBase {h : Base → Base} (hh : ContDiff ℝ ∞ h)
    (θ : ThreeForm PolarChart) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    interior (pull (liftBase h) θ) z = pull (liftBase h) (interior θ) z := by
  apply pull_commute θ (f := pairPolar) (g := pairPolar) (A := liftBase h) (B := liftBase h)
    rfl ((smoothAt_pairPolar hd).differentiableAt (by simp))
    ((smooth_liftBase hh).differentiable (by simp) _) ((smooth_liftBase hh).differentiable (by simp) _)
    ((smoothAt_pairPolar (z := liftBase h z) hd).differentiableAt (by simp))

theorem density_base {h : Base → Base} (hh : ContDiff ℝ ∞ h) (θ : ThreeForm PolarChart)
    {z : Total} (hd : Injective (vertex z)) :
    density (pull (liftBase h) θ) z = (fderiv ℝ h (parameter z)).det * density θ (onBase h z) := by
  rw [← det_onBase (hh.differentiable (by simp) _)]
  apply density_of_edge_pullbacks
  intro i
  have hn : (edgeProjection i z).2.1 ≠ (edgeProjection i z).2.2 := hd.ne (by fin_cases i <;> decide)
  have H : liftBase h ∘ edgeProjection i = edgeProjection i ∘ onBase h := by
    funext w
    simp [liftBase,edgeProjection,onBase,parameter_blocks_symm,vertex_blocks_symm]
  have hs : ContDiff ℝ ∞ (edgeProjection i) := by unfold edgeProjection vertex parameter; fun_prop
  exact (pull_eq_at (edgeProjection i) (interior_liftBase hh θ hn)).trans
    (pull_commute _ H (hs.differentiable (by simp) _) ((smooth_liftBase hh).differentiable (by simp) _)
      ((smooth_onBase hh).differentiable (by simp) _) (hs.differentiable (by simp) _))

private def coreTotal : Set Total := {z | parameter z ∈ core ∧ Injective (vertex z)}

private theorem core_subset : coreTotal ⊆ configurations := by
  intro z hz
  obtain ⟨⟨a,b⟩,hd⟩ := hz
  exact ⟨⟨⟨by linarith [a.1],a.2.le⟩,⟨by linarith [b.1],by linarith [b.2]⟩⟩,hd⟩

private theorem measurable_core : MeasurableSet coreTotal := by
  have he : coreTotal = configurations ∩ (parameter ⁻¹' core) := by
    ext z
    exact ⟨fun h ↦ ⟨core_subset h,h.1⟩, fun h ↦ ⟨h.2,h.1.2⟩⟩
  rw [he]
  have hp : Continuous parameter := continuous_fst.comp configBlocks.continuous
  exact TetrahedronLocalization.measurableSet_configurations.inter
    ((measurableSet_Ioo.prod measurableSet_Ioo).preimage hp.measurable)

private theorem image_core : onBase high '' coreTotal = configurationInterior := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    change parameter (configBlocks.symm _) ∈ _ ∧ Injective (vertex (configBlocks.symm _))
    rw [parameter_blocks_symm,vertex_blocks_symm]
    exact ⟨high_maps_core hz.1,hz.2⟩
  · intro hw
    obtain ⟨q,hq,h⟩ := high_surj hw.1
    let z := configBlocks.symm (q,vertex w)
    have hp : parameter z = q := parameter_blocks_symm _
    have hv : vertex z = vertex w := vertex_blocks_symm _
    refine ⟨z,⟨hp ▸ hq,hv ▸ hw.2⟩,?_⟩
    apply configBlocks.injective
    rw [onBase, configBlocks.apply_symm_apply, hp,hv,h]
    rfl

private theorem inj_core : InjOn (onBase high) coreTotal := by
  intro z hz w hw he
  have h := configBlocks.symm.injective he
  apply configBlocks.injective
  change (parameter z,vertex z) = (parameter w,vertex w)
  exact Prod.ext (high_inj hz.1 hw.1 (congrArg Prod.fst h)) (show vertex z = vertex w from congrArg Prod.snd h)

theorem integral_high (f : Total → ℝ) :
    (∫ z in configurations, (fderiv ℝ high (parameter z)).det * f (onBase high z)) =
      ∫ w in configurations, f w := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero TetrahedronLocalization.measurableSet_configurations core_subset
    (f := fun z ↦ (fderiv ℝ high (parameter z)).det * f (onBase high z)) (by
      intro z hz
      rw [det_high_zero (fun h ↦ hz.2 ⟨h,hz.1.2⟩),zero_mul])]
  conv_rhs => rw [setIntegral_congr_set configurations_ae_interior,← image_core,
    integral_image_eq_integral_abs_det_fderiv_smul volume measurable_core
      (fun z _ ↦ ((smooth_onBase smooth_high).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
      inj_core]
  apply setIntegral_congr_fun measurable_core
  intro z _
  dsimp only
  rw [det_onBase (smooth_high.differentiable (by simp) _),abs_of_nonneg (det_high_nonneg _),smul_eq_mul]

theorem integral_high_form (θ : ThreeForm PolarChart) :
    (∫ z in configurations, density (pull (liftBase high) θ) z) =
      ∫ z in configurations, density θ z := by
  refine (setIntegral_congr_fun TetrahedronLocalization.measurableSet_configurations
    (fun z hz ↦ density_base smooth_high θ hz.2)).trans (integral_high _)

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod.Spoke
