import Submission.Obl.Surgery__localizedTetrahedronTori.PeriodCoordinates
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Concatenation
import Submission.Obl.Configuration__tetrahedronIntegralProduct.TimeChange

/-! Changing the clock or the spatial coordinates of an integral on a
measurable part of the configuration space. The flat collars contribute
zero because the pulled-back top form contains the clock derivative. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.ClockPeriod
open Submission.Lib TetrahedronIntegral TetrahedronLocalization TetrahedronTorus
open Submission.Obl.Configuration__tetrahedronIntegralProduct
open MeasureTheory Set Filter Function Topology
open scoped ContDiff
noncomputable section

private abbrev active := Icc (1/4:ℝ) (3/4)

theorem monotone : Monotone endClock :=
  fun _ _ h ↦ Real.smoothTransition.monotone (by linarith)

private theorem shift_first (x : ℝ) : firstTime (x-1/4) = endClock x := by
  unfold firstTime endClock
  congr 1
  ring

theorem injOn : InjOn endClock active := by
  intro x hx y hy he
  have h := firstTime_injOn (x₁ := x-1/4) (x₂ := y-1/4) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    ⟨by linarith [hy.1],by linarith [hy.2]⟩ ((shift_first x).trans (he.trans (shift_first y).symm))
  linarith

theorem clock_image : endClock '' active = Icc 0 1 := by
  rw [smooth_endClock.continuous.continuousOn.image_Icc_of_monotoneOn (by norm_num : (1/4:ℝ) ≤ 3/4)
    (monotone.monotoneOn _),endClock_zero le_rfl,endClock_one le_rfl]

theorem zero_off_active {t : ℝ} (ht : t ∉ active) : deriv endClock t = 0 := by
  rcases not_and_or.mp ht with h | h
  · have he : endClock =ᶠ[𝓝 t] fun _ ↦ 0 := (gt_mem_nhds (lt_of_not_ge h)).mono fun x hx ↦ endClock_zero hx.le
    rw [he.deriv_eq,deriv_const]
  · have he : endClock =ᶠ[𝓝 t] fun _ ↦ 1 := (lt_mem_nhds (lt_of_not_ge h)).mono fun x hx ↦ endClock_one hx.le
    rw [he.deriv_eq,deriv_const]

private theorem active_sub : timeSlab active ⊆ configurations := by
  rintro z ⟨⟨hs,ht⟩,hv⟩
  exact ⟨⟨hs,⟨by change 0 ≤ z 1; linarith [ht.1],by change z 1 ≤ 1; linarith [ht.2]⟩⟩,hv⟩

theorem time_maps {z : Total} (hz : z ∈ configurations) : totalTime endClock z ∈ configurations := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa only [parameter,totalTime_apply,Fin.zero_ne_one,ite_false] using hz.1.1
  · change (totalTime endClock z) 1 ∈ Icc 0 1
    simp only [totalTime_apply,ite_true]
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · simpa only [funext (vertex_totalTime endClock z)] using hz.2

/-- Flattening the vertical parameter in the two collars preserves the
integral over any measurable subset, with its domain pulled back. -/
theorem integral_clock (η : ThreeForm PolarChart) {D : Set Total}
    (hD : MeasurableSet D) (hd : D ⊆ configurations) :
    (∫ z in configurations ∩ (totalTime endClock ⁻¹' D), density (pull (changeTime endClock) η) z) =
      ∫ z in D, density η z := by
  let C := totalTime endClock
  let A := timeSlab active ∩ (C ⁻¹' D)
  have hs := contDiff_totalTime smooth_endClock
  have hm := hD.preimage hs.continuous.measurable
  have ha : MeasurableSet A := (measurableSet_timeSlab measurableSet_Icc).inter hm
  have hi : InjOn C A := (totalTime_injOn injOn).mono inter_subset_left
  have him : C '' A = D := by
    change C '' (timeSlab active ∩ C ⁻¹' D) = D
    rw [image_inter_preimage]
    change (totalTime endClock '' timeSlab active) ∩ D = D
    rw [image_totalTime,clock_image,timeSlab_unit,inter_eq_right.mpr hd]
  have hred : (∫ z in configurations ∩ (C ⁻¹' D), density (pull (changeTime endClock) η) z) =
      ∫ z in A, density (pull (changeTime endClock) η) z := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_configurations.inter hm)
      (inter_subset_inter_left _ active_sub)
    rintro z ⟨⟨hz,he⟩,hn⟩
    have ht : z 1 ∉ active := fun h ↦ hn ⟨⟨⟨hz.1.1,h⟩,hz.2⟩,he⟩
    rw [density_changeTime η smooth_endClock hz.2,zero_off_active ht,zero_mul]
  rw [hred,← him,integral_image_eq_integral_abs_det_fderiv_smul volume ha
    (fun z _ ↦ (hs.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt) hi]
  apply setIntegral_congr_fun ha
  intro z hz
  change _ = |(fderiv ℝ (totalTime endClock) z).det| • _
  rw [density_changeTime η smooth_endClock hz.1.2,det_fderiv_totalTime smooth_endClock,
    abs_of_nonneg monotone.deriv_nonneg,smul_eq_mul]

theorem integral_clock_full (η : ThreeForm PolarChart) :
    (∫ z in configurations, density (pull (changeTime endClock) η) z) = ∫ z in configurations, density η z := by
  simpa only [inter_eq_left.mpr (show configurations ⊆ totalTime endClock ⁻¹' configurations from fun _ hz ↦ time_maps hz)]
    using integral_clock η measurableSet_configurations Subset.rfl

theorem integral_fiber (g : FiberCoordinates) (η : ThreeForm PolarChart) {D : Set Total}
    (hD : MeasurableSet D) (hd : D ⊆ configurations) :
    (∫ z in g.total ⁻¹' D, density (pull g.polar η) z) = ∫ z in D, density η z := by
  have hm := hD.preimage g.smooth_total.continuous.measurable
  have onto : Surjective g.total := fun z ↦ ⟨g.symm.total z,g.total_symm z⟩
  have hi : g.total '' (g.total ⁻¹' D) = D := onto.image_preimage D
  calc
    _ = ∫ z in g.total ⁻¹' D, |(fderiv ℝ g.total z).det| • density η (g.total z) := by
      apply setIntegral_congr_fun hm
      intro z hz
      change density (pull g.polar η) z = |(fderiv ℝ g.total z).det| • density η (g.total z)
      rw [g.density_pull_polar η ((g.configurations_total z).mp (hd hz)),abs_of_pos (g.positive_det_total z),smul_eq_mul]
    _ = _ := by
      have H := integral_image_eq_integral_abs_det_fderiv_smul volume hm
        (fun z _ ↦ (g.smooth_total.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
        (Function.LeftInverse.injective g.symm_total).injOn (density η)
      rwa [hi,eq_comm] at H

end
end Submission.Obl.Surgery__localizedTetrahedronTori.ClockPeriod
