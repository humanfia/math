import Submission.Obl.Surgery__stationaryMeridianMoment.ConeRows

/-! # Evaluation of the actual four-dimensional stationary endpoint -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.ConeIntegral
open Submission.Lib.SurgeryVertex
open Area Area.StationaryConeChart Area.GreenRectangle ConeMeasure
open Set Function Filter Topology MeasureTheory
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism
open scoped ContDiff
noncomputable section

variable (S : Stationary) (F : S.Flags)

private theorem continuous_density : ContinuousOn (End.density S F) (physical S) := by
  apply ContinuousOn.congr (f := Box.value (End.fields S F))
  · intro x hx
    obtain ⟨ha,hb,hv⟩ := End.regular S F hx
    have hf : ContDiffAt ℝ ∞ (End.fields S F) x := ha.prodMk (hb.prodMk hv)
    exact ((ContinuousAlternatingMap.apply ℝ X ℝ Submission.Lib.CubicalGraphStokes.coordinateFrame).continuous.continuousAt.comp
      (smooth_pull hf MeridianForm.smooth_form.contDiffAt).continuousAt).continuousWithinAt
  · intro x hx
    exact (End.value S F hx).symm

set_option maxHeartbeats 1200000 in
private theorem integrable_param :
    IntegrableOn (fun z : ℂ × Q ↦ (fderiv ℝ (chart S) (insert z.1 z.2)).det *
      End.density S F (chart S (insert z.1 z.2))) (cap S ×ˢ box) := by
  apply ContinuousOn.integrableOn_compact ((cap_compact S).prod isCompact_Icc)
  have hj : Continuous (fun x : X ↦ (fderiv ℝ (chart S) x).det) :=
    ContinuousLinearMap.continuous_det.comp ((smooth_chart S).continuous_fderiv (by simp))
  let ins : ℂ × Q → X := fun z ↦ insert z.1 z.2
  let target : ℂ × Q → X := chart S ∘ ins
  have maps : MapsTo target (cap S ×ˢ box) (physical S) := fun z hz ↦ chart_mem S ((insert_mem S).mpr hz)
  have hc : ContinuousOn target (cap S ×ˢ box) := ((smooth_chart S).continuous.comp insert_smooth.continuous).continuousOn
  have hd : ContinuousOn ((End.density S F) ∘ target) (cap S ×ˢ box) := (continuous_density S F).comp hc maps
  have hJ : ContinuousOn ((fun x : X ↦ (fderiv ℝ (chart S) x).det) ∘ ins) (cap S ×ˢ box) :=
    (hj.comp insert_smooth.continuous).continuousOn
  exact hJ.mul hd

private def integrand (x : X) : ℝ := (fderiv ℝ (chart S) x).det * End.density S F (chart S x)

private theorem ray_mass (w : ℂ) (hw : w ∈ cap S) :
    (∫ q in box, integrand S F (insert w q)) = weight S w := by
  let d := MeridianRectangle.density (StaticRectangleArea.fields S F w)
  have he : (∫ q in box, integrand S F (insert w q)) = ∫ q in box, -(d q)*weight S w :=
    setIntegral_congr_fun isClosed_Icc.measurableSet (fun q hq ↦ ConeRows.density S F hw hq)
  have ha : (∫ q in box, d q) = -1 := StaticRectangleArea.area S F ⟨w,hw⟩
  rw [he,integral_mul_const,integral_neg,ha]
  ring

/-- The inward radial coordinate has positive Cartesian Jacobian in height-first
order. The reversed tunnel rows cancel the negative rectangle winding. The
reflected spherical cap contributes its full normalized mass of one. -/
theorem value : (∫ x in Coordinates.domain S, End.density S F x) = 1 := by
  calc
    _ = ∫ x in domain S, integrand S F x := integral_chart S _ (ConeSphere.density_outside S F)
    _ = ∫ w in cap S, ∫ q in box, integrand S F (insert w q) := fubini S (integrand S F) (integrable_param S F)
    _ = ∫ w in cap S, weight S w := setIntegral_congr_fun (cap_closed S).measurableSet (ray_mass S F)
    _ = 1 := weight_mass S

end
end Submission.Obl.Surgery__stationaryMeridianMoment.ConeIntegral
