import Submission.Obl.Surgery__localizedTetrahedronTori.ClockChambers
import Submission.Obl.Configuration__tetrahedronSignedAreaFormula.RadialMeasure

/-! Only the ordinary form on the open fundamental strip is needed to
compare the period of a wrapped cylinder to its original square. -/
namespace Submission.Obl.Surgery__localizedTetrahedronTori.ClockPeriod
open Submission.Lib TetrahedronIntegral TetrahedronLocalization TetrahedronTorus
open Submission.Obl.Configuration__tetrahedronIntegralProduct
open Submission.Obl.Configuration__existsClutchingPropagator (pull_eq_of_value)
open MeasureTheory Set Function Filter Topology
open scoped ContDiff Manifold
noncomputable section

def cylinderPair (g : FiberCoordinates) : PairChart → PairChart := changeTime endClock ∘ g.pair

theorem smooth_cylinderPair (g : FiberCoordinates) : ContDiff ℝ ∞ (cylinderPair g) :=
  (contDiff_changeTime smooth_endClock).comp g.smooth_pair

/-- On the open fundamental interval the universal-cover spatial change
is exactly the inverse path evaluated at the flattened geometric time. -/
theorem cylinderPair_isotopy {d : E ≃ₘ[ℝ] E} (I : MonodromyIsotopy d) (z : PairChart)
    (hz : z.1.2 ∈ Ioo (0:ℝ) 1) :
    cylinderPair (FiberCoordinates.ofIsotopy I).symm z =
      ((z.1.1,endClock z.1.2),(I.path (endClock z.1.2)).symm z.2.1,(I.path (endClock z.1.2)).symm z.2.2) := by
  have hfloor : ⌊z.1.2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hz.1.le,hz.2⟩
  have he : I.lift z.1.2 = I.path (endClock z.1.2) := by
    ext1 x
    change (d.toEquiv ^ ⌊z.1.2⌋) (I.path (endClock (Int.fract z.1.2)) x) = _
    simp [Int.fract,hfloor]
  change ((z.1.1,endClock z.1.2),(I.lift z.1.2).symm z.2.1,(I.lift z.1.2).symm z.2.2) = _
  rw [he]

theorem interior_cylinder (g : FiberCoordinates) (η : ThreeForm PolarChart) {z : PairChart} (hz : z.2.1 ≠ z.2.2) :
    interior (pull g.polar (pull (changeTime endClock) η)) z = pull (cylinderPair g) (interior η) z := by
  rw [g.interior_pull_polar _ hz,pull_eq_of_value g.pair (interior_changeTime η smooth_endClock ((g.map z.1).injective.ne hz)),
    pull_comp_at _ (g.smooth_pair.differentiable (by simp) z) ((contDiff_changeTime smooth_endClock).differentiable (by simp) _)]
  rfl

/-- Compare forms only at separated points, at times strictly between
the two seams. All the base-tangent slots enter the comparison. -/
def AgreesOnStrip (g : FiberCoordinates) (θ η : ThreeForm PolarChart) : Prop :=
  ∀ z : PairChart, z.1.2 ∈ Ioo (0:ℝ) 1 → z.2.1 ≠ z.2.2 →
    interior θ z = pull (cylinderPair g) (interior η) z

private theorem density_strip {g : FiberCoordinates} {θ η : ThreeForm PolarChart}
    (he : AgreesOnStrip g θ η) {z : Total} (hz : z ∈ TetrahedronDegree.configurationInterior) :
    density θ z = density (pull g.polar (pull (changeTime endClock) η)) z := by
  unfold density
  apply congrArg (fun c : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ ↦ DiskGraphForms.edgeWedge c _)
  funext i
  have hd : (edgeProjection i z).2.1 ≠ (edgeProjection i z).2.2 :=
    hz.2.ne ((by decide : ∀ (e : Fin 6), (![0,0,0,1,1,2] e : Fin 4) ≠ ![1,2,3,2,3,3] e) i)
  exact pull_eq_of_value _ ((he (edgeProjection i z) hz.1.2 hd).trans (interior_cylinder g η hd).symm)

theorem integral_strip {g : FiberCoordinates} {θ η : ThreeForm PolarChart} (he : AgreesOnStrip g θ η)
    {D : Set Total} (hD : MeasurableSet D) (hd : D ⊆ configurations) :
    (∫ z in D, density θ z) = ∫ z in D, density (pull g.polar (pull (changeTime endClock) η)) z := by
  apply setIntegral_congr_ae hD
  filter_upwards [Submission.Obl.Configuration__tetrahedronSignedAreaFormula.configurations_ae_interior] with z hz h
  exact density_strip he (hz.mp (hd h))

theorem period_strip {g : FiberCoordinates} {θ η : ThreeForm PolarChart} (he : AgreesOnStrip g θ η) :
    (∫ z in configurations, density θ z) = ∫ z in configurations, density η z := by
  rw [integral_strip he measurableSet_configurations Subset.rfl,g.integral_pull_polar,integral_clock_full]

theorem labelled_strip {g : FiberCoordinates} {θ η : ThreeForm PolarChart} (he : AgreesOnStrip g θ η)
    (U : Regions) (π : Equiv.Perm (Fin 4)) :
    (∫ z in chamber (fiberRegions g (clockRegions U)).piece π, density θ z) =
      ∫ z in chamber U.piece π, density η z := by
  rw [integral_strip he (measurableSet_chamber _ π) (fun _ h ↦ h.1),fiber_clock_labelled]
  exact (fiberRegions g (clockRegions U)).measurable

end
end Submission.Obl.Surgery__localizedTetrahedronTori.ClockPeriod
