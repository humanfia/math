import Submission.Obl.Surgery__localizedTetrahedronTori.ClockPeriod

/-! The labelled regions under the changes from the square to the
periodic chart. All labels and their permutations use the same map. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.ClockPeriod
open Submission.Lib TetrahedronIntegral TetrahedronLocalization TetrahedronTorus
open Submission.Obl.Configuration__tetrahedronIntegralProduct
open MeasureTheory Set Function
open scoped ContDiff
noncomputable section

def pullRegions (f : Base × E → Base × E) (hf : Measurable f) (U : Regions) : Regions where
  piece i := f ⁻¹' U.piece i
  measurable i := (U.measurable i).preimage hf
  disjoint _ _ h := (U.disjoint _ _ h).preimage f

def clockRegions (U : Regions) : Regions :=
  pullRegions (changeTime endClock) (contDiff_changeTime smooth_endClock).continuous.measurable U

def fiberRegions (g : FiberCoordinates) (U : Regions) : Regions :=
  pullRegions (fun w ↦ (w.1,g.map w.1 w.2)) (continuous_fst.prodMk g.smooth.continuous).measurable U

variable (U : Regions) (π : Equiv.Perm (Fin 4))

private theorem times_vertex (z : Total) (i : Fin 4) :
    (parameter (totalTime endClock z),vertex (totalTime endClock z) i) =
      changeTime endClock (parameter z,vertex z i) := by
  simp [changeTime,parameter,totalTime_apply,vertex_totalTime]

theorem chamber_clock : chamber (clockRegions U).piece π =
    configurations ∩ (totalTime endClock ⁻¹' chamber U.piece π) := by
  ext z
  change (_ ∧ ∀ i, changeTime endClock (parameter z,vertex z i) ∈ U.piece (π i)) ↔
    _ ∧ _ ∧ ∀ i, (parameter (totalTime endClock z),vertex (totalTime endClock z) i) ∈ U.piece (π i)
  simp only [times_vertex]
  exact ⟨fun h ↦ ⟨h.1,time_maps h.1,h.2⟩,fun h ↦ ⟨h.1,h.2.2⟩⟩

theorem chamber_fiber (g : FiberCoordinates) : chamber (fiberRegions g U).piece π = g.total ⁻¹' chamber U.piece π := by
  ext z
  change (z ∈ configurations ∧ ∀ i, (parameter z,g.map (parameter z) (vertex z i)) ∈ U.piece (π i)) ↔
    g.total z ∈ configurations ∧ ∀ i, (parameter (g.total z),vertex (g.total z) i) ∈ U.piece (π i)
  simp only [g.configurations_total,g.total_parameter,g.total_vertex]

theorem clock_labelled (η : ThreeForm PolarChart) :
    (∫ z in chamber (clockRegions U).piece π, density (pull (changeTime endClock) η) z) =
      ∫ z in chamber U.piece π, density η z := by
  rw [chamber_clock]
  exact integral_clock η (measurableSet_chamber U.measurable π) (fun _ h ↦ h.1)

theorem fiber_labelled (g : FiberCoordinates) (η : ThreeForm PolarChart) :
    (∫ z in chamber (fiberRegions g U).piece π, density (pull g.polar η) z) =
      ∫ z in chamber U.piece π, density η z := by
  rw [chamber_fiber]
  exact integral_fiber g η (measurableSet_chamber U.measurable π) (fun _ h ↦ h.1)

theorem clock_fiber_labelled (g : FiberCoordinates) (η : ThreeForm PolarChart) :
    (∫ z in chamber (clockRegions (fiberRegions g U)).piece π, density (pull (changeTime endClock) (pull g.polar η)) z) =
      ∫ z in chamber U.piece π, density η z := by
  rw [clock_labelled,fiber_labelled]

theorem fiber_clock_labelled (g : FiberCoordinates) (η : ThreeForm PolarChart) :
    (∫ z in chamber (fiberRegions g (clockRegions U)).piece π, density (pull g.polar (pull (changeTime endClock) η)) z) =
      ∫ z in chamber U.piece π, density η z := by
  rw [fiber_labelled,clock_labelled]

end
end Submission.Obl.Surgery__localizedTetrahedronTori.ClockPeriod
