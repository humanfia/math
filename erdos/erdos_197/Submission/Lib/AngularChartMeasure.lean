-- Adapted from: here:o019
import Submission.Lib.StationaryArcKernels

/-! Pulling full-model Haar almost-everywhere assertions back along a real angular
lift and the angular kernel. The real coordinate may range over the entire line. -/

namespace Submission.Lib.AngularChartMeasure

open MeasureTheory Function Filter Set
open Submission.Lib.RankedDilation Submission.Lib.PhaseFibreGeometry Submission.Lib.StationaryArcKernels

/-- A measurable homomorphism onto a subgroup carrying an invariant probability
measure pulls its null sets back to null sets for a translation-invariant source.
The source measure may be infinite. -/
theorem quasiMeasurePreserving_of_range {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableAdd X] [MeasurableAdd₂ Y]
    (μ : Measure X) [SFinite μ] [μ.IsAddLeftInvariant] (ν : Measure Y) [IsProbabilityMeasure ν]
    (f : X →+ Y) (hf : Measurable f) (hs : ∀ᵐ y ∂ν, y ∈ f.range)
    (hi : ∀ x : X, MeasurePreserving (fun y ↦ f x+y) ν ν) : QuasiMeasurePreserving f μ ν := by
  refine ⟨hf.aemeasurable, Measure.AbsolutelyContinuous.mk fun E hE hzero ↦ ?_⟩
  have hpair : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f x+y ∉ E := .of_forall fun x ↦
    (hi x).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp hzero)
  have hp := (Measure.ae_ae_comm (p := fun x y ↦ f x+y ∉ E)
    (((hf.comp measurable_fst).add measurable_snd) hE).compl).mp hpair
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := (hs.and hp).exists
  rw [Measure.map_apply hf hE]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [(measurePreserving_add_left μ (-a)).quasiMeasurePreserving.ae ha] with x hx
  simpa only [map_add,map_neg,neg_add_cancel_comm,mem_preimage] using hx

/-- Haar-null sets in the model phase space are null in lifted angular coordinates
for Lebesgue-almost every real angle and Haar-almost every angular kernel site. -/
theorem quasiMeasurePreserving_angular_chart {m : Model} {e : Bool → ℕ → ℕ}
    (hm : m.Realizes e) {γ : Coeff} (C : KernelChart m γ) :
    QuasiMeasurePreserving (fun z : ℝ × angleKernel m γ ↦ C.lift z.1+(z.2 : Phase))
      (volume.prod C.haar) m.haar := by
  let : C.haar.IsAddHaarMeasure := C.isHaar
  let : IsProbabilityMeasure C.haar := ⟨C.mass⟩
  let : IsProbabilityMeasure m.haar := ⟨hm.2.2.2.2.1⟩
  let : SecondCountableTopology Torus := EMetric.secondCountable_of_sigmaCompact _
  let : SecondCountableTopology Phase := inferInstanceAs (SecondCountableTopology (ℕ → Torus))
  let : SecondCountableTopology (angleKernel m γ) := TopologicalSpace.Subtype.secondCountableTopology _
  let K := angleKernel m γ
  let f : ℝ × K →+ Phase := C.lift.comp (.fst ℝ K) + K.subtype.comp (.snd ℝ K)
  have hf : Measurable f := (C.continuous_lift.measurable.comp measurable_fst).add
    (measurable_subtype_coe.comp measurable_snd)
  refine quasiMeasurePreserving_of_range (volume.prod C.haar) m.haar f hf ?_ fun z ↦
    ⟨measurable_const_add _,hm.2.2.2.2.2.2.1 _ (m.group.add_mem (C.lift_mem _).1 z.2.property.1)⟩
  filter_upwards [hm.2.2.2.2.2.1] with p hp
  let t : ℝ := ((AddCircle.equivIco (1 : ℝ) 0 (evalChar γ p)) : Ico (0 : ℝ) (0+1))
  have ht : (t : Torus) = evalChar γ p := AddCircle.coe_equivIco
  let k : K := ⟨p-C.lift t,m.group.sub_mem hp (C.lift_mem _).1,
    (show evalChar γ (p-C.lift t) = 0 by rw [map_sub,show evalChar γ (C.lift t) = _ from C.angle_lift t,ht,sub_self])⟩
  exact ⟨(t,k),show C.lift t+(p-C.lift t)=p by abel⟩

end Submission.Lib.AngularChartMeasure
