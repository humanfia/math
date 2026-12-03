module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/MeasureTheory/Measure/FiniteMeasure.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter
open Filter Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

open _root_.MeasureTheory

theorem continuous_integral_continuousMap_of_compact {Space : Type*}
    [TopologicalSpace Space] [CompactSpace Space] [MeasurableSpace Space] [BorelSpace Space]
    (measure : Measure Space) [IsFiniteMeasure measure] :
    Continuous (fun test : C(Space, ℝ) ↦ ∫ point, test point ∂measure) := by
  let bound : ℝ≥0 := ⟨measure.real univ, measureReal_nonneg⟩
  refine ((lipschitzWith_iff_dist_le_mul (K := bound)).mpr ?_).continuous
  intro first second
  have hfirst : Integrable (fun point ↦ first point) measure :=
    (BoundedContinuousFunction.mkOfCompact first).integrable _
  have hsecond : Integrable (fun point ↦ second point) measure :=
    (BoundedContinuousFunction.mkOfCompact second).integrable _
  change dist (∫ point, first point ∂measure) (∫ point, second point ∂measure) ≤
    measure.real univ * dist first second
  rw [dist_eq_norm, ← integral_sub hfirst hsecond, dist_eq_norm]
  exact (BoundedContinuousFunction.mkOfCompact (first - second)).norm_integral_le_mul_norm measure

theorem firstCountableTopology_finiteMeasure_mass_le {Space : Type*}
    [TopologicalSpace Space] [CompactSpace Space] [MetrizableSpace Space]
    [MeasurableSpace Space] [BorelSpace Space] (bound : ℝ≥0) :
    FirstCountableTopology {measure : FiniteMeasure Space | measure.mass ≤ bound} := by
  classical
  let : CompactSpace {measure : FiniteMeasure Space | measure.mass ≤ bound} :=
    isCompact_iff_compactSpace.mp
      (isCompact_setOfPred_finiteMeasure_le_of_compactSpace Space bound)
  obtain ⟨tests, hcount, hdense⟩ := exists_countable_dense (C(Space, ℝ))
  let : Countable tests := hcount.to_subtype
  let evaluate (measure : {measure : FiniteMeasure Space | measure.mass ≤ bound})
      (test : tests) : ℝ := ∫ point, test.val point ∂(measure.val : Measure Space)
  have hcontinuous : Continuous evaluate := continuous_pi fun test ↦
    (FiniteMeasure.continuous_integral_continuousMap test.val).comp continuous_subtype_val
  have hinjective : Function.Injective evaluate := by
    intro first second heq
    apply Subtype.ext
    apply FiniteMeasure.ext_of_forall_integral_eq
    have hall := Continuous.ext_on hdense
      (continuous_integral_continuousMap_of_compact (first.val : Measure Space))
      (continuous_integral_continuousMap_of_compact (second.val : Measure Space))
      (fun test ht ↦ congrFun heq ⟨test, ht⟩)
    intro test
    exact congrFun hall test.toContinuousMap
  exact (hcontinuous.isClosedEmbedding hinjective).isEmbedding.firstCountableTopology

end MeasureTheory

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
