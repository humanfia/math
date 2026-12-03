import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.WeakMeasures
import Mathlib.MeasureTheory.Integral.Prod

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/MeasureTheory/Integral/Prod.lean`. -/

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues (finiteMeasure_prod)

open _root_.Filter _root_.MeasureTheory
open Filter Finset MeasureTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

open _root_.MeasureTheory

private noncomputable def weightedDiracFiniteMeasure {X : Type*} [MeasurableSpace X]
    (point : X) (weight : ℝ≥0) : FiniteMeasure X :=
  ⟨(weight : ℝ≥0∞) • Measure.dirac point, isFiniteMeasureSMulOfNNRealTower (R := ℝ≥0)⟩

private noncomputable def finiteSampleMeasure {Sample X : Type*} [MeasurableSpace X]
    (entries : Finset Sample) (location : Sample → X) (weight : Sample → ℝ≥0) : FiniteMeasure X :=
  ∑ entry ∈ entries, weightedDiracFiniteMeasure (location entry) (weight entry)

private theorem integral_finiteSampleMeasure {Sample X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (entries : Finset Sample) (location : Sample → X)
    (weight : Sample → ℝ≥0) (test : X → ℝ) :
    ∫ point, test point ∂(finiteSampleMeasure entries location weight).toMeasure =
      ∑ entry ∈ entries, (weight entry : ℝ) * test (location entry) := by
  unfold finiteSampleMeasure
  rw [FiniteMeasure.toMeasure_sum]
  change (∫ point, test point ∂(∑ entry ∈ entries,
    (weight entry : ℝ≥0∞) • Measure.dirac (location entry))) = _
  have hint (entry : Sample) : Integrable test
      ((weight entry : ℝ≥0∞) • Measure.dirac (location entry)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [integral_finsetSum_measure (fun entry _ ↦ hint entry)]
  simp only [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul, integral_dirac]

theorem tendsto_sum_mul_prod_of_tendsto_integral {Index Left Right X Y : Type*}
    [Nonempty X] [Nonempty Y] [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y] [PseudoMetrizableSpace X]
    [PseudoMetrizableSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {filter : Filter Index} (leftEntries : Index → Finset Left)
    (rightEntries : Index → Finset Right)
    (leftLocation : Index → Left → X) (rightLocation : Index → Right → Y)
    (leftWeight : Index → Left → ℝ≥0) (rightWeight : Index → Right → ℝ≥0)
    (leftLimit : FiniteMeasure X) (rightLimit : FiniteMeasure Y)
    (hleft : ∀ test : X →ᵇ ℝ, Tendsto
      (fun index ↦ ∑ entry ∈ leftEntries index, (leftWeight index entry : ℝ) *
        test (leftLocation index entry)) filter (𝓝 (∫ point, test point ∂leftLimit.toMeasure)))
    (hright : ∀ test : Y →ᵇ ℝ, Tendsto
      (fun index ↦ ∑ entry ∈ rightEntries index, (rightWeight index entry : ℝ) *
        test (rightLocation index entry)) filter (𝓝 (∫ point, test point ∂rightLimit.toMeasure)))
    (test : (X × Y) →ᵇ ℝ) :
    Tendsto (fun index ↦ ∑ leftEntry ∈ leftEntries index, ∑ rightEntry ∈ rightEntries index,
      (leftWeight index leftEntry : ℝ) * (rightWeight index rightEntry : ℝ) *
        test (leftLocation index leftEntry, rightLocation index rightEntry)) filter
      (𝓝 (∫ pair, test pair ∂leftLimit.toMeasure.prod rightLimit.toMeasure)) := by
  let left index := finiteSampleMeasure (leftEntries index) (leftLocation index) (leftWeight index)
  let right index :=
    finiteSampleMeasure (rightEntries index) (rightLocation index) (rightWeight index)
  have hleftLimit : Tendsto left filter (𝓝 leftLimit) := by
    apply FiniteMeasure.tendsto_of_forall_integral_tendsto
    intro test
    simpa only [left, integral_finiteSampleMeasure] using hleft test
  have hrightLimit : Tendsto right filter (𝓝 rightLimit) := by
    apply FiniteMeasure.tendsto_of_forall_integral_tendsto
    intro test
    simpa only [right, integral_finiteSampleMeasure] using hright test
  have hproduct := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (finiteMeasure_prod hleftLimit hrightLimit) test
  refine hproduct.congr' (Eventually.of_forall fun index ↦ ?_)
  change (∫ pair, test pair ∂(left index).toMeasure.prod (right index).toMeasure) = _
  rw [integral_prod _ (test.integrable (μ := (left index).toMeasure.prod
    (right index).toMeasure))]
  simp only [left, right, integral_finiteSampleMeasure, Finset.mul_sum, mul_assoc]

end MeasureTheory

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
