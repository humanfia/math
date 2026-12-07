-- Adapted from: here:o007
import Submission.Lib.RankedDilation

open Set Filter MeasureTheory TopologicalSpace MeasurableSpace
open scoped Topology ENNReal

namespace Submission.Lib.NormalizedDilation

open Submission.Lib.RankedDilation

private noncomputable local instance : MetricSpace Entry := metrizableSpaceMetric Entry
private local instance : MetrizableSpace Law := instMetrizableSpaceProbabilityMeasure Entry

/-- Evaluations on the finite intersections of a sequence of generating sets
distinguish any two probability measures. -/
private theorem exists_measurable_measure_coordinates :
    ∃ f : Law → (Finset ℕ → ℝ≥0∞), Measurable f ∧ Function.Injective f := by
  classical
  let cell (s : Finset ℕ) := ⋂ i ∈ s, natGeneratingSequence Entry i
  have hcell (s : Finset ℕ) : MeasurableSet (cell s) :=
    MeasurableSet.biInter s.countable_toSet fun i _ ↦ measurableSet_natGeneratingSequence i
  have hpi : IsPiSystem (range cell) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
    exact ⟨s ∪ t, by ext; simp [cell]; aesop⟩
  have hgen : (inferInstance : MeasurableSpace Entry) = MeasurableSpace.generateFrom (range cell) := by
    apply le_antisymm
    · rw [← generateFrom_natGeneratingSequence Entry]
      apply MeasurableSpace.generateFrom_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨{i}, by simp [cell]⟩
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨i, rfl⟩
      exact hcell i
  refine ⟨fun μ i ↦ (μ : Measure Entry) (cell i),
    Measurable.of_eval (fun i ↦ (Measure.measurable_coe (hcell i)).comp measurable_subtype_coe),
    fun a b h ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  exact ext_of_generate_finite _ hgen hpi (fun _ ⟨i, hi⟩ ↦ hi ▸ congrFun h i) (by simp)

/-- On a compact set of ranked laws, the measurable structure used by the
invariant measure in `System` agrees with the Borel sets for weak convergence. -/
theorem borelSpace_of_compact_laws {S : Set Law} (hS : IsCompact S) : BorelSpace S := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : MetricSpace S := metrizableSpaceMetric S
  let giry := (inferInstance : MeasurableSpace S)
  obtain ⟨f, hf, hinj⟩ := exists_measurable_measure_coordinates
  have hg : @Measurable S _ giry _ (f ∘ Subtype.val) := hf.comp measurable_subtype_coe
  constructor
  change giry = borel S
  let : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  have hval : Measurable (fun s : S ↦ ((s.val : Law) : Measure Entry)) := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    intro A hA
    apply UpperSemicontinuous.measurable
    exact upperSemicontinuous_iff_limsup_le.mpr fun x ↦
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto continuous_subtype_val.continuousAt hA
  have hval' : Measurable (Subtype.val : S → Law) := hval.subtype_mk
  have : SecondCountableTopology S := inferInstance
  have : CompleteSpace S := inferInstance
  have : PolishSpace S := inferInstance
  have : StandardBorelSpace S := inferInstance
  have hemb : MeasurableEmbedding (f ∘ (Subtype.val : S → Law)) := (hf.comp hval').measurableEmbedding (hinj.comp Subtype.val_injective)
  apply le_antisymm (measurable_iff_comap_le.mp hval')
  exact hemb.comap_eq.ge.trans (measurable_iff_comap_le.mp hg)

end Submission.Lib.NormalizedDilation
