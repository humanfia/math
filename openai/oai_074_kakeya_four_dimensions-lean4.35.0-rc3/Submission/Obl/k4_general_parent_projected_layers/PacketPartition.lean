import Submission.Obl.k4_general_parent_projected_layers.NativeMesh.NativeSignalMesh
import Submission.Obl.k4_general_parent_projected_layers.LawPartition

namespace Submission.Obl.k4_general_parent_projected_layers

open MeasureTheory Set
open Submission.Obl.k4_stable_native_signal_oscillation
open NativeMesh

/-- The native mesh partition applied inside one original true-entry witness.
Every omission is measured against that original witness's full mass. -/
theorem native_partition_on_set (A : ℕ) :
    ∃ J C : ℕ, 1 ≤ C ∧ ∀ K H a delta : ℝ,
      2 ≤ K → K ^ 16 ≤ H → 0 < a → a ≤ 1 →
      0 < delta → delta ≤ (H ^ J)⁻¹ →
      ∀ P S : MvPolynomial (Fin 4) ℝ, P.totalDegree ≤ 2 → S.totalDegree ≤ 2 →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
        (E : Set Ω) (f : Ω → NativePoint), MeasurableSet E → μ E ≠ 0 → Measurable f →
        RootBaseSmall ((ProbabilityTheory.cond μ E).map f) →
        RootMeshCap ((ProbabilityTheory.cond μ E).map f) H delta →
        (∀ᵐ p ∂((ProbabilityTheory.cond μ E).map f), p ∈ goodSet K a P S) →
        ∃ F : Fin 2 → Set Ω,
          (∀ i, MeasurableSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
          (∀ i, F i ⊆ E) ∧
          μ (E \ ⋃ i, F i) ≤ μ E * ENNReal.ofReal ((H ^ A)⁻¹) ∧
          ∀ i p, p ∈ F i → ∀ q, q ∈ F i →
            |value S (f p) - value S (f q)| ≤
              2 * K ^ 14 * a + H ^ C * ‖nativeBase (f p) - nativeBase (f q)‖ := by
  obtain ⟨J, C, hC, hkernel⟩ := finite_mesh_native_signal_partition A
  refine ⟨J, C, hC, ?_⟩
  intro K H a delta hK hKH ha ha1 hd hdJ P S hP hS Ω _ μ _ E f hE hE0 hf hbase hcap hgood
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond μ E) := by
    constructor
    simp only [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hE0 (measure_ne_top μ E)
  have hprob : IsProbabilityMeasure ((ProbabilityTheory.cond μ E).map f) := by
    constructor
    rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]
  obtain ⟨F, hFm, hFd, hmiss, hosc⟩ := hkernel K H a delta hK hKH ha ha1 hd hdJ P S hP hS
    ((ProbabilityTheory.cond μ E).map f) hprob hbase hcap hgood
  refine ⟨pullbackPartition E f F, measurable_pullbackPartition hE hf hFm,
    disjoint_pullbackPartition E f hFd, fun _ => inter_subset_left,
    pullbackPartition_loss_le μ hE hE0 hf hFm hmiss, ?_⟩
  intro i p hp q hq
  exact hosc i (f p) hp.2 (f q) hq.2

end Submission.Obl.k4_general_parent_projected_layers
