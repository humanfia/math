/-
Adapted from: here:o062
Original source: o062/x0511, 39f81a0ac95948cd0179742463d19ff98df8d1a0, Submission/Obl/k4_scalar_mesh_projection/LocalPriorGroups.lean.
Uses the unchanged general CoreTools primitives; no pending proof is treated as accepted.
-/

import Submission.Lib.K4ScalarCoreTools.Finalization.Pruning
import Submission.Lib.K4ScalarCoreAssembly.Support

namespace Submission.Lib.K4ScalarCoreAssembly


open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarCoreTools.HeavyGroups.Switching
open Submission.Lib.K4ScalarActualSwitching
open Submission.Lib.K4ScalarSwitching.Switching

open Set MeasureTheory
open scoped ENNReal BigOperators

/-- An arbitrary summable original-reference budget pays for the duration
cutoff before any geometric bound on the number of groups is available. -/
theorem prune_groups_with_reference_mass_budget {X I : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (μ : Measure (X × ℝ)) [IsFiniteMeasure μ]
    (G : Finset I) (A : I → Set X) (B : Set ℝ) (R : ℝ≥0∞)
    (hbudget : (∑ i ∈ G, ν (A i)) ≤ R)
    (h K : ℝ) (hh : 0 < h) (hK : 0 < K) :
    ∃ H : Finset I, H ⊆ G ∧
      (∀ i ∈ H, ν (A i) ≤ ENNReal.ofReal (K / h) * μ (A i ×ˢ B) ∧
        (ν (A i)).toReal ≤ K * (μ (A i ×ˢ B)).toReal / h) ∧
      μ (⋃ i ∈ G, A i ×ˢ B) ≤ μ (⋃ i ∈ H, A i ×ˢ B) +
        ENNReal.ofReal (h / K) * R := by
  obtain ⟨H, hHG, hfloor, hloss⟩ := prune_small_labels μ G (fun i => A i ×ˢ B)
    (fun i => ν (A i)) (τ := ENNReal.ofReal (h / K)) (B := R) hbudget
  have hcancel : ENNReal.ofReal (K / h) * ENNReal.ofReal (h / K) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ K / h)]
    have hid : K / h * (h / K) = 1 := by field_simp [hh.ne', hK.ne']
    rw [hid]
    simp
  have hcap (i : I) (hi : i ∈ H) :
      ν (A i) ≤ ENNReal.ofReal (K / h) * μ (A i ×ˢ B) := by
    have hb := mul_le_mul' (le_refl (ENNReal.ofReal (K / h))) (hfloor i hi)
    simpa only [← mul_assoc, hcancel, one_mul] using hb
  refine ⟨H, hHG, ?_, hloss⟩
  intro i hi
  refine ⟨hcap i hi, ?_⟩
  have hr := ENNReal.toReal_mono (by finiteness) (hcap i hi)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ K / h),
    div_mul_eq_mul_div] using hr

/-- Inside one original trajectory cube, the loss is proportional to its
unchanged original prior mass, even when that mass is very small. -/
theorem prune_groups_with_local_original_prior_budget {X I : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (μ : Measure (X × ℝ)) [IsFiniteMeasure μ]
    (Λ : Set X) (G : Finset I) (A : I → Set X) (B : Set ℝ)
    (hA : ∀ i ∈ G, MeasurableSet (A i))
    (hdisj : Set.PairwiseDisjoint (↑G : Set I) A)
    (hsub : ∀ i ∈ G, A i ⊆ Λ)
    (h K : ℝ) (hh : 0 < h) (hK : 0 < K) :
    ∃ H : Finset I, H ⊆ G ∧
      (∀ i ∈ H, ν (A i) ≤ ENNReal.ofReal (K / h) * μ (A i ×ˢ B) ∧
        (ν (A i)).toReal ≤ K * (μ (A i ×ˢ B)).toReal / h) ∧
      μ (⋃ i ∈ G, A i ×ˢ B) ≤ μ (⋃ i ∈ H, A i ×ˢ B) +
        ENNReal.ofReal (h / K) * ν Λ := by
  have hbudget : (∑ i ∈ G, ν (A i)) ≤ ν Λ := by
    rw [← measure_biUnion_finset hdisj hA]
    apply measure_mono
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    exact hsub i hi hxi
  exact prune_groups_with_reference_mass_budget ν μ G A B (ν Λ) hbudget h K hh hK

end Submission.Lib.K4ScalarCoreAssembly
