/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/ObservationPartitionEntropy.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit c67ac4257b90ac17d75fb5199f29147169897530.
Source: Submission/Obl/br3_transport_of_cap_bounds/ObservationPartitionEntropy.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MixedInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω X Y P : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]

/-- Exact equality of observation partitions preserves conditional
entropy even when their finite image alphabets are different. -/
theorem conditional_eq_of_observation_partitions (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → X) (y : Ω → Y) (parent : Ω → P)
    (hpart : ∀ ω ω', x ω' = x ω ↔ y ω' = y ω) :
    conditional μ x parent = conditional μ y parent := by
  letI : Nonempty X := ⟨x (Classical.choice inferInstance)⟩
  letI : Nonempty Y := ⟨y (Classical.choice inferInstance)⟩
  have hxy : Function.FactorsThrough x y := fun ω ω' h => (hpart ω' ω).mpr h
  have hyx : Function.FactorsThrough y x := fun ω ω' h => (hpart ω' ω).mp h
  obtain ⟨fromY, hfromY⟩ := Function.factorsThrough_iff x |>.mp hxy
  obtain ⟨fromX, hfromX⟩ := Function.factorsThrough_iff y |>.mp hyx
  have heq : entropy μ (fun ω => (x ω, parent ω)) = entropy μ (fun ω => (y ω, parent ω)) := by
    apply entropy_eq_of_maps μ Measurable.of_discrete Measurable.of_discrete
      (fun q => (fromX q.1, q.2)) (fun q => (fromY q.1, q.2))
    · intro ω
      exact Prod.ext (congrFun hfromX ω).symm rfl
    · intro ω
      exact Prod.ext (congrFun hfromY ω).symm rfl
  unfold conditional
  rw [heq]

/-- Coordinate multiinformation is unchanged by independently recoding
each coordinate partition. The common finite alphabet may change. -/
theorem conditional_multiInformation_eq_of_partitions (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k : ℕ} (x : Fin k → Ω → X) (y : Fin k → Ω → Y) (parent : Ω → P)
    (hpart : ∀ j ω ω', x j ω' = x j ω ↔ y j ω' = y j ω) :
    (∑ j, conditional μ (x j) parent) - conditional μ (fun ω j => x j ω) parent =
      (∑ j, conditional μ (y j) parent) - conditional μ (fun ω j => y j ω) parent := by
  have hjoint := conditional_eq_of_observation_partitions μ (fun ω j => x j ω) (fun ω j => y j ω) parent
    (fun ω ω' => by
      constructor
      · intro h
        funext j
        exact (hpart j ω ω').mp (congrFun h j)
      · intro h
        funext j
        exact (hpart j ω ω').mpr (congrFun h j))
  rw [hjoint]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => conditional_eq_of_observation_partitions μ (x j) (y j) parent (hpart j))

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
