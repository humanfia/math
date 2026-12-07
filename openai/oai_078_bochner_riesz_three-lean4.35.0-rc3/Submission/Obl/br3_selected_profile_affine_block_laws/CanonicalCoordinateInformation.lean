/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/CanonicalCoordinateInformation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit c67ac4257b90ac17d75fb5199f29147169897530.
Source: Submission/Obl/br3_transport_of_cap_bounds/CanonicalCoordinateInformation.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationPartitionEntropy
import Submission.Obl.br3_selected_profile_affine_block_laws.RawObservationSurprise
import Submission.Obl.br3_selected_profile_affine_block_laws.CoarseBlockCellSelection
import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω P : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]

noncomputable def canonicalCoordinateRaw (ρ : ℝ) (Q : Ω → Fin 4 → ℝ) : Fin 4 → Ω → ℤ :=
  fun j ω => ⌊Q ω j / ρ⌋

noncomputable def canonicalCoordinateCode (ρ : ℝ) (Q : Ω → Fin 4 → ℝ) :=
  finiteCoreCoordinateCode (canonicalCoordinateRaw ρ Q)

noncomputable def canonicalCoordinateMultiInformation (μ : Measure Ω) (parent : Ω → P)
    (ρ : ℝ) (Q : Ω → Fin 4 → ℝ) : ℝ :=
  (∑ j, conditional μ (canonicalCoordinateCode ρ Q j) parent) -
    conditional μ (fun ω j => canonicalCoordinateCode ρ Q j ω) parent

variable [Nonempty Ω]

theorem canonicalCoordinate_scalar_entropy_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (parent : Ω → P) (ρ : ℝ) (Q : Ω → Fin 4 → ℝ) (j : Fin 4) :
    conditional μ (canonicalCoordinateCode ρ Q j) parent =
      conditional μ (rawObservationCode (fun ω => (⌊Q ω j / ρ⌋ : ℤ))) parent := by
  apply conditional_eq_of_observation_partitions
  intro ω ω'
  constructor
  · intro h
    apply Subtype.ext
    have hraw := congrArg Subtype.val h
    exact hraw
  · intro h
    apply Subtype.ext
    have hraw := congrArg Subtype.val h
    exact hraw

theorem canonicalCoordinate_tuple_entropy_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (parent : Ω → P) (ρ : ℝ) (Q : Ω → Fin 4 → ℝ) :
    conditional μ (fun ω j => canonicalCoordinateCode ρ Q j ω) parent =
      conditional μ (finiteGridTag (fun ω j => (⌊Q ω j / ρ⌋ : ℤ))) parent := by
  apply conditional_eq_of_observation_partitions
  intro ω ω'
  constructor
  · intro h
    apply Subtype.ext
    funext j
    have hraw := congrArg Subtype.val (congrFun h j)
    exact hraw
  · intro h
    funext j
    apply Subtype.ext
    have hraw := congrArg Subtype.val h
    exact congrFun hraw j

theorem canonicalCoordinateMultiInformation_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (parent : Ω → P) (ρ : ℝ) (Q : Ω → Fin 4 → ℝ) :
    canonicalCoordinateMultiInformation μ parent ρ Q =
      (∑ j, conditional μ (rawObservationCode (fun ω => (⌊Q ω j / ρ⌋ : ℤ))) parent) -
        conditional μ (finiteGridTag (fun ω j => (⌊Q ω j / ρ⌋ : ℤ))) parent := by
  simp only [canonicalCoordinateMultiInformation, canonicalCoordinate_scalar_entropy_eq,
    canonicalCoordinate_tuple_entropy_eq]

theorem canonicalCoordinateMultiInformation_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (parent : Ω → P) (ρ : ℝ) (Q : Ω → Fin 4 → ℝ) :
    0 ≤ canonicalCoordinateMultiInformation (tableMeasure p) parent ρ Q := by
  rw [canonicalCoordinateMultiInformation, ← coordinateProductReference_divergence p hp hp1]
  exact observationDivergence_nonneg p hp hp1 _ _
    (coordinateProductReference_nonneg p hp parent (canonicalCoordinateCode ρ Q))
    (coordinateProductReference_total p hp1 parent (canonicalCoordinateCode ρ Q))
    (coordinateProductReference_ac p hp parent (canonicalCoordinateCode ρ Q))

theorem conditionalCoordinateMultiInformation_eq_canonical
    {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (base : Ω → J) {np nl : ℕ} (particle : Ω → Fin np) (label : Ω → Fin nl)
    (ρ : ℝ) (Q : Fin np → Fin nl → Fin 4 → ℝ) :
    conditionalCoordinateMultiInformation p base particle label
      (fun j P θ => finiteCoreCoordinateCode (FiniteBlocks.blockCoordinateBins ρ Q) j (P, θ)) =
      canonicalCoordinateMultiInformation (tableMeasure p) (fun ω => (base ω, label ω)) ρ
        (fun ω j => Q (particle ω) (label ω) j) := by
  haveI := tableMeasure_probability p hp hp1
  unfold conditionalCoordinateMultiInformation canonicalCoordinateMultiInformation
  apply conditional_multiInformation_eq_of_partitions
  intro j ω ω'
  constructor
  · intro h
    apply Subtype.ext
    have hraw := congrArg Subtype.val h
    exact hraw
  · intro h
    apply Subtype.ext
    have hraw := congrArg Subtype.val h
    exact hraw

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
