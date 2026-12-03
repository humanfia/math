/-
Adapted from this LOT tree, obligation o134, branch x0483, commit d842484f.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedFiniteInformation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteAffineObservations
import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationInformationPartitions
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockPairInformation
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockCoordinateInformation
import Submission.Obl.br3_selected_profile_affine_block_laws.GroupedCanonicalInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

theorem matchedFiniteBlock_parent_partition {ε ρ m i v w : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 0 ≤ m) (hvw : v ≤ w)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (ω ω' : Ω) :
    (matchedBlockBase ε m i v time normal V A ω',
        (matchedFiniteBlock ε ρ m i v w time normal V A).label ω') =
      (matchedBlockBase ε m i v time normal V A ω,
        (matchedFiniteBlock ε ρ m i v w time normal V A).label ω) ↔
      matchedBlockParent ε m i v w time normal V A ω' =
        matchedBlockParent ε m i v w time normal V A ω := by
  have hh := matchedFiniteBlock_coordinate_parent_partition (ρ := ρ) (i := i) hε hε1 hm hvw
    time normal V A (N := 0) 0 0 ω ω'
  simpa only [FiniteAffineBlock.prefixParent, FiniteBlocks.blockPrefixTestParent,
    Prod.mk.injEq, Fin.succ_inj] using hh

theorem matchedFiniteBlock_pair_information_eq
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (ε ρ m i v w : ℝ) (time normal : Ω → ℝ) (V A : Ω → ℂ) :
    let B := matchedFiniteBlock ε ρ m i v w time normal V A
    information (tableMeasure p) B.point B.label (matchedBlockBase ε m i v time normal V A) =
      information (tableMeasure p)
        (finiteGridTag (matchedBlockPreCode ε ρ m i v time normal V A))
        (finiteGridTag (matchedLabelGrid ε m w time normal))
        (matchedBlockBase ε m i v time normal V A) := by
  intro B
  apply information_tableMeasure_congr_partitions p hp hp1
  · intro ω ω'
    simpa only [finiteGridTag, Subtype.mk.injEq] using
      matchedFiniteBlock_point_eq ε ρ m i v w time normal V A ω' ω
  · intro ω ω'
    simpa only [finiteGridTag, Subtype.mk.injEq] using
      matchedFiniteBlock_label_eq ε ρ m i v w time normal V A ω' ω
  · intro _ _
    rfl

theorem matchedFiniteBlock_coordinate_information_eq
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {ε ρ m i v w : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 0 ≤ m) (hvw : v ≤ w)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) :
    let B := matchedFiniteBlock ε ρ m i v w time normal V A
    conditionalCoordinateMultiInformation p (matchedBlockBase ε m i v time normal V A) B.point B.label
        (fun j P θ => finiteCoreCoordinateCode (FiniteBlocks.blockCoordinateBins ρ B.data) j (P, θ)) =
      canonicalCoordinateMultiInformation (tableMeasure p) (matchedBlockParent ε m i v w time normal V A)
        ρ (matchedBlockCanonicalData ε ρ m i v w time normal V A) := by
  intro B
  rw [conditionalCoordinateMultiInformation_eq_canonical p hp hp1]
  have hQ : (fun ω j => B.data (B.point ω) (B.label ω) j) =
      matchedBlockCanonicalData ε ρ m i v w time normal V A := by
    funext ω
    exact matchedFiniteBlock_data ε ρ m i v w time normal V A ω
  rw [hQ]
  apply canonicalCoordinateMultiInformation_parent_partition p hp hp1
  exact matchedFiniteBlock_parent_partition hε hε1 hm hvw time normal V A

theorem groupedCanonicalMultiInformation_parent_partition
    {J K : Type*} [Fintype J] [Fintype K]
    [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableSpace K] [MeasurableSingletonClass K]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (parent : Ω → J) (parent' : Ω → K) (ρ : ℝ) (Q : Ω → Fin 4 → ℝ)
    (hparent : ∀ ω ω', parent ω' = parent ω ↔ parent' ω' = parent' ω) :
    groupedCanonicalMultiInformation (tableMeasure p) parent ρ Q =
      groupedCanonicalMultiInformation (tableMeasure p) parent' ρ Q := by
  unfold groupedCanonicalMultiInformation
  congr 1
  · exact sum_congr rfl fun j _ => conditional_tableMeasure_congr_partitions p hp hp1
      _ _ parent parent' (fun _ _ => Iff.rfl) hparent
  · exact conditional_tableMeasure_congr_partitions p hp hp1
      _ _ parent parent' (fun _ _ => Iff.rfl) hparent

/-- The same original finite codebook gives the correct THREE-group
averaged divergence for the tied case, with its joint middle symbol. -/
theorem matchedFiniteBlock_group_information_eq
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {ε ρ m i v w : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 0 ≤ m) (hvw : v ≤ w)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) :
    let B := matchedFiniteBlock ε ρ m i v w time normal V A
    conditionalCoordinateMultiInformation p (matchedBlockBase ε m i v time normal V A) B.point B.label
        (fun j P θ => finiteCoreCoordinateCode (groupedBlockCoordinateBins ρ B.data) j (P, θ)) =
      groupedCanonicalMultiInformation (tableMeasure p) (matchedBlockParent ε m i v w time normal V A)
        ρ (matchedBlockCanonicalData ε ρ m i v w time normal V A) := by
  intro B
  rw [conditionalCoordinateMultiInformation_eq_grouped p hp hp1]
  have hQ : (fun ω j => B.data (B.point ω) (B.label ω) j) =
      matchedBlockCanonicalData ε ρ m i v w time normal V A := by
    funext ω
    exact matchedFiniteBlock_data ε ρ m i v w time normal V A ω
  rw [hQ]
  apply groupedCanonicalMultiInformation_parent_partition p hp hp1
  exact matchedFiniteBlock_parent_partition hε hε1 hm hvw time normal V A

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
