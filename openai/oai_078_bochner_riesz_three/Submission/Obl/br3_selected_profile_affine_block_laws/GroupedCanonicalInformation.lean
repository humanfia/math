/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/GroupedCanonicalInformation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Generalized from this LOT tree, obligation o040, branch x0145,
c67ac4257b90ac17d75fb5199f29147169897530, CanonicalCoordinateInformation,
MatchedBlockScalarProfile and MatchedBlockCoordinateInformation.
The product observations here are the THREE groups X,(Y,W),Z.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.GroupedCoordinateMasks
import Submission.Obl.br3_selected_profile_affine_block_laws.CanonicalCoordinateInformation
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockCoordinateInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω P : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]

noncomputable def groupedCanonicalRaw (ρ : ℝ) (Q : Ω → Fin 4 → ℝ) :
    Fin 3 → Ω → (Fin 4 → ℤ) := fun j => subsetSelectedGrid ρ Q (blockCoordinateGroups j)

noncomputable def groupedCanonicalCode (ρ : ℝ) (Q : Ω → Fin 4 → ℝ) :=
  finiteCoreCoordinateCode (groupedCanonicalRaw ρ Q)

noncomputable def groupedCanonicalMultiInformation (μ : Measure Ω) (parent : Ω → P)
    (ρ : ℝ) (Q : Ω → Fin 4 → ℝ) : ℝ :=
  (∑ j, conditional μ (groupedCanonicalCode ρ Q j) parent) -
    conditional μ (fun ω j => groupedCanonicalCode ρ Q j ω) parent

variable [Nonempty Ω]

theorem groupedCanonical_group_entropy_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (parent : Ω → P) (ρ : ℝ) (Q : Ω → Fin 4 → ℝ) (j : Fin 3) :
    conditional μ (groupedCanonicalCode ρ Q j) parent =
      conditional μ (finiteGridTag (subsetSelectedGrid ρ Q (blockCoordinateGroups j))) parent := by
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

theorem groupedCanonical_tuple_entropy_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (parent : Ω → P) (ρ : ℝ) (Q : Ω → Fin 4 → ℝ) :
    conditional μ (fun ω j => groupedCanonicalCode ρ Q j ω) parent =
      conditional μ (finiteGridTag (fun ω k => (⌊Q ω k / ρ⌋ : ℤ))) parent := by
  apply conditional_eq_of_observation_partitions
  intro ω ω'
  constructor
  · intro h
    apply Subtype.ext
    apply (subsetSelectedGrid_groups_eq_iff ρ Q ω ω').mp
    funext j
    exact congrArg Subtype.val (congrFun h j)
  · intro h
    have hgroups := (subsetSelectedGrid_groups_eq_iff ρ Q ω ω').mpr (congrArg Subtype.val h)
    funext j
    exact Subtype.ext (congrFun hgroups j)

theorem groupedCanonicalMultiInformation_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (parent : Ω → P) (ρ : ℝ) (Q : Ω → Fin 4 → ℝ) :
    groupedCanonicalMultiInformation μ parent ρ Q =
      (∑ j, conditional μ (finiteGridTag (subsetSelectedGrid ρ Q (blockCoordinateGroups j))) parent) -
        conditional μ (finiteGridTag (fun ω k => (⌊Q ω k / ρ⌋ : ℤ))) parent := by
  simp only [groupedCanonicalMultiInformation, groupedCanonical_group_entropy_eq,
    groupedCanonical_tuple_entropy_eq]

theorem groupedCanonicalMultiInformation_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (parent : Ω → P) (ρ : ℝ) (Q : Ω → Fin 4 → ℝ) :
    0 ≤ groupedCanonicalMultiInformation (tableMeasure p) parent ρ Q := by
  rw [groupedCanonicalMultiInformation, ← coordinateProductReference_divergence p hp hp1]
  exact observationDivergence_nonneg p hp hp1 _ _
    (coordinateProductReference_nonneg p hp parent (groupedCanonicalCode ρ Q))
    (coordinateProductReference_total p hp1 parent (groupedCanonicalCode ρ Q))
    (coordinateProductReference_ac p hp parent (groupedCanonicalCode ρ Q))

noncomputable def groupedBlockCoordinateBins {np nl : ℕ} (ρ : ℝ)
    (Q : Fin np → Fin nl → Fin 4 → ℝ) : Fin 3 → (Fin np × Fin nl) → (Fin 4 → ℤ) :=
  groupedCanonicalRaw ρ (fun u => Q u.1 u.2)

/-- The averaged coordinate divergence in original coarse-cell
selection is exactly the three-group information of the original
sample law. Finite alphabets may differ; their partitions agree. -/
theorem conditionalCoordinateMultiInformation_eq_grouped
    {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (base : Ω → J) {np nl : ℕ} (particle : Ω → Fin np) (label : Ω → Fin nl)
    (ρ : ℝ) (Q : Fin np → Fin nl → Fin 4 → ℝ) :
    conditionalCoordinateMultiInformation p base particle label
      (fun j P θ => finiteCoreCoordinateCode (groupedBlockCoordinateBins ρ Q) j (P, θ)) =
      groupedCanonicalMultiInformation (tableMeasure p) (fun ω => (base ω, label ω)) ρ
        (fun ω k => Q (particle ω) (label ω) k) := by
  haveI := tableMeasure_probability p hp hp1
  unfold conditionalCoordinateMultiInformation groupedCanonicalMultiInformation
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

variable {n : ℕ}

/-- The JOINT middle-coordinate entropy, as well as each endpoint, is
its original physical profile increment with only bounded grid error.
This holds for every current finite probability law. -/
theorem matchedBlock_group_profile_increment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → Fin n) (V A : Fin n → ℂ) {ε m i v w h : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v)
    (hvw : v ≤ w) (hh : 0 ≤ h) (hsmall : ε ^ h ≤ 1 / 8)
    (time normal : Ω → ℝ) (j : Fin 3) :
    let base := finiteGridTag (dataDepthGrid ε (matchedApertureDepths m i v)
      (matchedPrefixData ε m v time normal (V ∘ particle) (A ∘ particle)))
    let label := finiteGridTag (matchedLabelGrid ε m w time normal)
    let Q := matchedBlockCanonicalData ε (ε ^ h) m i v w time normal (V ∘ particle) (A ∘ particle)
    let selected := finiteGridTag (subsetSelectedGrid (ε ^ h) Q (blockCoordinateGroups j))
    |conditional μ selected (fun ω => (base ω, label ω)) / Real.log (1 / ε) -
      (matchedPhysicalProfile μ particle V A ε m time normal
        (Fin.snoc (matchedBlockRefinedDepths m i v h (groupedBlockDepth (Pi.single j 1))) w) -
        matchedPhysicalProfile μ particle V A ε m time normal (Fin.snoc (matchedApertureDepths m i v) w))| ≤
      (4 * Real.log 3 + (4 * Real.log 7 + 4 * Real.log 1537 +
        2 * Real.log ((19 ^ 4 : ℕ) : ℝ))) / Real.log (1 / ε) := by
  intro base label Q selected
  let parent := fun ω => (base ω, label ω)
  let mixed := finiteGridTag (subsetMixedGrid (ε ^ h) Q (blockCoordinateGroups j))
  let Δ := matchedPhysicalProfile μ particle V A ε m time normal
    (Fin.snoc (matchedBlockRefinedDepths m i v h (groupedBlockDepth (Pi.single j 1))) w) -
      matchedPhysicalProfile μ particle V A ε m time normal (Fin.snoc (matchedApertureDepths m i v) w)
  let C := 4 * Real.log 7 + 4 * Real.log 1537 + 2 * Real.log ((19 ^ 4 : ℕ) : ℝ)
  have hpost := matchedBlock_prefix_matchedProfile_increment μ particle V A hε hε1 hm hi hv hvw hh
    time normal (groupedBlockDepth (Pi.single j 1))
    (groupedBlockDepth_single_mem_Icc j ⟨zero_le_one, le_rfl⟩)
  dsimp only at hpost
  have hcode : matchedCanonicalPrefix ε (ε ^ h) m i v w h time normal (V ∘ particle) (A ∘ particle) id
      (groupedBlockDepth (Pi.single j 1)) = subsetMixedGrid (ε ^ h) Q (blockCoordinateGroups j) := by
    simpa only [mul_one] using matchedCanonicalPrefix_group ε m i v w h 1
      time normal (V ∘ particle) (A ∘ particle) j
  rw [hcode] at hpost
  have hpost' : |conditional μ mixed parent / Real.log (1 / ε) - Δ| ≤
      C / Real.log (1 / ε) := by
    exact hpost
  have hrec := subsetCoordinateGrid_recovery_entropy μ parent (ε ^ h) Q (blockCoordinateGroups j)
    (fun ω => matchedBlockCanonicalData_bound hε hε1.le (Real.rpow_pos_of_pos hε h)
      hsmall hm hi hv hvw time normal (V ∘ particle) (A ∘ particle) ω)
  have habs := abs_conditional_common_parent_le μ parent selected mixed
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  rw [hrec.2, zero_add] at habs
  have hb := habs.trans hrec.1
  have hell := Real.log_pos ((one_lt_div hε).mpr hε1)
  have hleft : |conditional μ selected parent / Real.log (1 / ε) -
      conditional μ mixed parent / Real.log (1 / ε)| ≤ (4 * Real.log 3) / Real.log (1 / ε) := by
    rw [← sub_div, abs_div, abs_of_pos hell]
    exact div_le_div_of_nonneg_right hb hell.le
  change |conditional μ selected parent / Real.log (1 / ε) - Δ| ≤
    (4 * Real.log 3 + C) / Real.log (1 / ε)
  calc
    _ ≤ |conditional μ selected parent / Real.log (1 / ε) -
          conditional μ mixed parent / Real.log (1 / ε)| +
        |conditional μ mixed parent / Real.log (1 / ε) - Δ| := abs_sub_le _ _ _
    _ ≤ (4 * Real.log 3) / Real.log (1 / ε) + C / Real.log (1 / ε) := add_le_add hleft hpost'
    _ = _ := by ring

/-- The THREE-group averaged product divergence is bounded by its
three group increments minus the joint increment. Inward grouped
affinity cancels exactly this defect. -/
theorem matchedBlock_group_information_le_profile_difference
    (μ : Measure Ω) [IsProbabilityMeasure μ] (particle : Ω → Fin n) (V A : Fin n → ℂ)
    {ε m i v w h : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v) (hvw : v ≤ w) (hh : 0 ≤ h)
    (hsmall : ε ^ h ≤ 1 / 8) (time normal : Ω → ℝ) :
    let L := matchedApertureDepths m i v
    let base := finiteGridTag (dataDepthGrid ε L
      (matchedPrefixData ε m v time normal (V ∘ particle) (A ∘ particle)))
    let label := finiteGridTag (matchedLabelGrid ε m w time normal)
    let Q := matchedBlockCanonicalData ε (ε ^ h) m i v w time normal (V ∘ particle) (A ∘ particle)
    let increment := fun depth => matchedPhysicalProfile μ particle V A ε m time normal
      (Fin.snoc (matchedBlockRefinedDepths m i v h depth) w) -
        matchedPhysicalProfile μ particle V A ε m time normal (Fin.snoc L w)
    groupedCanonicalMultiInformation μ (fun ω => (base ω, label ω)) (ε ^ h) Q / Real.log (1 / ε) ≤
      (∑ j : Fin 3, increment (groupedBlockDepth (Pi.single j 1))) - increment (fun _ => 1) +
        (4 * (4 * Real.log 7 + 4 * Real.log 1537 + 2 * Real.log ((19 ^ 4 : ℕ) : ℝ)) +
          12 * Real.log 3) / Real.log (1 / ε) := by
  intro L base label Q increment
  let parent := fun ω => (base ω, label ω)
  let C := 4 * Real.log 7 + 4 * Real.log 1537 + 2 * Real.log ((19 ^ 4 : ℕ) : ℝ)
  let E := fun j => conditional μ (finiteGridTag (subsetSelectedGrid (ε ^ h) Q (blockCoordinateGroups j))) parent
  let J := conditional μ (finiteGridTag (fun ω k => (⌊Q ω k / ε ^ h⌋ : ℤ))) parent
  have hgroup (j : Fin 3) := matchedBlock_group_profile_increment μ particle V A
    hε hε1 hm hi hv hvw hh hsmall time normal j
  have hsum : (∑ j, E j / Real.log (1 / ε)) ≤
      (∑ j, increment (groupedBlockDepth (Pi.single j 1))) + 3 * ((4 * Real.log 3 + C) / Real.log (1 / ε)) := by
    calc
      _ ≤ ∑ j, (increment (groupedBlockDepth (Pi.single j 1)) +
          (4 * Real.log 3 + C) / Real.log (1 / ε)) := by
        apply sum_le_sum
        intro j _
        have hj := (abs_le.mp (hgroup j)).2
        change E j / Real.log (1 / ε) - increment (groupedBlockDepth (Pi.single j 1)) ≤
          (4 * Real.log 3 + C) / Real.log (1 / ε) at hj
        linarith only [hj]
      _ = _ := by simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hfull := matchedBlock_prefix_matchedProfile_increment μ particle V A
    hε hε1 hm hi hv hvw hh time normal (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  dsimp only at hfull
  rw [matchedCanonicalPrefix_full] at hfull
  have hlow := (abs_le.mp hfull).1
  change -(C / Real.log (1 / ε)) ≤ J / Real.log (1 / ε) - increment (fun _ => 1) at hlow
  rw [groupedCanonicalMultiInformation_eq, sub_div, sum_div]
  calc
    _ ≤ (∑ j, increment (groupedBlockDepth (Pi.single j 1))) - increment (fun _ => 1) +
        3 * ((4 * Real.log 3 + C) / Real.log (1 / ε)) + C / Real.log (1 / ε) := by
      change (∑ j, E j / Real.log (1 / ε)) - J / Real.log (1 / ε) ≤ _
      linarith only [hsum, hlow]
    _ = _ := by dsimp only [C]; ring

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
