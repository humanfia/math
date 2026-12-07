/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CapPartSelection.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/CapPartSelection.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 50d9ef21321ffbd83252e32dedb364ddc289bf54.
Source: Submission/Obl/br3_transport_of_cap_bounds/CapPartSelection.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CapPartData
import Submission.Lib.BR3ApertureCoherence.PartitionSaturation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Lib.BR3RateModel
open Submission.Lib.BR3Homogenization.ObservationHomogenization
open Submission.Obl.br3_near_extremizer_coarse_angle_selection
open scoped Classical

variable {J ι : Type*} [Fintype J] [Fintype ι]
  {Parent Child : ι → Type*} [∀ j, Fintype (Parent j)] [∀ j, Fintype (Child j)]
  {γ ρ a width : ℝ}

/-- Initial homogenization preserves the actual frozen finite cap model,
including its explicit cap level. No later path/time profile has yet
been selected. This permits all subsequent mesh restrictions to inherit
the homogeneous profiles by subpower domination. -/
theorem exists_near_critical_cap_part (F : FiniteCapData γ ρ a)
    (X : ∀ j, Fin F.n × Fin F.m → Parent j) (Y : ∀ j, Fin F.n × Fin F.m → Child j)
    (H : ι → ℝ) (parts : J → Part ρ (Function.uncurry F.p) X Y width H) (kept : Finset J)
    (hdisjoint : Pairwise (fun j k => Disjoint (parts j).event (parts k).event))
    (hretained : 0 < ∑ z ∈ kept, (parts z).mass)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) {β η κ : ℝ} (hκ : 0 ≤ κ)
    (hsat : β - η ≤ F.excess) (Hupper : ∀ B : FiniteCapData γ ρ a, B.excess ≤ β + κ) :
    ∃ z : J, ∃ hz : z ∈ kept, ∃ hmass : 0 < (parts z).mass,
      (∑ z ∈ kept, (parts z).mass) / (4 * Fintype.card (Option J)) ≤ (parts z).mass ∧
      β + κ - 4 * (η + 5 * Real.log (Fintype.card (Option J)) / Real.log (1 / ρ) + κ) /
        (∑ z ∈ kept, (parts z).mass) ≤
          (capPartData F X Y H parts kept hdisjoint hρ hρ1 z hz hmass).excess := by
  classical
  let index := capPartIndex F X Y H parts kept
  let E := Fintype.equivFin (Option J)
  let π := edgeMass F.p index
  let score (j : Fin (Fintype.card (Option J))) := if hj : 0 < π j then
    (conditionData F index j hρ hρ1 hj).excess else β
  let B := kept.image (fun z => E (some z))
  have hπ (j : Fin (Fintype.card (Option J))) : 0 ≤ π j := edgeMass_nonneg index F.nonneg j
  have hπ1 : ∑ j, π j = 1 := (sum_edgeMass index).trans F.prob
  have hBmass : (∑ j ∈ B, π j) = ∑ z ∈ kept, (parts z).mass := by
    dsimp only [B]
    rw [sum_image (fun _ _ _ _ h => Option.some.inj (E.injective h))]
    exact sum_congr rfl (fun z hz => capPartIndex_mass F X Y H parts kept hdisjoint hz)
  have hB : 0 < ∑ j ∈ B, π j := by rwa [hBmass]
  have hscore (j : Fin (Fintype.card (Option J))) : score j ≤ β + κ := by
    dsimp only [score]
    split_ifs with hj
    · exact Hupper _
    · linarith only [hκ]
  have hmean : β - (η + 5 * Real.log (Fintype.card (Option J)) / Real.log (1 / ρ)) ≤
      ∑ j, π j * score j := by
    have h := excess_le_condition_mixture F index hρ hρ1
    have heq : (∑ j, π j * conditionExcess F index j) = ∑ j, π j * score j := by
      apply sum_congr rfl
      intro j _
      by_cases hj : 0 < π j
      · simp only [score, dite_eq_left hj, conditionData_excess]
      · have hz : π j = 0 := le_antisymm (le_of_not_gt hj) (hπ j)
        simp only [hz, zero_mul]
    change F.excess ≤ (∑ j, π j * conditionExcess F index j) + _ at h
    rw [heq] at h
    linarith only [hsat, h]
  haveI : Nonempty (Fin (Fintype.card (Option J))) := ⟨⟨0, Fintype.card_pos⟩⟩
  obtain ⟨j, hjB, hjmass, hjscore⟩ :=
    Submission.Lib.BR3ApertureCoherence.exists_partition_class_near_score π score hπ hπ1 B hB
      hscore hmean
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hjB
  have hmassid : π (E (some z)) = (parts z).mass :=
    capPartIndex_mass F X Y H parts kept hdisjoint hz
  have hmass : 0 < (parts z).mass := by
    rw [hBmass, hmassid, Fintype.card_fin] at hjmass
    exact (div_pos hretained (by positivity)).trans_le hjmass
  refine ⟨z, hz, hmass, ?_, ?_⟩
  · simpa only [hBmass, hmassid, Fintype.card_fin] using hjmass
  · have hjpos : 0 < π (E (some z)) := by rwa [hmassid]
    simpa only [hBmass, score, dite_eq_left hjpos, capPartData] using hjscore

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
