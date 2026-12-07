/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/CoarseBlockCellSelection.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/CoarseBlockCellSelection.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit da27b5af5206a058c799239a7ad1481cef0c0847.
Source: Submission/Obl/br3_transport_of_cap_bounds/CoarseBlockCellSelection.lean.
Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalPairEvents
import Submission.Lib.BR3PacketCut.TagSelection

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3FiniteCore (setMass)
open scoped Classical

variable {Ω J A : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] {np nl k : ℕ}

noncomputable def conditionalCoordinateMultiInformation (p : Ω → ℝ) (base : Ω → J)
    (particle : Ω → Fin np) (label : Ω → Fin nl) (C : Fin k → Fin np → Fin nl → A) : ℝ :=
  (∑ j, conditional (tableMeasure p) (fun ω => C j (particle ω) (label ω)) (fun ω => (base ω, label ω))) -
    conditional (tableMeasure p) (fun ω j => C j (particle ω) (label ω)) (fun ω => (base ω, label ω))

/-- Select ONE positive original coarse cell controlling both actual
conditional divergences and failure of the common canonical prefix
event. All errors are conditional budgets; no inverse original-cell
mass enters their bounds. -/
theorem exists_coarse_block_cell
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (base : Ω → J) (particle : Ω → Fin np) (label : Ω → Fin nl)
    (C : Fin k → Fin np → Fin nl → A) (H : J → Finset (Fin np × Fin nl))
    {L d ζ : ℝ} (hL : 0 < L)
    (hinfo : information (tableMeasure p) particle label base +
      conditionalCoordinateMultiInformation p base particle label C ≤ d * L)
    (hgood : 1 - ζ ≤ setMass p (univ.filter (fun ω => (particle ω, label ω) ∈ H (base ω)))) :
    ∃ e : J, 0 < fiberMass p base e ∧ 1 / (4 * Fintype.card J) ≤ fiberMass p base e ∧
      FiniteBlocks.blockPairDivergence (completeFiberTable p base particle label e) +
        coordinateTableDivergence (completeFiberTable p base particle label e) C ≤ 4 * (d + ζ) * L ∧
      1 - 4 * (d + ζ) ≤ setMass (Function.uncurry (completeFiberTable p base particle label e)) (H e) := by
  let π := fiberMass p base
  let q := completeFiberTable p base particle label
  let D := fun e => FiniteBlocks.blockPairDivergence (q e) + coordinateTableDivergence (q e) C
  let failure := fun e => 1 - setMass (Function.uncurry (q e)) (H e)
  let cost := fun e => D e / L + failure e
  have hπ (e : J) : 0 ≤ π e := fiberMass_nonneg p hp base e
  have hπ1 : ∑ e, π e = 1 := (fiberMass_sum p base).trans hp1
  haveI : Nonempty J := by
    by_contra h
    haveI : IsEmpty J := not_nonempty_iff.mp h
    simpa only [sum_of_isEmpty, zero_ne_one] using hπ1
  have hq (e : J) : ∀ P θ, 0 ≤ q e P θ := observationTransportTable_nonneg
    (completeFiberLaw p base e) (completeFiberLaw_nonneg p hp base e) particle label
  have hq1 (e : J) : ∑ P, ∑ θ, q e P θ = 1 := observationTransportTable_prob
    (completeFiberLaw p base e) (completeFiberLaw_prob p hp1 base e) particle label
  have hD (e : J) : 0 ≤ D e := add_nonneg
    (FiniteBlocks.blockPairDivergence_nonneg (q e) (hq e) (hq1 e))
    (coordinateTableDivergence_nonneg (q e) (hq e) (hq1 e) C)
  have hf (e : J) : 0 ≤ failure e := sub_nonneg.mpr
    (completeFiberTable_setMass_le_one p hp hp1 base particle label e (H e))
  have hcost (e : J) : 0 ≤ cost e := add_nonneg (div_nonneg (hD e) hL.le) (hf e)
  have hmeanD : (∑ e, π e * D e) = information (tableMeasure p) particle label base +
      conditionalCoordinateMultiInformation p base particle label C := by
    dsimp only [π, D, q]
    simp only [mul_add, sum_add_distrib]
    rw [blockPairDivergence_partition_average p hp hp1 base particle label,
      coordinateTableDivergence_partition_average p hp hp1 base particle label C]
    rfl
  have hmeanF : (∑ e, π e * failure e) ≤ ζ := by
    dsimp only [π, failure, q]
    rw [completeFiberTable_failure_mass_average p hp hp1 base particle label H]
    linarith only [hgood]
  have hbudget : ∑ e, π e * cost e ≤ d + ζ := by
    dsimp only [cost]
    simp only [mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div]
    rw [hmeanD]
    exact add_le_add ((div_le_iff₀ hL).mpr hinfo) hmeanF
  have hmass : 0 < ∑ e, π e := by rw [hπ1]; norm_num
  obtain ⟨e, _, heMass, heCost⟩ := Submission.Lib.BR3PacketCut.exists_tag_with_mass_and_deficit
    π cost hπ hcost univ hmass hbudget
  have hepos : 0 < π e := (div_pos (by norm_num : (0 : ℝ) < 1)
    (mul_pos (by norm_num : (0 : ℝ) < 4) (Nat.cast_pos.mpr Fintype.card_pos))).trans_le
      (by simpa only [hπ1] using heMass)
  have he : cost e ≤ 4 * (d + ζ) := by simpa only [hπ1, div_one] using heCost
  have hdiv : D e / L ≤ 4 * (d + ζ) := (le_add_of_nonneg_right (hf e)).trans he
  have hfail : failure e ≤ 4 * (d + ζ) := (le_add_of_nonneg_left (div_nonneg (hD e) hL.le)).trans he
  refine ⟨e, hepos, ?_, (div_le_iff₀ hL).mp hdiv, ?_⟩
  · simpa only [hπ1] using heMass
  · dsimp only [failure, q] at hfail
    linarith only [hfail]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
