-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/ScoreAmbiguity.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/ScoreAmbiguity.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.ScoreRefinement
import Submission.Lib.BR3PacketScore.ScoreSplit
import Submission.Lib.BR3PacketScore.FrozenScore

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators
open Submission.Lib.BR3PacketScore Submission.Lib.BR3Transport

theorem packetScoreNat_eq_tablePacketScore {O D : Type*} [Fintype O] [Fintype D]
    (p : O → D → ℝ) (m : O → ℝ) (w : D → ℝ) (ℓ : ℝ) (hp : ∀ o d, 0 ≤ p o d) :
    packetScoreNat p m w ℓ = tablePacketScore p m w ℓ := by
  rw [packetScoreNat_eq_frozen p hp]
  rfl

/-- A label already determined by the aperture does not change its score. -/
theorem packetScoreNat_refine_column {O D K : Type*}
    [Fintype O] [Fintype D] [Fintype K] [DecidableEq K]
    (p : O → D → ℝ) (tag : D → K) (m : O → ℝ) (w : D → ℝ) (ℓ : ℝ)
    (hp : ∀ o d, 0 ≤ p o d) :
    packetScoreNat (refineTable p (fun _ d => tag d)) m (fun dk => w dk.1) ℓ =
      packetScoreNat p m w ℓ := by
  classical
  let q := refineTable p (fun _ d => tag d)
  have hq := refineTable_nonneg p (fun _ d => tag d) hp
  have hrow : (fun o => ∑ dk, q o dk) = fun o => ∑ d, p o d := by
    funext o
    exact sum_refineTable_row p (fun _ d => tag d) o
  have hcol (d : D) (k : K) : (∑ o, q o (d, k)) =
      if tag d = k then ∑ o, p o d else 0 := by
    by_cases h : tag d = k <;> simp [q, refineTable, h]
  have hinfo : tableInformation q = tableInformation p := by
    unfold tableInformation
    rw [hrow, massEntropy_refineTable]
    congr 1
    unfold massEntropy
    simp only [Fintype.sum_prod_type, hcol]
    simp [apply_ite]
  have hmass : (∑ o, ∑ dk, q o dk * Real.log (m o)) =
      ∑ o, ∑ d, p o d * Real.log (m o) := by
    simp_rw [← Finset.sum_mul]
    exact congrArg (fun f : O → ℝ => ∑ o, f o * Real.log (m o)) hrow
  have hwt : (∑ o, ∑ dk, q o dk * w dk.1) = ∑ o, ∑ d, p o d * w d := by
    simp [q, refineTable, Fintype.sum_prod_type, ite_mul]
  rw [packetScoreNat_eq_tablePacketScore _ _ _ _ hq,
    packetScoreNat_eq_tablePacketScore _ _ _ _ hp,
    tablePacketScore_eq_information _ _ _ _ hq,
    tablePacketScore_eq_information _ _ _ _ hp, hrow, hinfo, hmass, hwt]

section Localizer

variable {O D I K : Type*} [Fintype O] [Fintype D] [Fintype I] [Fintype K]
  [DecidableEq I] [DecidableEq K]

theorem labelMass_refine_localizer (p : O → D → ℝ) (J : O → I)
    (encode : D → I → K) (j : I) :
    labelMass (refineTable p (fun o d => encode d (J o))) J j = labelMass p J j := by
  unfold labelMass
  apply Finset.sum_congr rfl
  intro o _
  by_cases h : J o = j
  · simp only [if_pos h]
    exact sum_refineTable_row p (fun o d => encode d (J o)) o
  · simp only [if_neg h, Finset.sum_const_zero]

theorem condTable_refine_localizer (p : O → D → ℝ) (J : O → I)
    (encode : D → I → K) (j : I) :
    condTable (refineTable p (fun o d => encode d (J o))) J j =
      refineTable (condTable p J j) (fun _ d => encode d j) := by
  funext o dk
  unfold condTable
  rw [labelMass_refine_localizer]
  by_cases h : J o = j <;> simp [refineTable, h, ite_div]

/-- A fixed-size code relative to the aperture charges only its own
ambiguity cost. The possibly large geometric localizer entropy is kept
with coefficient one and the current conditional laws are unchanged. -/
theorem packetScoreNat_le_localizer_split
    (p : O → D → ℝ) (J : O → I) (encode : D → I → K) (decode : D → K → I)
    (hp : ∀ o d, 0 ≤ p o d) (hprob : (∑ o, ∑ d, p o d) = 1)
    (hcode : ∀ o d, p o d ≠ 0 → decode d (encode d (J o)) = J o)
    (m : O → ℝ) (w : D → ℝ) (ℓ : ℝ) :
    packetScoreNat p m w ℓ ≤ labelEntropy p J +
      (∑ j, labelMass p J j * packetScoreNat (condTable p J j) m w ℓ) +
      (1 / 2 : ℝ) * Real.log (Fintype.card K) := by
  classical
  let q := refineTable p (fun o d => encode d (J o))
  have hq := refineTable_nonneg p (fun o d => encode d (J o)) hp
  have hsupp : ∀ o dk, q o dk ≠ 0 → J o = decode dk.1 dk.2 := by
    intro o dk h
    have ht : encode dk.1 (J o) = dk.2 := by
      by_contra hz
      exact h (by simp [q, refineTable, hz])
    have hpos : p o dk.1 ≠ 0 := by
      intro hz
      exact h (by simp [q, refineTable, hz])
    have hc := hcode o dk.1 hpos
    rw [ht] at hc
    exact hc.symm
  have hsplit := packetScoreNat_split (J := J) hq hsupp m (fun dk => w dk.1) ℓ
  change packetScoreNat q m (fun dk => w dk.1) ℓ = labelEntropy q J +
    ∑ j, labelMass q J j * packetScoreNat (condTable q J j) m (fun dk => w dk.1) ℓ at hsplit
  have hlabel : labelEntropy q J = labelEntropy p J := by
    simp only [q, labelEntropy, labelMass_refine_localizer]
  have hcond (j : I) : packetScoreNat (condTable q J j) m (fun dk => w dk.1) ℓ =
      packetScoreNat (condTable p J j) m w ℓ := by
    rw [show condTable q J j = refineTable (condTable p J j) (fun _ d => encode d j) from
      condTable_refine_localizer p J encode j]
    apply packetScoreNat_refine_column
    intro o d
    unfold condTable
    split_ifs
    · exact div_nonneg (hp o d) (labelMass_nonneg hp j)
    · exact le_rfl
  rw [hlabel] at hsplit
  have hL (j : I) : labelMass q J j = labelMass p J j := labelMass_refine_localizer p J encode j
  simp_rw [hL, hcond] at hsplit
  have hbound := tablePacketScore_le_refineTable p (fun o d => encode d (J o)) m w ℓ hp hprob
  rw [← packetScoreNat_eq_tablePacketScore _ _ _ _ hp,
    ← packetScoreNat_eq_tablePacketScore _ _ _ _ hq, hsplit] at hbound
  exact hbound

end Localizer

/-- Bounded lists of localizers at each aperture give an actual fixed
finite relative code. Empty unused lists impose no extra condition. -/
theorem exists_relative_localizer_code {D I : Type*} [DecidableEq I] [Nonempty I]
    (C : ℕ) (hC : 0 < C) (s : D → Finset I) (hcard : ∀ d, (s d).card ≤ C) :
    ∃ (encode : D → I → Fin C) (decode : D → Fin C → I),
      ∀ d j, j ∈ s d → decode d (encode d j) = j := by
  classical
  let encode : D → I → Fin C := fun d j =>
    if hj : j ∈ s d then
      ⟨((s d).equivFin ⟨j, hj⟩).val,
        lt_of_lt_of_le ((s d).equivFin ⟨j, hj⟩).isLt (hcard d)⟩
    else ⟨0, hC⟩
  let decode : D → Fin C → I := fun d k =>
    if hk : k.val < (s d).card then ((s d).equivFin.symm ⟨k.val, hk⟩).val
    else Classical.arbitrary I
  refine ⟨encode, decode, ?_⟩
  intro d j hj
  have hi := ((s d).equivFin ⟨j, hj⟩).isLt
  simp only [encode, dif_pos hj, decode, dif_pos hi]
  exact congrArg Subtype.val ((s d).equivFin.symm_apply_apply ⟨j, hj⟩)

/-- A literal finite compatible-localizer count suffices for the score
split; the number of all geometric localizers is never charged. -/
theorem packetScoreNat_le_localizer_split_of_cover
    {O D I : Type*} [Fintype O] [Fintype D] [Fintype I] [DecidableEq I] [Nonempty I]
    (p : O → D → ℝ) (J : O → I) (C : ℕ) (hC : 0 < C)
    (s : D → Finset I) (hcard : ∀ d, (s d).card ≤ C)
    (hp : ∀ o d, 0 ≤ p o d) (hprob : (∑ o, ∑ d, p o d) = 1)
    (hcover : ∀ o d, p o d ≠ 0 → J o ∈ s d)
    (m : O → ℝ) (w : D → ℝ) (ℓ : ℝ) :
    packetScoreNat p m w ℓ ≤ labelEntropy p J +
      (∑ j, labelMass p J j * packetScoreNat (condTable p J j) m w ℓ) +
      (1 / 2 : ℝ) * Real.log C := by
  obtain ⟨encode, decode, hcode⟩ := exists_relative_localizer_code C hC s hcard
  simpa only [Fintype.card_fin] using packetScoreNat_le_localizer_split p J encode decode
    hp hprob (fun o d h => hcode d (J o) (hcover o d h)) m w ℓ

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
