-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/WinningScores.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/WinningScores.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.ScoreAmbiguity
import Submission.Lib.BR3PacketScore.Winner
import Submission.Lib.BR3PacketScore.LabelSplit

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators
open Submission.Lib.BR3PacketScore

/-- Pointwise mass domination and a constant aperture-weight shift give
their precise score costs, with no condition on unused masses or labels. -/
theorem packetScoreNat_le_of_mass_and_weight
    {O D : Type*} [Fintype O] [Fintype D]
    (p : O → D → ℝ) (m m' : O → ℝ) (w w' : D → ℝ) (ℓ C c : ℝ)
    (hp : ∀ o d, 0 ≤ p o d) (hprob : (∑ o, ∑ d, p o d) = 1)
    (hell : 0 ≤ ℓ) (hC : 0 < C)
    (hm : ∀ o d, 0 < p o d → 0 < m o ∧ m o ≤ C * m' o)
    (hw : ∀ o d, 0 < p o d → w d ≤ w' d + c) :
    packetScoreNat p m w ℓ ≤ packetScoreNat p m' w' ℓ +
      (3 / 2 : ℝ) * Real.log C + (ℓ / 2) * c := by
  have hlog : (∑ o, ∑ d, p o d * Real.log (m o)) ≤
      (∑ o, ∑ d, p o d * Real.log (m' o)) + Real.log C := by
    calc
      _ ≤ ∑ o, ∑ d, p o d * (Real.log (m' o) + Real.log C) := by
        apply Finset.sum_le_sum
        intro o _
        apply Finset.sum_le_sum
        intro d _
        rcases (hp o d).eq_or_lt with hz | hpos
        · simp [← hz]
        · have hprod := (hm o d hpos).1.trans_le (hm o d hpos).2
          have hm' : 0 < m' o := pos_of_mul_pos_right hprod hC.le
          have h := Real.log_le_log (hm o d hpos).1 (hm o d hpos).2
          rw [Real.log_mul hC.ne' hm'.ne'] at h
          exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
      _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [hprob, one_mul]
  have hweight : (∑ o, ∑ d, p o d * w d) ≤
      (∑ o, ∑ d, p o d * w' d) + c := by
    calc
      _ ≤ ∑ o, ∑ d, p o d * (w' d + c) := by
        apply Finset.sum_le_sum
        intro o _
        apply Finset.sum_le_sum
        intro d _
        rcases (hp o d).eq_or_lt with hz | hpos
        · simp [← hz]
        · exact mul_le_mul_of_nonneg_left (hw o d hpos) hpos.le
      _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [hprob, one_mul]
  have hweight' := mul_le_mul_of_nonneg_left hweight
    (show 0 ≤ ℓ / 2 from div_nonneg hell (by norm_num))
  rw [packetScoreNat_eq_frozen p hp, packetScoreNat_eq_frozen p hp]
  nlinarith only [hlog, hweight']

/-- Choose one actual class at each active output. A nonzero original
test forces the selected class test to be nonzero. -/
theorem exists_winning_mass_tag {O : Type*} {S : ℕ} (hS : 0 < S)
    (active : O → Prop) (x err : O → ℂ) (y : O → Fin S → ℂ) {q : ℝ}
    (hq : q ≤ 1 / 2)
    (hdec : ∀ o, active o → x o = ∑ j, y o j + err o)
    (herr : ∀ o, active o → ‖err o‖ ≤ q * ‖x o‖)
    (hx : ∀ o, active o → x o ≠ 0) :
    ∃ win : O → Fin S, ∀ o, active o →
      ‖x o‖ ^ 2 ≤ 4 * (S : ℝ) ^ 2 * ‖y o (win o)‖ ^ 2 ∧ y o (win o) ≠ 0 := by
  classical
  have hex (o : O) : ∃ j : Fin S, active o →
      ‖x o‖ ^ 2 ≤ 4 * (S : ℝ) ^ 2 * ‖y o j‖ ^ 2 ∧ y o j ≠ 0 := by
    by_cases ha : active o
    · obtain ⟨j, hj⟩ := winner_norm_sq_le_four hS (x o) (err o) (y o) hq (hdec o ha) (herr o ha)
      refine ⟨j, fun _ => ⟨hj, ?_⟩⟩
      intro hz
      have hp := sq_pos_of_pos (norm_pos_iff.mpr (hx o ha))
      rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hj
      exact (not_lt_of_ge hj) hp
    · exact ⟨⟨0, hS⟩, fun h => (ha h).elim⟩
  choose win hwin using hex
  exact ⟨win, hwin⟩

/-- The current output score is controlled by the actual winning local
mass scores. Relative aperture coding preserves the geometric entropy;
mass loss and the rescaling shift are the only other displayed costs. -/
theorem packetScoreNat_le_winning_localizer_scores
    {O D I K : Type*} [Fintype O] [Fintype D] [Fintype I] [Fintype K]
    [DecidableEq I] [DecidableEq K]
    (p : O → D → ℝ) (J : O → I) (encode : D → I → K) (decode : D → K → I)
    (m : O → ℝ) (mloc : I → O → ℝ) (w : D → ℝ) (wloc : I → D → ℝ)
    (ℓ C b₀ : ℝ) (hp : ∀ o d, 0 ≤ p o d) (hprob : (∑ o, ∑ d, p o d) = 1)
    (hell : 0 ≤ ℓ) (hC : 0 < C)
    (hcode : ∀ o d, p o d ≠ 0 → decode d (encode d (J o)) = J o)
    (hm : ∀ o d, 0 < p o d → 0 < m o ∧ m o ≤ C * mloc (J o) o)
    (hw : ∀ o d, 0 < p o d → w d ≤ wloc (J o) d + 2 * b₀) :
    packetScoreNat p m w ℓ ≤ labelEntropy p J + b₀ * ℓ +
      (∑ j, labelMass p J j * packetScoreNat (condTable p J j) (mloc j) (wloc j) ℓ) +
      (3 / 2 : ℝ) * Real.log C + (1 / 2 : ℝ) * Real.log (Fintype.card K) := by
  classical
  have hμ (j : I) : 0 ≤ labelMass p J j := labelMass_nonneg hp j
  have hμsum : (∑ j, labelMass p J j) = 1 := by
    change (∑ j, tagMass p (fun o _ => J o) j) = 1
    rw [sum_tagMass]
    exact hprob
  have hcomp (j : I) (hj : 0 < labelMass p J j) :
      packetScoreNat (condTable p J j) m w ℓ ≤
        packetScoreNat (condTable p J j) (mloc j) (wloc j) ℓ +
          (3 / 2 : ℝ) * Real.log C + b₀ * ℓ := by
    have hcp : ∀ o d, 0 ≤ condTable p J j o d := by
      intro o d
      unfold condTable
      split_ifs
      · exact div_nonneg (hp o d) hj.le
      · exact le_rfl
    have hcsum : (∑ o, ∑ d, condTable p J j o d) = 1 := by
      apply mul_left_cancel₀ hj.ne'
      have h : labelMass p J j * (∑ o, ∑ d, condTable p J j o d) = labelMass p J j := by
        simp_rw [Finset.mul_sum, labelMass_mul_condTable hp]
        rfl
      simpa only [mul_one] using h
    have hpos (o : O) (d : D) (h : 0 < condTable p J j o d) : J o = j ∧ 0 < p o d := by
      unfold condTable at h
      split_ifs at h with hJ
      · exact ⟨hJ, (div_pos_iff_of_pos_right hj).mp h⟩
      · exact (lt_irrefl _ h).elim
    have h := packetScoreNat_le_of_mass_and_weight (condTable p J j) m (mloc j) w (wloc j)
      ℓ C (2 * b₀) hcp hcsum hell hC
      (fun o d h => by simpa only [(hpos o d h).1] using hm o d (hpos o d h).2)
      (fun o d h => by simpa only [(hpos o d h).1] using hw o d (hpos o d h).2)
    nlinarith only [h]
  have hsum : (∑ j, labelMass p J j * packetScoreNat (condTable p J j) m w ℓ) ≤
      (∑ j, labelMass p J j * packetScoreNat (condTable p J j) (mloc j) (wloc j) ℓ) +
        (3 / 2 : ℝ) * Real.log C + b₀ * ℓ := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
      show labelMass p J j * packetScoreNat (condTable p J j) m w ℓ ≤
        labelMass p J j * (packetScoreNat (condTable p J j) (mloc j) (wloc j) ℓ +
          (3 / 2 : ℝ) * Real.log C + b₀ * ℓ) from by
        rcases (hμ j).eq_or_lt with hz | hj
        · simp [← hz]
        · exact mul_le_mul_of_nonneg_left (hcomp j hj) hj.le)
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμsum, one_mul] at h
    exact h
  have hsplit := packetScoreNat_le_localizer_split p J encode decode hp hprob hcode m w ℓ
  linarith only [hsum, hsplit]

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
