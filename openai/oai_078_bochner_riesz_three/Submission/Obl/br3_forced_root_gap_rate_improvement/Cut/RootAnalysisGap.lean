/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/RootAnalysisGap.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.OriginalRootTransfer
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.RootLowMass
import Submission.Obl.br3_packet_preliminary_rate.ScoreSplitBounds

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate
open Submission.Lib.BR3PacketScore

/-- The complete geometric count and cover cost at the original root. -/
noncomputable def originalRootCoverError (R T C : ℝ) : ℝ :=
  let r := T + 2 * R + 2
  (3 / 2 : ℝ) * Real.log (⌈(2 * r + 1) ^ 2 * (2 * (r + 2) + 1) ^ 2⌉₊ : ℕ) +
    (1 / 2 : ℝ) * Real.log ((2 * ⌈2 * r + 7⌉₊ + 1) ^ 4 : ℕ) +
    (3 / 2 : ℝ) * Real.log (2 * C)

namespace PacketSystem

/-- An actual coefficient-root gap bounds every physical root analysis
law with the same occupied width constraint. Both its high- and low-mass
parts are proved from physical packets, with only the explicit cap-tail,
cover and two-tag errors. -/
theorem exists_root_analysis_gap_bound (B : ClassBounds) (hR : 0 ≤ B.R)
    (ha₀ : 0 < B.a₀)
    (hA : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ k,
      B.A k ≤ A₀ ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) (N : ℕ) :
    ∃ C Cₗ : ℝ, 0 < C ∧ 0 < Cₗ ∧
      ∀ S : PacketSystem, S.InClass B → S.t = 0 →
        (3 / 2 : ℝ) * Real.log Cₗ ≤ S.ℓ →
      ∀ (T γ K α κ Rerr : ℝ), 1 ≤ T → 0 ≤ γ → γ ≤ 1 → 0 ≤ κ → κ ≤ 3 → 0 ≤ Rerr →
        S.RootBoundedS γ K → K = PacketSystem.rootLevel S γ →
        PacketSystem.RootGap S γ α κ →
        C / T ^ (2 * (N + 1)) ≤ S.ε ^ (4 * B.Hhi + 4) / 2 →
        originalRootCoverError B.R T C ≤ Rerr * S.ℓ →
      ∀ (k : ℕ) (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture),
        S.EndpointLaw p D →
        (∀ O j, 0 < p O j → S.HP / 2 - α ≤ (D j).b) →
        S.scoreNat γ p D ≤ (K - κ + Rerr) * S.ℓ + (3 / 2 : ℝ) * Real.log 2 := by
  classical
  obtain ⟨C, hC, htransfer⟩ := exists_original_root_score_transfer B hR ha₀ hA N
  obtain ⟨Cₗ, hCₗ, hlow⟩ := exists_zero_duration_low_mass_bound B hR
  refine ⟨C, Cₗ, hC, hCₗ, ?_⟩
  intro S hS ht hℓ T γ K α κ Rerr hT hγ hγ1 hκ hκ3 hRerr hK hcanonical hgap
    htail herror k p D hp hwidth
  have hell := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have ht₀ : 0 ≤ S.t := by rw [ht]
  let E := ∑ i, ‖S.co i‖ ^ 2
  have hE : 0 < E := by
    have hpositive : 0 < ∑ O, ∑ j, p O j := by rw [hp.2.1]; norm_num
    obtain ⟨O, _, hO⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun O _ => Finset.sum_nonneg fun j _ => hp.1 O j)).mp hpositive
    obtain ⟨j, _, hOj⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hp.1 O j)).mp hO
    exact Submission.Obl.br3_packet_preliminary_rate.PacketSystem.energy_pos_of_mass_pos
      (hp.2.2 O j hOj).2.2
  let θ := S.ε ^ (4 * B.Hhi + 4)
  have hθ : 0 < θ := Real.rpow_pos_of_pos hS.1 _
  let tag : Fin S.m → Fin k → Bool := fun O _ => decide (θ * E ≤ S.mass O)
  have hparts : ∀ b : Bool, 0 < tagMass p tag b →
      frozenScore (tagTable p tag b) S.mass
        (fun j => apWeight γ (D j).b (D j).a) S.ℓ ≤ (K - κ + Rerr) * S.ℓ := by
    intro b hb
    have hlaw := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.endpointLaw_tagTable
      hp tag hb
    cases b with
    | false =>
      have hl := hlow S hS ht hℓ γ K E hγ hγ1 hE hK.2 k (tagTable p tag false) D hlaw
        (by
          intro O j hOj
          obtain ⟨hfalse, -⟩ := tagTable_pos' hp.1 hOj
          have hnot : ¬ θ * E ≤ S.mass O := by simpa only [tag, decide_eq_false_iff_not] using hfalse
          exact (lt_of_not_ge hnot).le)
      have hupper : (K - 3) * S.ℓ ≤ (K - κ + Rerr) * S.ℓ := by
        apply mul_le_mul_of_nonneg_right _ hell.le
        linarith
      exact hl.trans hupper
    | true =>
      obtain ⟨Q, hQ, hQwidth, hscore⟩ := htransfer S hS ht₀ T θ hT hθ htail γ
        (S.HP / 2 - α) k (tagTable p tag true) D hlaw
        (by
          intro O j hOj
          obtain ⟨htrue, -⟩ := tagTable_pos' hp.1 hOj
          simpa only [tag, decide_eq_true_eq] using htrue)
        (fun O j hOj => hwidth O j (tagTable_pos' hp.1 hOj).2)
      have hroot := hgap Q hQ hQwidth
      rw [← hcanonical] at hroot
      have hn := (zero_duration_geometry hS ht).1
      rw [hn] at hscore
      norm_num only [pow_zero, Nat.cast_one, Real.log_one, add_zero] at hscore
      rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.scoreNat_eq_frozenScore] at hscore
      dsimp only [originalRootCoverError] at herror
      change frozenScore (tagTable p tag true) S.mass
        (fun j => apWeight γ (D j).b (D j).a) S.ℓ ≤ _
      nlinarith
  have hsplit := frozenScore_le_of_tag_bounds p hp.1 hp.2.1 S.mass
    (fun j => apWeight γ (D j).b (D j).a) S.ℓ ((K - κ + Rerr) * S.ℓ) tag hparts
  rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.scoreNat_eq_frozenScore]
  simpa only [Fintype.card_bool, Nat.cast_ofNat] using hsplit

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
