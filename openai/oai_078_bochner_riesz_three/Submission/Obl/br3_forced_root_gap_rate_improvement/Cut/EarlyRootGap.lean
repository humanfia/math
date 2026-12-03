/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/EarlyRootGap.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.RootTransferParameters
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.LowMassFloor

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate
open Submission.Lib.BR3PacketScore

namespace PacketSystem

/-- The original coefficient gap controls every physical endpoint law at
positive duration, with one unit of loss per unit of duration. All truncation,
counting and floor choices are uniform over the physical system and its law. -/
theorem exists_uniform_endpoint_root_gap_bound (B : ClassBounds) (hB : B.Valid)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ γ K α κ : ℝ, 0 ≤ γ → γ ≤ 1 → 0 ≤ κ → κ ≤ 3 →
        S.RootBoundedS γ K → K = PacketSystem.rootLevel S γ →
        PacketSystem.RootGap S γ α κ →
      ∀ (k : ℕ) (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture),
        S.EndpointLaw p D →
        (∀ O j, 0 < p O j → S.HP / 2 - α ≤ (D j).b) →
        S.scoreNat γ p D ≤ (K - κ + S.t + η) * S.ℓ := by
  classical
  have hR : 0 ≤ B.R := zero_le_one.trans hB.2.2.2.2.1
  let δ := η / 32
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, htail⟩ := exists_root_tail_order (A := 4 * B.Hhi + 4) hδ
  obtain ⟨C, hC, htransfer⟩ := exists_original_root_score_transfer B hR hB.1
    hB.2.2.2.2.2.2 N
  obtain ⟨εT, hεT, htailT⟩ := htail C hC
  let L := max ((1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4))
    (max (4 * rootCoverLogConstant B.R C / η) (5 * Real.log 2 / η))
  refine ⟨min εT (Real.exp (-L)), lt_min hεT (Real.exp_pos _), ?_⟩
  intro S hS hε γ K α κ hγ hγ1 hκ hκ3 hK hcanonical hgap k p D hp hwidth
  have hell := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have ht : 0 ≤ S.t := (t_pos_of_inClass hB hS).le
  have hlarge : L < S.ℓ := by
    have hh := Real.log_lt_log hS.1 (hε.trans_le (min_le_right _ _))
    rw [Real.log_exp, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS] at hh
    linarith
  have hlow : (1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4) ≤ S.ℓ :=
    (le_max_left _ _).trans hlarge.le
  have hcoverConstant : rootCoverLogConstant B.R C ≤ (η / 4) * S.ℓ := by
    have hh : 4 * rootCoverLogConstant B.R C / η ≤ S.ℓ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlarge.le
    rw [div_le_iff₀ hη] at hh
    nlinarith
  have htag : (5 / 2 : ℝ) * Real.log 2 ≤ (η / 2) * S.ℓ := by
    have hh : 5 * Real.log 2 / η ≤ S.ℓ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hlarge.le
    rw [div_le_iff₀ hη] at hh
    nlinarith
  let T := S.ε ^ (-δ)
  have hT : 1 ≤ T := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hS.1 hS.2.1.le
    (by linarith : -δ ≤ 0)
  have hcover := originalRootCoverError_le hR hT hC
  have hlogT : Real.log T = δ * S.ℓ := by
    dsimp [T]
    rw [Real.log_rpow hS.1, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS]
    ring
  rw [hlogT] at hcover
  have hcoverBudget : originalRootCoverError B.R T C ≤ (η / 2) * S.ℓ := by
    dsimp [δ] at hcover
    nlinarith
  have htailBudget : C / T ^ (2 * (N + 1)) ≤ S.ε ^ (4 * B.Hhi + 4) / 2 :=
    htailT S.ε hS.1 (hε.trans_le (min_le_left _ _))
  have htime : Real.log (2 ^ S.nt : ℕ) ≤ S.t * S.ℓ + Real.log 2 := by
    exact_mod_cast Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_two_pow_nt_le hS ht
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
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
        (fun j => apWeight γ (D j).b (D j).a) S.ℓ ≤
          (K - κ + S.t + η / 2) * S.ℓ + Real.log 2 := by
    intro b hb
    have hlaw := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.endpointLaw_tagTable
      hp tag hb
    cases b with
    | false =>
      have hl := low_mass_score_le hB hS hγ hγ1 hE hK.2 hlow hlaw
        (by
          intro O j hOj
          obtain ⟨hfalse, -⟩ := tagTable_pos' hp.1 hOj
          have hnot : ¬ θ * E ≤ S.mass O := by
            simpa only [tag, decide_eq_false_iff_not] using hfalse
          exact (lt_of_not_ge hnot).le)
      have hupper : (K - 3) * S.ℓ ≤ (K - κ + S.t + η / 2) * S.ℓ := by
        apply mul_le_mul_of_nonneg_right _ hell.le
        linarith
      rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.scoreNat_eq_frozenScore] at hl
      exact hl.trans (hupper.trans (le_add_of_nonneg_right hlog2))
    | true =>
      obtain ⟨Q, hQ, hQwidth, hscore⟩ := htransfer S hS ht T θ hT hθ htailBudget γ
        (S.HP / 2 - α) k (tagTable p tag true) D hlaw
        (by
          intro O j hOj
          obtain ⟨htrue, -⟩ := tagTable_pos' hp.1 hOj
          simpa only [tag, decide_eq_true_eq] using htrue)
        (fun O j hOj => hwidth O j (tagTable_pos' hp.1 hOj).2)
      have hroot := hgap Q hQ hQwidth
      rw [← hcanonical] at hroot
      rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.scoreNat_eq_frozenScore] at hscore
      change frozenScore (tagTable p tag true) S.mass
        (fun j => apWeight γ (D j).b (D j).a) S.ℓ ≤ _
      change _ ≤ (η / 2) * S.ℓ at hcoverBudget
      dsimp only [originalRootCoverError] at hcoverBudget
      nlinarith
  have hsplit := frozenScore_le_of_tag_bounds p hp.1 hp.2.1 S.mass
    (fun j => apWeight γ (D j).b (D j).a) S.ℓ
    ((K - κ + S.t + η / 2) * S.ℓ + Real.log 2) tag hparts
  rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.scoreNat_eq_frozenScore]
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hsplit
  nlinarith

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
