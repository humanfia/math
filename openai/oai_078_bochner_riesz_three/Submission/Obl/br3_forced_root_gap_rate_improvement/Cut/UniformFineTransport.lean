-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/UniformFineTransport.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.FinePhysicalTransport
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceTail.TransportPrecision
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.RootTransferParameters

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate
open Submission.Lib.BR3PacketScore

namespace PacketSystem

/-- Complete uniform physical local transport below the uncertainty
boundary. Every cap tail, contributor enlargement, prediction count and
time-parity cost is derived and absorbed, with all choices preceding the
physical family and its current stochastic law. -/
theorem exists_uniform_fine_physical_transport_bound
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B : ClassBounds) (hB : B.Valid) {γ η μ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hμ : 0 < μ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ m₀ g : ℝ, 0 < m₀ →
      (∀ i, S.co i ≠ 0 → ‖S.co i‖ ^ 2 ≤ m₀) →
      (∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ S.HP / 2 →
        ∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
          ((activeRootCap S U z w b a).card : ℝ) ≤
            (1 / S.ε) ^ (g - apWeight γ b a)) →
      ∀ (k : ℕ) (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture),
        S.EndpointLaw p D →
        (∀ O j, 0 < p O j → S.ε ^ (4 * B.Hhi + 4) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) →
        (∀ O j, 0 < p O j → (D j).a + S.t + μ ≤ S.HP / 2) →
        S.scoreNat γ p D ≤
          Real.log ((Finset.univ.filter (fun i => S.co i ≠ 0)).card : ℕ) +
          (3 / 2 : ℝ) * Real.log m₀ + (S.ℓ / 2) * (g + γ * S.t) + η * S.ℓ := by
  classical
  have hR : 0 ≤ B.R := zero_le_one.trans hB.2.2.2.2.1
  let δ := min (η / 64) (μ / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδη : δ ≤ η / 64 := min_le_left _ _
  have hδμ : δ < μ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨Ntail, htail⟩ := exists_transport_tail_order B hB (A := 4 * B.Hhi + 4) hδ
  obtain ⟨C, Ctail, εP, hC, hCtail, hεP, hphysical⟩ := exists_fine_physical_transport_bound htransport B hB
    hγ hγ1 (show 0 < η / 2 by positivity) Ntail
  obtain ⟨εT, hεT, htailT⟩ := htail Ctail hCtail
  obtain ⟨εG, hεG, hgeometry⟩ := exists_transport_geometry_precision B hR hδ hδμ
  let L := max (8 * rootCoverLogConstant (2 * B.R + 1) C / η) (3 * Real.log 2 / η)
  refine ⟨min εP (min εT (min εG (Real.exp (-L)))),
    lt_min hεP (lt_min hεT (lt_min hεG (Real.exp_pos _))), ?_⟩
  intro S hS hε m₀ g hm₀ hsource hcounts k p D hp hfloor hmargin
  have hell := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have hεP' := hε.trans_le (min_le_left _ _)
  have hεT' := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεG' := hε.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεL' := hε.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hlarge : L < S.ℓ := by
    have hh := Real.log_lt_log hS.1 hεL'
    rw [Real.log_exp, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS] at hh
    linarith
  have hconst : rootCoverLogConstant (2 * B.R + 1) C ≤ (η / 8) * S.ℓ := by
    have hh : 8 * rootCoverLogConstant (2 * B.R + 1) C / η ≤ S.ℓ := (le_max_left _ _).trans hlarge.le
    rw [div_le_iff₀ hη] at hh
    nlinarith
  have hparityCost : (3 / 2 : ℝ) * Real.log 2 ≤ (η / 2) * S.ℓ := by
    have hh : 3 * Real.log 2 / η ≤ S.ℓ := (le_max_right _ _).trans hlarge.le
    rw [div_le_iff₀ hη] at hh
    nlinarith
  let T := S.ε ^ (-δ)
  have hT : 1 ≤ T := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hS.1 hS.2.1.le (by linarith)
  have hlogT : Real.log T = δ * S.ℓ := by
    dsimp [T]
    rw [Real.log_rpow hS.1, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS]
    ring
  have hcover := originalRootCoverError_le (R := 2 * B.R + 1) (by linarith : 0 ≤ 2 * B.R + 1) hT hC
  rw [hlogT] at hcover
  have hδell := mul_le_mul_of_nonneg_right hδη hell.le
  have hcoverBudget : originalRootCoverError (2 * B.R + 1) T C ≤ (η / 4) * S.ℓ := by nlinarith
  have htailBudget : Ctail / T ^ (2 * (Ntail + 3)) * S.n ≤ S.ε ^ (4 * B.Hhi + 4) / 4 :=
    htailT S hS hεT'
  have ht : 0 ≤ S.t := (t_pos_of_inClass hB hS).le
  have hgeom (O : Fin S.m) (j : Fin k) (hOj : 0 < p O j) :
      (4 * B.R + 3) * S.ρt ≤ S.ε ^ (D j).a ∧
        (2 * (T + 4 * B.R + 4) + 1) * S.ρ0 ≤ S.ε ^ ((D j).a + S.t) :=
    hgeometry S hS ht hεG' (D j).a (hmargin O j hOj)
  have hpositive : 0 < ∑ O, ∑ j, p O j := by rw [hp.2.1]; norm_num
  obtain ⟨O₀, -, hO₀⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun O _ => Finset.sum_nonneg fun j _ => hp.1 O j)).mp hpositive
  obtain ⟨j₀, -, hj₀⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hp.1 O₀ j)).mp hO₀
  have htL : S.t ≤ S.HP / 2 := by
    have ha := (hp.2.2 O₀ j₀ hj₀).1
    have ha₀ : 0 ≤ (D j₀).a := ha.1.trans ha.2.1
    linarith [hmargin O₀ j₀ hj₀]
  let tag : Fin S.m → Fin k → Bool := fun O _ => decide (S.box (S.c O) % 2 = 0)
  let bound := Real.log ((Finset.univ.filter (fun i => S.co i ≠ 0)).card : ℕ) +
    (3 / 2 : ℝ) * Real.log m₀ + (S.ℓ / 2) * (g + γ * S.t) + (η / 2) * S.ℓ
  have hparts : ∀ b : Bool, 0 < tagMass p tag b →
      frozenScore (tagTable p tag b) S.mass (fun j => apWeight γ (D j).b (D j).a) S.ℓ ≤ bound := by
    intro b hb
    have hlaw := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.endpointLaw_tagTable hp tag hb
    have hsupp (O : Fin S.m) (j : Fin k) (hOj : 0 < tagTable p tag b O j) : 0 < p O j :=
      (tagTable_pos' hp.1 hOj).2
    have hpar (O : Fin S.m) (j : Fin k) (hOj : 0 < tagTable p tag b O j) :
        S.box (S.c O) % 2 = (if b then 0 else 1 : ℤ) := by
      have hh := (tagTable_pos' hp.1 hOj).1
      have hlo := Int.emod_nonneg (S.box (S.c O)) (by norm_num : (2 : ℤ) ≠ 0)
      have hhi := Int.emod_lt_of_pos (S.box (S.c O)) (by norm_num : (0 : ℤ) < 2)
      cases b with
      | false =>
        have hn : S.box (S.c O) % 2 ≠ 0 := by
          simpa only [tag, decide_eq_false_iff_not] using hh
        simp only [Bool.false_eq_true, ite_false]
        omega
      | true =>
        simpa only [tag, decide_eq_true_eq, ite_true] using hh
    have hscore := hphysical S hS hεP' htL T (S.ε ^ (4 * B.Hhi + 4)) m₀ g hT
      (Real.rpow_pos_of_pos hS.1 _) hm₀ htailBudget hsource hcounts
      k (tagTable p tag b) D (if b then 0 else 1) hlaw
      (fun O j hOj => hfloor O j (hsupp O j hOj)) hpar
      (fun O j hOj => by linarith [hmargin O j (hsupp O j hOj)])
      (fun O j hOj => hgeom O j (hsupp O j hOj))
    rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.scoreNat_eq_frozenScore] at hscore
    have hcoverExtra : 0 ≤ (1 / 2 : ℝ) *
        Real.log ((2 * ⌈2 * (T + 2 * (2 * B.R + 1) + 2) + 7⌉₊ + 1) ^ 4 : ℕ) :=
      mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
    dsimp only [originalRootCoverError] at hcoverBudget
    dsimp only [bound]
    have hlogC : Real.log C ≤ Real.log (2 * C) := Real.log_le_log hC (by linarith)
    have hradius : T + 2 * (2 * B.R + 1) + 2 = T + 4 * B.R + 4 := by ring
    rw [hradius] at hcoverBudget hcoverExtra
    nlinarith
  have hsplit := frozenScore_le_of_tag_bounds p hp.1 hp.2.1 S.mass
    (fun j => apWeight γ (D j).b (D j).a) S.ℓ bound tag hparts
  rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.scoreNat_eq_frozenScore]
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hsplit
  dsimp only [bound] at hsplit
  nlinarith

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
