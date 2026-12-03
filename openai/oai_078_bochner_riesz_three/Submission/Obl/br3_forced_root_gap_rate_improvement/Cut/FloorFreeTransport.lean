-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/FloorFreeTransport.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.UniformFineTransport
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.LowMassFloor

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketScore
open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- Natural-unit cap-class value on the original nonzero source population. -/
noncomputable def capClassValueNat (S : PacketSystem) (m g : ℝ) : ℝ :=
  Real.log ((Finset.univ.filter (fun i => S.co i ≠ 0)).card : ℕ) +
    (3 / 2 : ℝ) * Real.log m + (S.ℓ / 2) * g

/-- Off-boundary local transport for EVERY physical endpoint law. The
low-output part uses the actual coefficient norm option; the high-output
part is the fully constructed physical transport law. The resulting maximum
is exactly what a cap-class root certificate, including its norm option,
controls. No local output floor has to be inherited from a preceding cut. -/
theorem exists_floor_free_fine_transport_bound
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
        (∀ O j, 0 < p O j → (D j).a + S.t + μ ≤ S.HP / 2) →
        S.scoreNat γ p D ≤
          max ((3 / 2 : ℝ) * Real.log (∑ i, ‖S.co i‖ ^ 2)) (capClassValueNat S m₀ g) +
            (γ * S.t / 2) * S.ℓ + η * S.ℓ := by
  classical
  obtain ⟨εP, hεP, hphysical⟩ := exists_uniform_fine_physical_transport_bound
    htransport B hB hγ hγ1 (show 0 < η / 2 by positivity) hμ
  obtain ⟨εL, hεL, hlog⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := (3 / 2 : ℝ) * Real.log 2) (show 0 < η / 2 by positivity)
  let L := (1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4)
  refine ⟨min εP (min εL (Real.exp (-L))),
    lt_min hεP (lt_min hεL (Real.exp_pos _)), ?_⟩
  intro S hS hε m₀ g hm₀ hsource hcounts k p D hp hmargin
  have hell := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have hεP' := hε.trans_le (min_le_left _ _)
  have hεL' := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεell := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlarge : L ≤ S.ℓ := by
    have hh := Real.log_lt_log hS.1 hεell
    rw [Real.log_exp, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS] at hh
    linarith
  have hcost : (3 / 2 : ℝ) * Real.log 2 ≤ (η / 2) * S.ℓ := by
    have hh := (hlog S.ε hS.1 (lt_min hεL' hS.2.1)).le
    change (3 / 2 : ℝ) * Real.log 2 / S.ℓ ≤ η / 2 at hh
    exact (div_le_iff₀ hell).mp hh
  have ht : 0 ≤ S.t := hB.2.1.le.trans hS.2.2.2.2.2.1
  have hγt := mul_nonneg hγ.le ht
  let E := ∑ i, ‖S.co i‖ ^ 2
  have hpositive : 0 < ∑ O, ∑ j, p O j := by rw [hp.2.1]; norm_num
  obtain ⟨O₀, -, hO₀⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun O _ => Finset.sum_nonneg fun j _ => hp.1 O j)).mp hpositive
  obtain ⟨j₀, -, hj₀⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hp.1 O₀ j)).mp hO₀
  have hE : 0 < E := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.energy_pos_of_mass_pos
    (hp.2.2 O₀ j₀ hj₀).2.2
  let tag : Fin S.m → Fin k → Bool := fun O _ => decide (S.ε ^ (4 * B.Hhi + 4) * E ≤ S.mass O)
  let M := max ((3 / 2 : ℝ) * Real.log E) (capClassValueNat S m₀ g)
  let bound := M + (γ * S.t / 2) * S.ℓ + (η / 2) * S.ℓ
  have hparts (b : Bool) (hb : 0 < tagMass p tag b) :
      frozenScore (tagTable p tag b) S.mass (fun j => apWeight γ (D j).b (D j).a) S.ℓ ≤ bound := by
    have hlaw := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.endpointLaw_tagTable hp tag hb
    have hsupp (O : Fin S.m) (j : Fin k) (hOj : 0 < tagTable p tag b O j) : 0 < p O j :=
      (tagTable_pos' hp.1 hOj).2
    cases b with
    | false =>
      have hfloor (O : Fin S.m) (j : Fin k) (hOj : 0 < tagTable p tag false O j) :
          S.mass O ≤ S.ε ^ (4 * B.Hhi + 4) * E := by
        have hh := (tagTable_pos' hp.1 hOj).1
        have hn : ¬ S.ε ^ (4 * B.Hhi + 4) * E ≤ S.mass O := by
          simpa only [tag, decide_eq_false_iff_not] using hh
        exact (lt_of_not_ge hn).le
      have hK : (3 / 2 : ℝ) * Real.log E ≤
          (((3 / 2 : ℝ) * Real.log E) / S.ℓ) * S.ℓ := by
        rw [div_mul_cancel₀ _ hell.ne']
      have hs := low_mass_score_le hB hS hγ.le hγ1.le hE hK hlarge hlaw hfloor
      rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.scoreNat_eq_frozenScore] at hs
      have hKcancel : (((3 / 2 : ℝ) * Real.log E) / S.ℓ) * S.ℓ =
          (3 / 2 : ℝ) * Real.log E := div_mul_cancel₀ _ hell.ne'
      have hM : (3 / 2 : ℝ) * Real.log E ≤ M := le_max_left _ _
      dsimp only [bound]
      nlinarith
    | true =>
      have hfloor (O : Fin S.m) (j : Fin k) (hOj : 0 < tagTable p tag true O j) :
          S.ε ^ (4 * B.Hhi + 4) * E ≤ S.mass O := by
        have hh := (tagTable_pos' hp.1 hOj).1
        simpa only [tag, decide_eq_true_eq] using hh
      have hs := hphysical S hS hεP' m₀ g hm₀ hsource hcounts k (tagTable p tag true) D hlaw
        hfloor (fun O j hOj => hmargin O j (hsupp O j hOj))
      rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.scoreNat_eq_frozenScore] at hs
      have hM : capClassValueNat S m₀ g ≤ M := le_max_right _ _
      dsimp only [bound, capClassValueNat] at *
      nlinarith
  have hsplit := frozenScore_le_of_tag_bounds p hp.1 hp.2.1 S.mass
    (fun j => apWeight γ (D j).b (D j).a) S.ℓ bound tag hparts
  rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.scoreNat_eq_frozenScore]
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hsplit
  dsimp only [bound, M, E] at hsplit
  nlinarith

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
