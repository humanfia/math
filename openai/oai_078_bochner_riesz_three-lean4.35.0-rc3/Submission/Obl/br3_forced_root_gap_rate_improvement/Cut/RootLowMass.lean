/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/RootLowMass.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PacketCoherence
import Submission.Obl.br3_packet_preliminary_rate.Counting
import Submission.Obl.br3_packet_preliminary_rate.ScoreBounds
import Submission.Obl.br3_packet_preliminary_rate.Main
import Submission.Obl.br3_reference_modulation_exterior_square_tail.TailPacking

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- At zero duration there is exactly one time box. Its physical position
is the position transported to the original root anchor. -/
theorem zero_duration_geometry {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) (ht : S.t = 0) :
    S.nt = 0 ∧ (∀ O, S.box (S.c O) = 0) ∧
      (∀ O, S.refPos O = S.rootPos O) ∧ S.ρt = S.ρ0 ∧ S.σt = S.ρ0 := by
  have hn : S.nt = 0 := by simp [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.nt, ht]
  have hb (O : Fin S.m) : S.box (S.c O) = 0 := by
    have hh := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.box_mem_Ico hS O
    rw [hn] at hh
    have hbounds := Finset.mem_Ico.mp hh
    norm_num at hbounds
    omega
  refine ⟨hn, hb, ?_, ?_, ?_⟩
  · intro O
    simp only [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.refPos, hb O,
      Submission.Obl.br3_packet_preliminary_rate.PacketSystem.boxCenter, hn,
      pow_zero, Int.cast_zero, zero_add, div_one,
      Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rootPos]
  · simp only [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ρt, ht,
      zero_div, neg_zero, Real.rpow_zero, mul_one,
      Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ρ0]
  · simp only [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.σt, ht,
      zero_div, Real.rpow_zero, mul_one,
      Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ρ0]

/-- Natural-scale packing gives a polynomial bound on every zero-duration
physical site family. No positive lower duration is assumed for its class. -/
theorem zero_duration_card_sites_le {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) (ht : S.t = 0) (hR : 0 ≤ B.R) :
    (S.m : ℝ) ≤ ((1 + 2 * B.R) ^ 3 * (800 * B.J * (8 * B.R + 2) ^ 2)) * S.lam ^ 2 := by
  classical
  obtain ⟨hn, hb, href, hρt, hσt⟩ := zero_duration_geometry hS ht
  have hsep := inClass_siteSep hS
  let col : Fin S.m → Fin B.J := fun O => ⟨S.scol O, hsep.1 O⟩
  have hpacking := Submission.Obl.br3_reference_modulation_exterior_square_tail.colored_decay_sum
    Finset.univ S.W S.rootPos
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS)
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_one hS) hR col
    (by
      intro O _ O' _ hOO' hc
      have hh := hsep.2 O O' hOO' (congrArg Fin.val hc) ((hb O).trans (hb O').symm)
      simpa only [hρt, hσt, href] using hh)
    (fun O _ => (inClass_siteWindow hS O).2.1) 0
  have hroot (O : Fin S.m) : ‖S.rootPos O‖ ≤ 2 * B.R := by
    rw [← href O]
    exact Submission.Obl.br3_packet_preliminary_rate.PacketSystem.norm_refPos_le hS O
  have hcount : (S.m : ℝ) ≤
      (1 + 2 * B.R) ^ 3 * (∑ O, 1 / (1 + ‖S.rootPos O‖) ^ 3) := by
    calc
      _ = ∑ _O : Fin S.m, (1 : ℝ) := by simp
      _ ≤ ∑ O, (1 + 2 * B.R) ^ 3 * (1 / (1 + ‖S.rootPos O‖) ^ 3) := by
        apply Finset.sum_le_sum
        intro O _
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        simpa only [one_mul] using pow_le_pow_left₀
          (by positivity : 0 ≤ 1 + ‖S.rootPos O‖) (by linarith [hroot O]) 3
      _ = _ := (Finset.mul_sum ..).symm
  have hscale : S.ρ0⁻¹ ^ 4 = S.lam ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, inv_pow, rho0_sq hS, inv_inv]
  simp only [zero_add, hscale] at hpacking
  exact hcount.trans (by
    have hh := mul_le_mul_of_nonneg_left hpacking
      (by positivity : 0 ≤ (1 + 2 * B.R) ^ 3)
    simpa only [mul_assoc] using hh)

/-- The logarithmic site count at the root is uniform before the physical
family. The extra one makes its constant positive even for an empty class. -/
theorem exists_zero_duration_log_card_bound (B : ClassBounds) (hR : 0 ≤ B.R) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : PacketSystem, S.InClass B → S.t = 0 → 0 < S.m →
      Real.log S.m ≤ Real.log C + 2 * S.HP * S.ℓ := by
  let C := (1 + 2 * B.R) ^ 3 * (800 * B.J * (8 * B.R + 2) ^ 2) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro S hS ht hm
  have hbound := zero_duration_card_sites_le hS ht hR
  have hbound' : (S.m : ℝ) ≤ C * S.lam ^ 2 := hbound.trans
    (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg _))
  have hlog := Real.log_le_log (by exact_mod_cast hm) hbound'
  rw [Real.log_mul hC.ne' (pow_ne_zero _ (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.lam_pos hS).ne'),
    Real.log_pow] at hlog
  have hloglam := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_lam_eq hS
  change Real.log S.lam = S.HP * S.ℓ at hloglam
  rw [hloglam] at hlog
  norm_num at hlog
  simpa only [mul_assoc] using hlog

/-- The root low-mass branch has a fixed score gap from the supplied norm
certificate. Its class and precision constant are fixed before all root
systems and laws, without asserting a positive lower duration. -/
theorem exists_zero_duration_low_mass_bound (B : ClassBounds) (hR : 0 ≤ B.R) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : PacketSystem, S.InClass B → S.t = 0 →
      (3 / 2 : ℝ) * Real.log C ≤ S.ℓ →
      ∀ γ K E : ℝ, 0 ≤ γ → γ ≤ 1 → 0 < E →
        (3 / 2 : ℝ) * Real.log E ≤ K * S.ℓ →
      ∀ (k : ℕ) (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture),
        S.EndpointLaw p D →
        (∀ O j, 0 < p O j → S.mass O ≤ S.ε ^ (4 * B.Hhi + 4) * E) →
        S.scoreNat γ p D ≤ (K - 3) * S.ℓ := by
  obtain ⟨C, hC, hcard⟩ := exists_zero_duration_log_card_bound B hR
  refine ⟨C, hC, ?_⟩
  intro S hS ht hℓ γ K E hγ hγ1 hE hK k p D hp hfloor
  have hell := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have hm : 0 < S.m := by
    by_contra h
    have hm0 : S.m = 0 := by omega
    have hz : (∑ O, ∑ j, p O j) = 0 := by
      apply Finset.sum_eq_zero
      intro O _
      exact False.elim (by have := O.isLt; omega)
    linarith [hp.2.1]
  have hlogm := hcard S hS ht hm
  have hscore := frozenScore_le_of_mass_bound p hp.1 hp.2.1 S.mass
    (fun j => apWeight γ (D j).b (D j).a) S.ℓ hell.le
    (B := S.ε ^ (4 * B.Hhi + 4) * E) (W := S.HP)
    (mul_pos (Real.rpow_pos_of_pos hS.1 _) hE)
    (fun O j hOj => ⟨(hp.2.2 O j hOj).2.2, hfloor O j hOj⟩)
    (by
      intro O j hOj
      have hh := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.apWeight_le
        hγ hγ1 (hp.2.2 O j hOj).1.1 (hp.2.2 O j hOj).1.2.1
      have ha := (hp.2.2 O j hOj).1.2.2
      rw [ht] at ha
      linarith)
  change S.scoreNat γ p D ≤ (3 / 2 : ℝ) * Real.log (Fintype.card (Fin S.m)) +
    (3 / 2 : ℝ) * Real.log (S.ε ^ (4 * B.Hhi + 4) * E) + (S.ℓ / 2) * S.HP at hscore
  rw [Fintype.card_fin, Real.log_mul (Real.rpow_pos_of_pos hS.1 _).ne' hE.ne',
    Real.log_rpow hS.1, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS]
    at hscore
  have hHP : 0 ≤ S.HP := by
    have hh := hS.2.2.2.2.2.2.1
    rwa [ht] at hh
  have hHPell := mul_nonneg hHP hell.le
  have hHhi := mul_le_mul_of_nonneg_right hS.2.2.2.2.1 hell.le
  nlinarith

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
