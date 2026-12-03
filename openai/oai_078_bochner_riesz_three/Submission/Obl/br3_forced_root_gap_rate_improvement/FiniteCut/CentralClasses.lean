-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/CentralClasses.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.CoefficientClasses

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators

/-- The count, energy and coefficient floor returned by a central cut
give fixed mass/cap alphabets. Its common input energy may be arbitrarily
small: only positivity is needed, and the bounds are relative to it. -/
theorem exists_central_coefficient_classes {n : ℕ}
    (V X : Fin n → E2) (co : Fin n → ℂ)
    {ε ℓ γ H Hhi ξ C Q B Λ energy : ℝ}
    (hℓ : 0 < ℓ) (hH : 0 ≤ H) (hHhi : 2 * H ≤ Hhi) (hξ : 0 < ξ)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hC : 0 < C) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hΛ : 0 < Λ) (henergy : 0 < energy)
    (hn : (n : ℝ) ≤ C * Λ ^ Q)
    (hco : (∑ i, ‖co i‖ ^ 2) ≤ C * energy)
    (hfloor : ∀ i, Λ ^ (-B) * energy ≤ ‖co i‖ ^ 2)
    (hlogC : Real.log C ≤ ξ * ℓ) (hlogΛ : Real.log Λ ≤ Hhi * ℓ) :
    Nonempty (GreedyCoefficientClasses V X co Finset.univ ε ℓ γ H ξ
      (⌈(B * Hhi + ξ) / ξ⌉₊ + 1)
      (⌈((Q * Hhi + ξ) + 2 * (Hhi / 2)) / ξ⌉₊ + 1)) := by
  have hmass (i : Fin n) : 0 < ‖co i‖ ^ 2 :=
    (mul_pos (Real.rpow_pos_of_pos hΛ _) henergy).trans_le (hfloor i)
  have hupper (i : Fin n) : ‖co i‖ ^ 2 ≤ C * energy :=
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖co j‖) (Finset.mem_univ i)).trans hco
  have hlo (i : Fin n) : Real.log energy - (B * Hhi) * ℓ ≤ Real.log (‖co i‖ ^ 2) := by
    have hh := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hΛ _) henergy) (hfloor i)
    rw [Real.log_mul (Real.rpow_pos_of_pos hΛ _).ne' henergy.ne', Real.log_rpow hΛ] at hh
    have hbound := mul_le_mul_of_nonneg_left hlogΛ hB
    nlinarith only [hh, hbound]
  have hhi (i : Fin n) : Real.log (‖co i‖ ^ 2) ≤ Real.log energy + ξ * ℓ := by
    have hh := Real.log_le_log (hmass i) (hupper i)
    rw [Real.log_mul hC.ne' henergy.ne'] at hh
    linarith only [hh, hlogC]
  have hsize : Real.log ((Finset.univ : Finset (Fin n)).card : ℝ) / ℓ ≤ Q * Hhi + ξ := by
    simp only [Finset.card_univ, Fintype.card_fin]
    by_cases hn0 : n = 0
    · have hHhi0 : 0 ≤ Hhi := (by linarith : 0 ≤ 2 * H).trans hHhi
      simp only [hn0, Nat.cast_zero, Real.log_zero, zero_div]
      positivity
    · have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hh := Real.log_le_log hnr hn
      rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hΛ _).ne', Real.log_rpow hΛ] at hh
      have hbound := mul_le_mul_of_nonneg_left hlogΛ hQ
      apply (div_le_iff₀ hℓ).mpr
      nlinarith only [hh, hbound, hlogC]
  exact exists_greedy_coefficient_classes V X co Finset.univ hℓ hH (by linarith) hξ
    hγ hγ1 henergy (fun i _ => hmass i) (fun i _ => hlo i) (fun i _ => hhi i) hsize

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
