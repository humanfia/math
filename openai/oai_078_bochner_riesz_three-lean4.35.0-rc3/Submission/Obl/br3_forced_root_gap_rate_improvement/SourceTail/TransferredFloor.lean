-- Adapted from this LOT tree, obligation o139, session x0595, commit 22292dad406ed6d44574a66f7d7ddb3edbafbd4c
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/TransferredFloor.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceTail.SourcePrecision
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PacketCoherence

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

namespace PacketSystem

/-- A polynomial-size numerical winner retains a polynomial physical
floor relative to the ENTIRE localized coefficient energy. The only
comparisons supplied are the actual original output floor, the localized
input energy estimate, and the winning mass comparison. -/
theorem exists_transferred_floor_precision (B : ClassBounds) (hB : B.Valid)
    (Cenergy Cmass Q : ℝ) (degree : ℕ)
    (henergy : 0 ≤ Cenergy) (hmass : 0 ≤ Cmass) (hQ : 0 ≤ Q) (P : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ (Eoriginal Moriginal : ℝ) (q : ℕ) (F : Finset (Fin S.n)) (O : Fin S.m),
      (∑ i, ‖S.co i‖ ^ 2) ≤ Cenergy * Eoriginal →
      S.ε ^ P * Eoriginal ≤ Moriginal →
      Moriginal ≤ Cmass * (q : ℝ) ^ 2 * ‖S.pairing O (S.superpos F S.co)‖ ^ 2 →
      (q : ℝ) ≤ Q * ((S.n : ℝ) + 1) ^ degree →
      S.ε ^ (P + 4 * (degree : ℝ) * B.Hhi + 1) * (∑ i, ‖S.co i‖ ^ 2) ≤
        ‖S.pairing O (S.superpos F S.co)‖ ^ 2 := by
  let K₀ := (B.J : ℝ) * (10 * B.R) ^ 4 + 1
  let C := Cenergy * Cmass * (Q * K₀ ^ degree) ^ 2
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨1 / (C + 1), by positivity, ?_⟩
  intro S hS hsmall Eoriginal Moriginal q F O hE hfloor hM hq
  have he := hS.1
  have he1 := hS.2.1.le
  have hH : 0 ≤ B.Hhi := by linarith [hB.2.1, hB.2.2.1, hB.2.2.2.1]
  have hone : 1 ≤ S.ε ^ (-2 * B.Hhi) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he1 (by linarith)
  have hn : (S.n : ℝ) + 1 ≤ K₀ * S.ε ^ (-2 * B.Hhi) := by
    have hh := card_source_polynomial hB hS
    dsimp only [K₀]
    nlinarith only [hh, hone]
  have hq' : (q : ℝ) ≤ (Q * K₀ ^ degree) * S.ε ^ (-2 * (degree : ℝ) * B.Hhi) := by
    calc
      _ ≤ Q * ((S.n : ℝ) + 1) ^ degree := hq
      _ ≤ Q * (K₀ * S.ε ^ (-2 * B.Hhi)) ^ degree :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) hQ
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (S.ε ^ (-2 * B.Hhi)) degree,
          ← Real.rpow_mul he.le]
        have hh : (-2 * B.Hhi) * (degree : ℝ) = -2 * (degree : ℝ) * B.Hhi := by ring
        rw [hh]
        ring
  have hq2 : (q : ℝ) ^ 2 ≤
      (Q * K₀ ^ degree) ^ 2 * S.ε ^ (-4 * (degree : ℝ) * B.Hhi) := by
    calc
      _ ≤ ((Q * K₀ ^ degree) * S.ε ^ (-2 * (degree : ℝ) * B.Hhi)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq' _
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (S.ε ^ (-2 * (degree : ℝ) * B.Hhi)) 2,
          ← Real.rpow_mul he.le]
        have hh : (-2 * (degree : ℝ) * B.Hhi) * (2 : ℕ) =
            -4 * (degree : ℝ) * B.Hhi := by norm_num; ring
        rw [hh]
  have hinput : S.ε ^ P * (∑ i, ‖S.co i‖ ^ 2) ≤
      C * S.ε ^ (-4 * (degree : ℝ) * B.Hhi) *
        ‖S.pairing O (S.superpos F S.co)‖ ^ 2 := by
    calc
      _ ≤ S.ε ^ P * (Cenergy * Eoriginal) :=
        mul_le_mul_of_nonneg_left hE (Real.rpow_pos_of_pos he _).le
      _ = Cenergy * (S.ε ^ P * Eoriginal) := by ring
      _ ≤ Cenergy * Moriginal := mul_le_mul_of_nonneg_left hfloor henergy
      _ ≤ Cenergy * (Cmass * (q : ℝ) ^ 2 *
          ‖S.pairing O (S.superpos F S.co)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hM henergy
      _ ≤ Cenergy * (Cmass * ((Q * K₀ ^ degree) ^ 2 *
          S.ε ^ (-4 * (degree : ℝ) * B.Hhi)) *
          ‖S.pairing O (S.superpos F S.co)‖ ^ 2) := by
        gcongr
      _ = _ := by dsimp only [C]; ring
  have hcancel : S.ε ^ (4 * (degree : ℝ) * B.Hhi + 1) *
      S.ε ^ (-4 * (degree : ℝ) * B.Hhi) = S.ε := by
    rw [← Real.rpow_add he,
      show (4 * (degree : ℝ) * B.Hhi + 1) + (-4 * (degree : ℝ) * B.Hhi) = 1 by ring,
      Real.rpow_one]
  have hCε : C * S.ε ≤ 1 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hsmall
    nlinarith only [hh, he, hC]
  calc
    _ = S.ε ^ (4 * (degree : ℝ) * B.Hhi + 1) *
        (S.ε ^ P * (∑ i, ‖S.co i‖ ^ 2)) := by
      rw [← mul_assoc, ← Real.rpow_add he]
      congr 1
      ring
    _ ≤ S.ε ^ (4 * (degree : ℝ) * B.Hhi + 1) *
        (C * S.ε ^ (-4 * (degree : ℝ) * B.Hhi) *
          ‖S.pairing O (S.superpos F S.co)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hinput (Real.rpow_pos_of_pos he _).le
    _ = (C * S.ε) * ‖S.pairing O (S.superpos F S.co)‖ ^ 2 := by
      calc
        _ = C * (S.ε ^ (4 * (degree : ℝ) * B.Hhi + 1) *
          S.ε ^ (-4 * (degree : ℝ) * B.Hhi)) *
          ‖S.pairing O (S.superpos F S.co)‖ ^ 2 := by ring
        _ = _ := by rw [hcancel]
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hCε
        (sq_nonneg ‖S.pairing O (S.superpos F S.co)‖)

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
