-- Adapted from this LOT tree, obligation o139, session x0595, commit 22292dad406ed6d44574a66f7d7ddb3edbafbd4c
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/TransferredTruncation.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceTail.TransferredFloor
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceTail.SubclassTruncation
import Submission.Lib.BR3PacketPreparation.FiberSubdivision

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

namespace PacketSystem

/-- The original physical floor and actual winning/energy comparisons
suffice for uniform candidate truncation. The subclass mass floor and
the entire numerical tail budget are derived internally. -/
theorem exists_uniform_transferred_subclass_truncation
    (B : ClassBounds) (hB : B.Valid) (Cenergy Cmass Q : ℝ) (degree : ℕ)
    (henergy : 0 ≤ Cenergy) (hmass : 0 ≤ Cmass) (hQ : 0 ≤ Q)
    {δ P : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ (Eoriginal Moriginal : ℝ) (q : ℕ) (F cand : Finset (Fin S.n)) (O : Fin S.m),
      (∑ i, ‖S.co i‖ ^ 2) ≤ Cenergy * Eoriginal →
      S.ε ^ P * Eoriginal ≤ Moriginal →
      Moriginal ≤ Cmass * (q : ℝ) ^ 2 * ‖S.pairing O (S.superpos F S.co)‖ ^ 2 →
      (q : ℝ) ≤ Q * ((S.n : ℝ) + 1) ^ degree → cand ⊆ F →
      (∀ i ∈ F, i ∉ cand → S.co i ≠ 0 →
        S.ε ^ (-δ) * S.ρ0 ≤ ‖S.Y O - S.X i - (S.c O - (1 / 2 : ℝ)) • S.V i‖ ∨
          B.R * (S.ρ0 + S.ρt) < ‖S.W O - S.V i‖) →
      ‖S.pairing O (S.superpos F S.co)‖ ^ 2 ≤
        4 * ‖S.pairing O (S.superpos cand S.co)‖ ^ 2 := by
  obtain ⟨εF, hεF, hfloor⟩ :=
    exists_transferred_floor_precision B hB Cenergy Cmass Q degree henergy hmass hQ P
  obtain ⟨εT, hεT, htrunc⟩ := exists_uniform_subclass_truncation B hB
    (A := P + 4 * (degree : ℝ) * B.Hhi + 1) hδ
  refine ⟨min εF εT, lt_min hεF hεT, ?_⟩
  intro S hS hsmall Eoriginal Moriginal q F cand O hE hphysical hM hq hsub hfar
  have hactual := hfloor S hS (hsmall.trans_le (min_le_left _ _))
    Eoriginal Moriginal q F O hE hphysical hM hq
  exact htrunc S hS (hsmall.trans_le (min_le_right _ _)) F cand O hsub hfar hactual

/-- The literal two numerical tags of `FiberSubdivision` need no supplied
population or logarithmic alphabet budget for the floor argument. A fixed
outer factor `q₀` permits the coefficient/mass tags chosen before the
winning subclass. Any subdivision base is allowed. -/
theorem exists_uniform_prepared_subclass_truncation
    (B : ClassBounds) (hB : B.Valid) (Cenergy Cmass : ℝ) (q₀ : ℕ)
    (henergy : 0 ≤ Cenergy) (hmass : 0 ≤ Cmass) {δ P : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ (Eoriginal Moriginal : ℝ) (base : ℕ) (whole F cand : Finset (Fin S.n)) (O : Fin S.m),
      (∑ i, ‖S.co i‖ ^ 2) ≤ Cenergy * Eoriginal →
      S.ε ^ P * Eoriginal ≤ Moriginal →
      Moriginal ≤ Cmass * (q₀ * (Nat.log base whole.card + 1) ^ 2 : ℕ) ^ (2 : ℕ) *
        ‖S.pairing O (S.superpos F S.co)‖ ^ 2 → cand ⊆ F →
      (∀ i ∈ F, i ∉ cand → S.co i ≠ 0 →
        S.ε ^ (-δ) * S.ρ0 ≤ ‖S.Y O - S.X i - (S.c O - (1 / 2 : ℝ)) • S.V i‖ ∨
          B.R * (S.ρ0 + S.ρt) < ‖S.W O - S.V i‖) →
      ‖S.pairing O (S.superpos F S.co)‖ ^ 2 ≤
        4 * ‖S.pairing O (S.superpos cand S.co)‖ ^ 2 := by
  obtain ⟨ε₀, hε₀, htrunc⟩ := exists_uniform_transferred_subclass_truncation
    B hB Cenergy Cmass (q₀ : ℝ) 2 henergy hmass (Nat.cast_nonneg _) (P := P) hδ
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hS hsmall Eoriginal Moriginal base whole F cand O hE hfloor hM hsub hfar
  have hlog : Nat.log base whole.card ≤ S.n :=
    (Nat.log_le_self _ _).trans (by simpa only [Fintype.card_fin] using Finset.card_le_univ whole)
  have hq : (q₀ * (Nat.log base whole.card + 1) ^ 2 : ℝ) ≤
      (q₀ : ℝ) * ((S.n : ℝ) + 1) ^ 2 := by
    have hh : (Nat.log base whole.card : ℝ) + 1 ≤ (S.n : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right hlog 1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) (Nat.cast_nonneg _)
  apply htrunc S hS hsmall Eoriginal Moriginal
    (q₀ * (Nat.log base whole.card + 1) ^ 2) F cand O hE hfloor
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hM
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hq
  · exact hsub
  · exact hfar

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
