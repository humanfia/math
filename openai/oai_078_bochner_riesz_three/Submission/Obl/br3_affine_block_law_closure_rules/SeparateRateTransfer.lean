import Submission.Obl.br3_affine_block_law_closure_rules.DistinctChains

-- Relocated by session x0840 for o211 from this tree's o134 repository, branch x0484
-- (commit 2f33578e), file Submission/Obl/br3_selected_critical_information_profile/SeparateRateTransfer.lean, written there by
-- session x0484 (its own provenance note follows). Only the namespace and imports changed.

/-!
# Distinct-clock rate transfer from block laws

Written by session x0484 for o134, from the supplied paper (Proposition 7.1,
distinct clocks) and Mathlib.

`separateRates_of_blockLaws`: if block laws with coordinate exponents
`x,y,w,z ∈ [0,1]` and parameter exponents `s, σ ∈ (0,1]` exist at arbitrarily
small precision with arbitrarily small loss, then the frozen projection
hypothesis gives `SeparateRates s x y w z` (accepted `BR3RateClosure`):
`x>0 ⇒ y ≥ min 1 (x+s)`, `w>0 ⇒ z ≥ min 1 (w+s)`, `x>0 ⇒ w ≥ x`, `y>0 ⇒ z ≥ y`.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset
open Submission.Lib.BR3RateModel Submission.Lib.BR3RateClosure

/-- The small-precision threshold making `8 ≤ ρ^(-κ)`. -/
theorem eight_le_rpow_neg {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ)
    (hsmall : ρ ≤ (1 / 8 : ℝ) ^ (1 / κ)) : 8 ≤ ρ ^ (-κ) := by
  have h1 : ρ ^ κ ≤ ((1 / 8 : ℝ) ^ (1 / κ)) ^ κ := Real.rpow_le_rpow hρ.le hsmall hκ.le
  rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hκ.ne', Real.rpow_one] at h1
  have h2 : 0 < ρ ^ κ := Real.rpow_pos_of_pos hρ κ
  rw [Real.rpow_neg hρ.le]
  calc (8 : ℝ) = (1 / 8)⁻¹ := by norm_num
    _ ≤ (ρ ^ κ)⁻¹ := inv_anti₀ h2 h1

/-- Block-law families give projection-test families for each chain. -/
theorem chainTest_family {rate : Fin 4 → ℝ} {s σ d sl tr : ℝ}
    (hfam : ∀ κ : ℝ, 0 < κ → ∀ ρ₁ : ℝ, 0 < ρ₁ →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₁ ∧ Nonempty (BlockLaw ρ κ rate s σ))
    (hchain : ∀ ρ κ κ' : ℝ, 0 < ρ → ρ < 1 → 0 ≤ κ → κ ≤ κ' →
      8 * ρ ^ (-(3 * κ)) ≤ ρ ^ (-κ') → BlockLaw ρ κ rate s σ →
      Nonempty (ChainTest ρ κ' d sl tr)) :
    ∀ κ' : ℝ, 0 < κ' → ∀ ρ₁ : ℝ, 0 < ρ₁ →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₁ ∧ Nonempty (ChainTest ρ κ' d sl tr) := by
  intro κ' hκ' ρ₁ hρ₁
  set κ := κ' / 4 with hκdef
  have hκ : 0 < κ := by rw [hκdef]; linarith
  have hthr : 0 < (1 / 8 : ℝ) ^ (1 / κ) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨ρ, hρ, hρlt, ⟨B⟩⟩ := hfam κ hκ (min ρ₁ (min (1 / 2) ((1 / 8 : ℝ) ^ (1 / κ))))
    (lt_min hρ₁ (lt_min (by norm_num) hthr))
  have hρ1 : ρ < 1 := by
    have := hρlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have h8 := eight_le_rpow_neg hρ hκ
    (hρlt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨ρ, hρ, hρlt.trans_le (min_le_left _ _), hchain ρ κ κ' hρ hρ1 hκ.le (by linarith) ?_ B⟩
  have e : ρ ^ (-κ') = ρ ^ (-κ) * ρ ^ (-(3 * κ)) := by
    rw [← Real.rpow_add hρ, hκdef]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hρ.le _)

/-- The chain alternative below saturation. -/
theorem chain_algebra {a b t : ℝ} (ha : 0 < a) (_ht : 0 < t)
    (h : min 1 (min (a + b) ((a + b + t) / 2)) ≤ b) : min 1 (a + t) ≤ b := by
  by_cases hb1 : 1 ≤ b
  · exact (min_le_left _ _).trans hb1
  · push Not at hb1
    rcases min_le_iff.mp h with h1 | h1
    · linarith
    · rcases min_le_iff.mp h1 with h2 | h2
      · linarith
      · exact (min_le_right _ _).trans (by linarith)

theorem le_of_chain {a b t : ℝ} (ha1 : a ≤ 1) (ht : 0 < t) (h : min 1 (a + t) ≤ b) : a ≤ b :=
  (le_min ha1 (by linarith)).trans h

/-- Distinct-clock rate transfer: block-law families with vanishing losses give
the four chain rules. -/
theorem separateRates_of_blockLaws (H : ProjectionHypothesis) {rate : Fin 4 → ℝ} {s σ : ℝ}
    (hrate : ∀ j, 0 ≤ rate j ∧ rate j ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hfam : ∀ κ : ℝ, 0 < κ → ∀ ρ₁ : ℝ, 0 < ρ₁ →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₁ ∧ Nonempty (BlockLaw ρ κ rate s σ)) :
    SeparateRates s (rate 0) (rate 1) (rate 2) (rate 3) := by
  have h0 := hrate 0
  have h1 := hrate 1
  have h2 := hrate 2
  have h3 := hrate 3
  -- the four projection-test families
  have Fxy := chainTest_family hfam (d := rate 0 + rate 1) (sl := s) (tr := rate 1)
    (fun ρ κ κ' hρ hρ1 hκ0 hκ hc B => B.chainTest_xy hρ hρ1 hκ0 hκ hc h0 h1)
  have Fxw := chainTest_family hfam (d := rate 0 + rate 2) (sl := σ) (tr := rate 2)
    (fun ρ κ κ' hρ hρ1 hκ0 hκ hc B => B.chainTest_xw hρ hρ1 hκ0 hκ hc h0 h2)
  have Fwz := chainTest_family hfam (d := rate 2 + rate 3) (sl := s) (tr := rate 3)
    (fun ρ κ κ' hρ hρ1 hκ0 hκ hc B => B.chainTest_wz hρ hρ1 hκ0 hκ hc h2 h3)
  have Fyz := chainTest_family hfam (d := rate 1 + rate 3) (sl := σ) (tr := rate 3)
    (fun ρ κ κ' hρ hρ1 hκ0 hκ hc B => B.chainTest_yz hρ hρ1 hκ0 hκ hc h1 h3)
  refine ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, ?_, ?_, ?_, ?_⟩
  · intro hx
    exact chain_algebra hx hs
      (ChainTest.rate_ge H (by linarith) (by linarith) hs hs1 Fxy)
  · intro hw
    exact chain_algebra hw hs
      (ChainTest.rate_ge H (by linarith) (by linarith) hs hs1 Fwz)
  · intro hx
    exact le_of_chain h0.2 hσ (chain_algebra hx hσ
      (ChainTest.rate_ge H (by linarith) (by linarith) hσ hσ1 Fxw))
  · intro hy
    exact le_of_chain h1.2 hσ (chain_algebra hy hσ
      (ChainTest.rate_ge H (by linarith) (by linarith) hσ hσ1 Fyz))

end Submission.Obl.br3_affine_block_law_closure_rules
