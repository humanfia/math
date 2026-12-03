/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/AllowanceReduction.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MainInterface

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

open Submission.Lib.BR3Incidence (Plane)
open scoped Classical

/-- The exact input survives increasing its tolerance and cap allowance.
The new excess witness is supplied explicitly, rather than inferred from a cap. -/
theorem UncappedInput.weaken {ρ τ τ' η η' s d θ θ' : ℝ} {n N : ℕ}
    {q : ℕ → Plane → Fin 2 → ℤ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (h : UncappedInput ρ τ η s d θ n q N P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hτ : τ ≤ τ') (hη : η ≤ η')
    (hexcess : ∃ k : ℕ, k ≤ n ∧
      ρ ^ (-θ') * ((2 : ℝ) ^ (N * k)) ^ d < ((P.image (q k)).card : ℝ)) :
    UncappedInput ρ τ' η' s d θ' n q N P m T := by
  obtain ⟨hcfg, hP, hm, hregP, hregT, _, hupper, hlower⟩ := h
  refine ⟨MI.cfrozen_of_cfg ((MI.cfg_of_cfrozen hcfg).shift_dimensions hρ hη
    (by linarith) (by linarith)), ?_, ?_, hregP, hregT, hexcess, ?_, ?_⟩
  · exact hP.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith))
  · exact hm.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith))
  · intro a b hab hbn x hx
    refine (hupper a b hab hbn x hx).trans ?_
    have hp : ρ ^ (-τ) ≤ ρ ^ (-τ') :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
    gcongr
  · intro a b hab hbn x hx
    refine (hlower a b hab hbn x hx).trans ?_
    have hp : ρ ^ (-τ) ≤ ρ ^ (-τ') :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
    gcongr

private theorem lower_output {ρ t e e' c c' : ℝ} (m : ℕ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hc : 0 ≤ c)
    (hcc : c' ≤ c) (he : e' ≤ e) :
    c' * ρ ^ (-(t + e')) * m ≤ c * ρ ^ (-(t + e)) * m := by
  have hp : ρ ^ (-(t + e')) ≤ ρ ^ (-(t + e)) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hcc hp (Real.rpow_nonneg hρ.le _) hc) (Nat.cast_nonneg _)

/-- A larger excess threshold restricts the configurations, so a transfer
proved at a smaller threshold remains applicable. -/
theorem WindowTransfer.mono_theta {s d θ θ' γ : ℝ}
    (h : WindowTransfer s d θ γ) (hθ : θ ≤ θ') : WindowTransfer s d θ' γ := by
  obtain ⟨τ, e, η, hτ, hτcap, he, hη, hbound⟩ := h
  refine ⟨τ, e, η, hτ, hτcap.trans ?_, he, hη, ?_⟩
  · exact div_le_div_of_nonneg_right (min_le_min hθ le_rfl) (by norm_num)
  · intro N hN
    obtain ⟨D, c, hD, hc, hboundN⟩ := hbound N hN
    refine ⟨D, c, hD, hc, ?_⟩
    intro ρ hρ hρD hρ1 n hscale hprev q hq P m T hinput
    have hwitness : ∃ k : ℕ, k ≤ n ∧
        ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ d < ((P.image (q k)).card : ℝ) := by
      obtain ⟨k, hk, hlarge⟩ := hinput.2.2.2.2.2.1
      refine ⟨k, hk, lt_of_le_of_lt ?_ hlarge⟩
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (neg_le_neg hθ))
        (Real.rpow_nonneg (by positivity) _)
    exact hboundN ρ hρ hρD hρ1 n hscale hprev q hq P m T
      (hinput.weaken hρ hρ1.le le_rfl le_rfl hwitness)

/-- It suffices to handle point excess at one allowance for which B is
available. Configurations below that allowance are covered directly by B.
The resulting tolerance, gain and cap allowance still precede N. -/
theorem windowTransfer_of_allowance_excess {s d γ ψ ηB eB θ : ℝ}
    (hγ : 0 < γ) (hθ : 0 < θ) (hηB : 0 < ηB) (heB : 0 < eB)
    (hB : ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
      BAt s d ((d + s) / 2 - γ + eB) ψ ηB N D c)
    (hexcess : WindowTransfer s d ψ γ) : WindowTransfer s d θ γ := by
  obtain ⟨τ₀, e₀, η₀, hτ₀, _, he₀, hη₀, htransfer⟩ := hexcess
  let τ := min τ₀ (min θ γ / 100)
  let η := min η₀ ηB
  let e := min e₀ eB
  have hτ : 0 < τ := lt_min hτ₀ (div_pos (lt_min hθ hγ) (by norm_num))
  have hη : 0 < η := lt_min hη₀ hηB
  have he : 0 < e := lt_min he₀ heB
  refine ⟨τ, e, η, hτ, min_le_right _ _, he, hη, ?_⟩
  intro N hN
  obtain ⟨D₀, c₀, hD₀, hc₀, hbound₀⟩ := htransfer N hN
  obtain ⟨DB, cB, hDB, hcB, hboundB⟩ := hB N hN
  refine ⟨min D₀ DB, min c₀ cB, lt_min hD₀ hDB, lt_min hc₀ hcB, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev q hq P m T hinput
  by_cases hprefix : ∀ k : ℕ, k ≤ n → ((P.image (q k)).card : ℝ) ≤
      ρ ^ (-ψ) * ((2 : ℝ) ^ (N * k)) ^ d
  · have hinputB := hinput.weaken hρ hρ1.le le_rfl (min_le_right η₀ ηB)
      hinput.2.2.2.2.2.1
    obtain ⟨hcfg, hP, hm, hregP, hregT, _, _, _⟩ := hinputB
    have hbound := hboundB ρ hρ (hρD.trans_le (min_le_right _ _)) hρ1
      n hscale hprev q hq P m T
      ⟨MI.cfg_of_cfrozen hcfg, hP, hm, hregP, hregT, hprefix⟩
    exact (lower_output m hρ hρ1.le hcB.le (min_le_right _ _) (min_le_right _ _)).trans
      hbound
  · have hwitness : ∃ k : ℕ, k ≤ n ∧
        ρ ^ (-ψ) * ((2 : ℝ) ^ (N * k)) ^ d < ((P.image (q k)).card : ℝ) := by
      push Not at hprefix
      exact hprefix
    have hinput₀ := hinput.weaken hρ hρ1.le (min_le_left _ _) (min_le_left _ _) hwitness
    have hbound := hbound₀ ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1
      n hscale hprev q hq P m T hinput₀
    exact (lower_output m hρ hρ1.le hc₀.le (min_le_left _ _) (min_le_left _ _)).trans
      hbound

/-- With a positive B gain, transfer at arbitrarily small chosen positive
excess thresholds suffices for the full arbitrary-threshold conclusion. -/
theorem windowTransfer_of_B_and_small_excess {s d γ eB θ : ℝ}
    (hγ : 0 < γ) (hθ : 0 < θ) (heB : 0 < eB)
    (hB : B s d ((d + s) / 2 - γ + eB))
    (hsmall : ∀ a : ℝ, 0 < a → ∃ ψ : ℝ, 0 < ψ ∧ ψ ≤ a ∧
      WindowTransfer s d ψ γ) : WindowTransfer s d θ γ := by
  obtain ⟨ψB, ηB, hψB, hηB, hboundB⟩ := hB
  obtain ⟨ψ, _, hψ, htransfer⟩ := hsmall ψB hψB
  exact windowTransfer_of_allowance_excess hγ hθ hηB heB hboundB
    (htransfer.mono_theta hψ)

/-- An alternative assembly target: the geometric argument may choose a
positive excess threshold below each prescribed bound. -/
def ChosenExcessStatement : Prop :=
  EpsilonFamily → EndpointFamily →
    (∃ K₀ : ℝ, 1 ≤ K₀ ∧ Submission.Lib.BR3HighLow.HighLow K₀) →
    ∀ κ γ : ℝ, 0 < κ → 0 < γ → RateWindow κ γ → ControlledGainWindow κ γ →
    ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
      γ < (d - s) / 2 → γ ≤ s / 2 →
    ∀ a : ℝ, 0 < a → ∃ θ : ℝ, 0 < θ ∧ θ ≤ a ∧ WindowTransfer s d θ γ

/-- Chosen sufficiently small excess thresholds imply the exact shared
assembly target, because the complementary profiles are covered by B. -/
theorem namedStatement_of_chosen_excess (h : ChosenExcessStatement) : NamedStatement := by
  intro hε hend hHL κ γ hκ hγ hR hB s d θ hs hs1 hsd hd hgap hγs hθ
  obtain ⟨eB, heB, hboundB⟩ := hB s d hs hs1 hsd hd hgap hγs
  exact windowTransfer_of_B_and_small_excess hγ hθ heB hboundB
    (h hε hend hHL κ γ hκ hγ hR hB s d hs hs1 hsd hd hgap hγs)

/-- This reduction returns the full frozen conclusion, with no change to
its inputs or quantifier order. -/
theorem mainStatement_of_chosen_excess (h : ChosenExcessStatement) : MainStatement :=
  mainStatement_of_named (namedStatement_of_chosen_excess h)

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
