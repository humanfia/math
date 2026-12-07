/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MainInterface.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.FrozenConclusion
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.ModelBridge
import Submission.Lib.BR3HighLow

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

/-- The uniform epsilon input in the frozen statement. -/
def EpsilonFamily : Prop :=
  ∀ k : ℝ, 0 < k → ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
    k ≤ s → s ≤ 1 - k → s + k ≤ d → d ≤ 2 - s → MI.RFrozen s d (s + e)

/-- The critical endpoint input in the frozen statement. -/
def EndpointFamily : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 → MI.RFrozen s (2 - s) 1

/-- The assumed incidence rates on the original parameter window. -/
def RateWindow (κ γ : ℝ) : Prop :=
  ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
    MI.RFrozen s d ((d + s) / 2 - γ)

/-- The pointwise controlled-point gains on the strict core. -/
def ControlledGainWindow (κ γ : ℝ) : Prop :=
  ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
    γ < (d - s) / 2 → γ ≤ s / 2 →
      ∃ e : ℝ, 0 < e ∧ B s d ((d + s) / 2 - γ + e)

/-- The beta-reduced frozen statement, with the original curried hypotheses. -/
def MainStatement : Prop :=
  EpsilonFamily → EndpointFamily →
    (∃ K₀ : ℝ, 1 ≤ K₀ ∧ Submission.Lib.BR3HighLow.HighLow K₀) →
    ∀ κ γ : ℝ, 0 < κ → 0 < γ → RateWindow κ γ →
      (∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
        γ < (d - s) / 2 → γ ≤ s / 2 →
          ∃ e : ℝ, 0 < e ∧ MI.BFrozen s d ((d + s) / 2 - γ + e)) →
    ∀ s d θ : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
      γ < (d - s) / 2 → γ ≤ s / 2 → 0 < θ → RawWindowTransfer s d θ γ

/-- A shared assembly interface for the geometric argument. Its only
changes from the frozen statement bundle the profile hypotheses. -/
def NamedStatement : Prop :=
  EpsilonFamily → EndpointFamily →
    (∃ K₀ : ℝ, 1 ≤ K₀ ∧ Submission.Lib.BR3HighLow.HighLow K₀) →
    ∀ κ γ : ℝ, 0 < κ → 0 < γ → RateWindow κ γ → ControlledGainWindow κ γ →
    ∀ s d θ : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
      γ < (d - s) / 2 → γ ≤ s / 2 → 0 < θ → WindowTransfer s d θ γ

/-- The shared named interface suffices for the unchanged frozen theorem.
In particular this preserves every quantifier before the block length. -/
theorem mainStatement_of_named (h : NamedStatement) : MainStatement := by
  intro hepsilon hendpoint hHL κ γ hκ hγ hR hB s d θ hs hs1 hsd hd hgap hγs hθ
  apply windowTransfer_iff_raw.mp
  apply h hepsilon hendpoint hHL κ γ hκ hγ hR ?_ s d θ hs hs1 hsd hd hgap hγs hθ
  intro s' d' hs' hs1' hsd' hd' hgap' hγs'
  obtain ⟨e, he, hbound⟩ := hB s' d' hs' hs1' hsd' hd' hgap' hγs'
  exact ⟨e, he, MI.b_of_bfrozen hbound⟩

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
