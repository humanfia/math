/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/BoundaryReduction.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.AllowanceReduction

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

/-- The strict lower-dimensional interior of the original transfer problem.
The two global input families still have their original closed domains. -/
def InteriorStatement : Prop :=
  EpsilonFamily → EndpointFamily →
    (∃ K₀ : ℝ, 1 ≤ K₀ ∧ Submission.Lib.BR3HighLow.HighLow K₀) →
    ∀ κ γ : ℝ, 0 < κ → 0 < γ → RateWindow κ γ → ControlledGainWindow κ γ →
    ∀ s d θ : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ < d → d < 2 - s →
      γ < (d - s) / 2 → γ ≤ s / 2 → 0 < θ → WindowTransfer s d θ γ

/-- The exact lower boundary of the original problem, with the same actual
configurations, excess, and both paired-window caps. -/
def BoundaryStatement : Prop :=
  EpsilonFamily → EndpointFamily →
    (∃ K₀ : ℝ, 1 ≤ K₀ ∧ Submission.Lib.BR3HighLow.HighLow K₀) →
    ∀ κ γ : ℝ, 0 < κ → 0 < γ → RateWindow κ γ → ControlledGainWindow κ γ →
    ∀ s θ : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ < 2 - s →
      γ < κ / 2 → 0 < θ → WindowTransfer s (s + κ) θ γ

/-- The strict interior and the exact boundary are exhaustive. In the
boundary case the original restriction `gamma <= s/2` is automatic. -/
theorem namedStatement_of_interior_and_boundary
    (hi : InteriorStatement) (hb : BoundaryStatement) : NamedStatement := by
  intro hε hend hHL κ γ hκ hγ hR hB s d θ hs hs1 hsd hd hgap hγs hθ
  rcases lt_or_eq_of_le hsd with hsd' | hsd'
  · exact hi hε hend hHL κ γ hκ hγ hR hB s d θ hs hs1 hsd' hd hgap hγs hθ
  · subst d
    exact hb hε hend hHL κ γ hκ hγ hR hB s θ hs hs1 hd (by linarith) hθ

/-- The reduction preserves the entire original frozen statement. -/
theorem mainStatement_of_interior_and_boundary
    (hi : InteriorStatement) (hb : BoundaryStatement) : MainStatement :=
  mainStatement_of_named (namedStatement_of_interior_and_boundary hi hb)

theorem interiorStatement_of_named (h : NamedStatement) : InteriorStatement := by
  intro hε hend hHL κ γ hκ hγ hR hB s d θ hs hs1 hsd hd hgap hγs hθ
  exact h hε hend hHL κ γ hκ hγ hR hB s d θ hs hs1 hsd.le hd hgap hγs hθ

theorem boundaryStatement_of_named (h : NamedStatement) : BoundaryStatement := by
  intro hε hend hHL κ γ hκ hγ hR hB s θ hs hs1 hd hgap hθ
  exact h hε hend hHL κ γ hκ hγ hR hB s (s + κ) θ hs hs1 le_rfl hd
    (by linarith) (by linarith) hθ

theorem namedStatement_iff_interior_and_boundary :
    NamedStatement ↔ InteriorStatement ∧ BoundaryStatement :=
  ⟨fun h => ⟨interiorStatement_of_named h, boundaryStatement_of_named h⟩,
    fun h => namedStatement_of_interior_and_boundary h.1 h.2⟩

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
