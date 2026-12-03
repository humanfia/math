-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Scalar/Shapes.lean; prior attribution follows.
-- Fine S1 cost weakened to its raw central branch by o005/x0093, 2026-10-21.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Scalar/Shapes.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Scalar.ChainCuts
import Submission.Obl.br3_ren_wang.Narrow.Menu.CompleteProfileMenu

/-!
# Two scheme shapes with full cut costs, and the menu branches inside them

Own code of session x0827 (o209). The six branches of o005/x0114's complete exact profile menu
(ported in `Menu/`) fit into two shapes whose windows use the FULL accepted `cutCost`:

* `S1Gain`: a soft (central) head `[0, a]` at `s`, then a tube `(a, c)` with `c > 0`. The inner
  windows use full `cutCost` at `α`, the chart full `cutCost` at `β`.
* `S2Gain`: soft `[0, a₁]` at `s`, a middle window `[a₁, a₂]` with full `cutCost` at `α`, and soft
  `[a₂, 1]` at `s`.
* The controlled B branch is kept as it is (`Menu.ProfileFunctional.ControlledPointWindowGain`).

Each branch cost is a branch of `cutCost` at matching cuts. The central branch is `windowCost`,
branch 1 dominates `classicalWindowCost`, and branch 4 dominates `endpointWindowCost`. Hence
each menu branch implies one of the shapes. The terminal rescaling of the menu is handled
separately in `Scalar.Terminal`.
-/

namespace Submission.Obl.br3_ren_wang.Narrow.Scalar

open Submission.Lib.BR3ChartChainCuts (cutCost cutCost_mono)

/-! ## Branches of `cutCost` -/

theorem branch1_le_cutCost {p γ L A B tail : ℝ} (hp : 0 < p) :
    A + p * L + tail ≤ cutCost p γ L A B tail := by
  unfold cutCost
  simp only [hp.ne', ite_false]
  have := le_max_left (A + p * L)
    (max ((A + B) / 2) (max ((A + B + p * L) / 2 - γ * L) (B + (p - 1) * L)))
  linarith

theorem branch4_le_cutCost {p γ L A B tail : ℝ} (hp : 0 < p) :
    B + (p - 1) * L + tail ≤ cutCost p γ L A B tail := by
  unfold cutCost
  simp only [hp.ne', ite_false]
  have : B + (p - 1) * L ≤
      max (A + p * L) (max ((A + B) / 2) (max ((A + B + p * L) / 2 - γ * L)
        (B + (p - 1) * L))) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  linarith

/-! ## The two shapes -/

/-- The full inherited floor at chart level `u`, with inner cut pair `(p, q)` relative to `a`. -/
noncomputable def innerFull (h : ℝ → ℝ) (α γ a c u p q : ℝ) : ℝ :=
  h (a + u) - h a +
    cutCost α γ (q - p) (h (a + p) - h (a + u)) (h (a + q) - h (a + u)) (u + c - q)

/-- The genuine raw central outer cost; coarse windows retain all branches. -/
noncomputable def tubeOuterCost (β γ L A B T : ℝ) : ℝ :=
  (A + B) / 2 + (β / 2 - γ) * L + T

theorem tubeOuterCost_smul {c : ℝ} (_hc : 0 < c) (β γ L A B T : ℝ) :
    tubeOuterCost β γ (c * L) (c * A) (c * B) (c * T) =
      c * tubeOuterCost β γ L A B T := by
  unfold tubeOuterCost
  ring

/-- The S1 cost: a soft head, full coarse windows, and raw central fine cost. -/
noncomputable def s1Cost (h : ℝ → ℝ) (s γ α β a c oP oQ u v p q r z : ℝ) : ℝ :=
  windowCost h (s / 2 - γ) 0 a oP oQ +
    tubeOuterCost β γ (v - u) (innerFull h α γ a c u p q) (innerFull h α γ a c v r z) (1 - a - c - v)

/-- Shape S1: a soft head and a full tube with a positive coarse length. -/
def S1Gain (h g : ℝ → ℝ) (s d γ : ℝ) : Prop :=
  ∃ a c α β e : ℝ, 0 ≤ a ∧ 0 < c ∧ a + c < 1 ∧ 0 < α ∧ α ≤ 1 ∧ 0 < β ∧ β ≤ 1 ∧ 0 < e ∧
    (∀ t, 0 ≤ t → t ≤ c → α * t ≤ g t) ∧
    (∀ t, 0 ≤ t → t ≤ 1 - a - c → β * t ≤ g (c + t) - g c) ∧
    ∀ oP oQ u v p q r z : ℝ, CutsIn a c oP oQ u v p q r z →
      (d + s) / 2 - γ + e ≤ s1Cost h s γ α β a c oP oQ u v p q r z

/-- The S2 cost: soft, full middle, soft. -/
noncomputable def s2Cost (h : ℝ → ℝ) (s γ α a₁ a₂ oP oQ p q u v : ℝ) : ℝ :=
  windowCost h (s / 2 - γ) 0 a₁ oP oQ +
    cutCost α γ (q - p) (h p - h a₁) (h q - h a₁) (a₂ - q) +
    windowCost h (s / 2 - γ) a₂ 1 u v

/-- The S2 cut ranges. -/
def Cuts2In (a₁ a₂ oP oQ p q u v : ℝ) : Prop :=
  0 ≤ oP ∧ oP ≤ oQ ∧ oQ ≤ a₁ ∧ a₁ ≤ p ∧ p ≤ q ∧ q ≤ a₂ ∧ a₂ ≤ u ∧ u ≤ v ∧ v ≤ 1

/-- Shape S2: soft, full middle at `α` certified on its own length, soft. -/
def S2Gain (h g : ℝ → ℝ) (s d γ : ℝ) : Prop :=
  ∃ a₁ a₂ α e : ℝ, 0 ≤ a₁ ∧ a₁ < a₂ ∧ a₂ ≤ 1 ∧ 0 < α ∧ α ≤ 1 ∧ 0 < e ∧
    (∀ t, 0 ≤ t → t ≤ a₂ - a₁ → α * t ≤ g t) ∧
    ∀ oP oQ p q u v : ℝ, Cuts2In a₁ a₂ oP oQ p q u v →
      (d + s) / 2 - γ + e ≤ s2Cost h s γ α a₁ a₂ oP oQ p q u v

end Submission.Obl.br3_ren_wang.Narrow.Scalar
