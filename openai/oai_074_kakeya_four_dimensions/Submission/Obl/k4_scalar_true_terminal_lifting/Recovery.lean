import Submission.Obl.k4_scalar_true_terminal_lifting.Interface
import Submission.Obl.k4_scalar_true_atlas_terminal_lists.TerminalRecovery

namespace Submission.Obl.k4_scalar_true_terminal_lifting

open MeasureTheory Filter
open k4_scalar_linear_critical_extremizers.Split

/-- Uniform raw true terminal charts already give the literal chart cost: the
accepted terminal-recovery theorem supplies the observation lists. -/
theorem cost_of_raw_charts {p : Code} (hp : Exact p) {a : ℝ} (ha : 0 ≤ a)
    {B : ℕ} (hB : 1 ≤ B)
    (hraw : ∀ ε : ℝ, 0 < ε → ∃ᶠ k in Filter.atTop,
      k4_scalar_true_atlas_terminal_lists.RawChart p B (L p) (L p) (a + ε) ε true k) :
    Cost p a := by
  obtain ⟨B', hB', hrec⟩ := k4_scalar_true_atlas_terminal_lists.terminal_recovery p hp B hB
  refine ⟨ha, B', hB', ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hδε, _, hinstall⟩ := hrec ε hε
  apply ((hraw δ hδ).and_eventually hinstall).mono
  rintro k ⟨hrawk, hik⟩
  have hchart := hik (a + δ) hrawk
  exact k4_scalar_true_atlas_terminal_lists.Chart.mono
    ((by norm_num : (1 : ℝ) ≤ 2).trans (hp.1.1 k)) le_rfl
    (add_le_add le_rfl hδε) le_rfl hchart

/-- The remaining geometric composition statement, before installing terminal
observation lists. The chart-complexity exponent is fixed before the loss. -/
def RawLiftStatement : Prop :=
  ∀ (p q : Code) (r b h a : ℝ), Exact p → Exact q → 0 ≤ r → r < L p → r ≤ b →
    b ≤ L p → 0 ≤ h → L q = L p - r → Refinement p q r b h → Cost q a →
      ∃ B : ℕ, 1 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∃ᶠ k in Filter.atTop,
        k4_scalar_true_atlas_terminal_lists.RawChart p B (L p) (L p) (h + a + ε) ε true k

/-- Recovering lists completes the frozen lifting conclusion. -/
theorem lifting_of_raw_lifting (hraw : RawLiftStatement) : LiftStatement := by
  intro p q r b h a hp hq hr hrL hrb hb hh hL hR ha
  obtain ⟨B, hB, hcharts⟩ := hraw p q r b h a hp hq hr hrL hrb hb hh hL hR ha
  exact cost_of_raw_charts hp (add_nonneg hh ha.1) hB hcharts

theorem lifting_of_floor_and_raw (hfloor : BadWorldsSmall)
    (hraw : BadWorldsSmall → RawLiftStatement) : LiftStatement :=
  lifting_of_raw_lifting (hraw hfloor)

end Submission.Obl.k4_scalar_true_terminal_lifting
