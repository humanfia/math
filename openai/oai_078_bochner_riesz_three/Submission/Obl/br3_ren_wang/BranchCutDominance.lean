import Submission.Obl.br3_ren_wang.BranchProfileCosts
import Submission.Lib.BR3ChartChainCuts

/-!
The classical and endpoint one-cut costs are lower bounds for EVERY
actual two-cut cost supplied by the accepted full central chain. Thus
the additional scalar branches require no replacement of selected cuts.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ProfileFunctional

/-- The first cut realizes the classical lower branch. -/
theorem classicalWindowCost_le_full_cutCost
    {h : ℝ → ℝ} {α γ a b p q : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hqb : q ≤ b) :
    classicalWindowCost h α a b p ≤
      Submission.Lib.BR3ChartChainCuts.cutCost α γ (q - p)
        (h p - h a) (h q - h a) (b - q) := by
  have hbranch : (h p - h a) + α * (q - p) + (b - q) ≤
      Submission.Lib.BR3ChartChainCuts.cutCost α γ (q - p)
        (h p - h a) (h q - h a) (b - q) := by
    unfold Submission.Lib.BR3ChartChainCuts.cutCost
    rw [if_neg hα.ne']
    exact add_le_add (le_max_left _ _) le_rfl
  have hh := mul_nonneg (sub_nonneg.mpr hα1) (sub_nonneg.mpr hqb)
  unfold classicalWindowCost
  nlinarith only [hbranch, hh]

/-- The second cut realizes the endpoint lower branch. -/
theorem endpointWindowCost_le_full_cutCost
    {h : ℝ → ℝ} {α γ a b p q : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hap : a ≤ p) :
    endpointWindowCost h α a b q ≤
      Submission.Lib.BR3ChartChainCuts.cutCost α γ (q - p)
        (h p - h a) (h q - h a) (b - q) := by
  have hbranch : (h q - h a) + (α - 1) * (q - p) + (b - q) ≤
      Submission.Lib.BR3ChartChainCuts.cutCost α γ (q - p)
        (h p - h a) (h q - h a) (b - q) := by
    unfold Submission.Lib.BR3ChartChainCuts.cutCost
    rw [if_neg hα.ne']
    exact add_le_add ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) le_rfl
  have hh := mul_nonneg (sub_nonneg.mpr hα1) (sub_nonneg.mpr hap)
  unfold endpointWindowCost
  nlinarith only [hbranch, hh]

end Submission.Obl.br3_ren_wang.ProfileFunctional
