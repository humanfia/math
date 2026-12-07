import Mathlib
import Submission.Helpers

open Cardinal

namespace Submission

theorem morley_categoricity_theorem (L : FirstOrder.Language.{0, 0}) (hL : L.card ≤ ℵ₀)
    (T : L.Theory) (hT : T.IsComplete)
    (hInf : ∀ M : FirstOrder.Language.Theory.ModelType.{0, 0, 0} T, Infinite M)
    {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) (hcat : κ.Categorical T)
    {μ : Cardinal.{0}} (hμ : ℵ₀ < μ) :
    μ.Categorical T := by
  have hSat : T.IsSatisfiable := hT.1
  have hω := ModelTheory.categorical_omegaStable hL hInf hκ hcat
  have hnoPair := ModelTheory.Vaughtian.categorical_noVaughtianPair
    hω hL hSat hInf hκ hcat
  exact ModelTheory.BaldwinLachlan.omegaStable_noVaughtianPair_categorical
    hL hT hInf hω hnoPair hμ

end Submission
