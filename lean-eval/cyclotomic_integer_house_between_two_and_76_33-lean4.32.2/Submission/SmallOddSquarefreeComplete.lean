import Submission.ConductorLargeOrbit
import Submission.SmallOddSquarefreeStep
import Submission.SmallSevenStep

namespace Submission.SmallOddSquarefreeComplete

open NumberField

universe u

theorem small_odd_squarefree_step
    {K : Type u} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K] :
    ConductorLargeOrbit.SmallOddSquarefreeStep (K := K) := by
  unfold ConductorLargeOrbit.SmallOddSquarefreeStep
  intro p m _ _ _ _ hpodd hp_ne_three hp_lt hpm hlower hsquarefree
    β f hβ hβ_int _hβ_ne hβ_real hβ_bounds ι hM
    g a b c hg ha hag hb hbg hba hc hcg hca hcb
  have hpprime : p.Prime := Fact.out
  have hp_two : 2 ≤ p := hpprime.two_le
  have hp_cases : p = 5 ∨ p = 7 := by
    have hp_ne_nine : p ≠ 9 := by
      intro hp
      subst p
      norm_num at hpprime
    obtain ⟨k, hk⟩ := hpodd
    omega
  rcases hp_cases with rfl | rfl
  · exact SmallOddSquarefreeStep.five_step
      m hpm hlower hsquarefree f hβ hβ_int hβ_real hβ_bounds ι hM
        g a b c hg ha hag hb hbg hba hc hcg hca hcb
  · exact SmallSevenStep.seven_step
      m hpm f hβ hβ_int _hβ_ne hβ_real hβ_bounds ι hM
        g a b c hg ha hag hb hbg hba hc hcg hca hcb

end Submission.SmallOddSquarefreeComplete
