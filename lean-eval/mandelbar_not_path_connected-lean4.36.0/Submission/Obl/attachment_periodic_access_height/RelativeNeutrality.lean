import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.CharacteristicOddPeriod
import Submission.Obl.attachment_periodic_access_height.SnailRay
import Submission.Obl.attachment_periodic_access_height.CycleMultiplier

/-! Neutrality at the relative boundary of the common-landing locus. -/

open Complex Set Filter Topology Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

/-- Repelling landing is stable on the Mandelbar set. Consequently a point in
both relative closures cannot have two repelling characteristic landing points.
The set in this statement is written explicitly so the result does not depend
on a particular ambient construction of the wake. -/
theorem relative_common_landing_not_repelling {c p : ℂ}
    (hc : c ∈ Mandelbar)
    (hleft : c ∈ closure {a : ℂ | a ∈ Mandelbar ∧ CharacteristicCommonLanding a})
    (hright : c ∈ closure (Mandelbar \
      closure {a : ℂ | a ∈ Mandelbar ∧ CharacteristicCommonLanding a}))
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p))
    (hp : (Tantibar c)^[10] p = p) :
    ¬ 1 < ‖deriv ((Tantibar c)^[10]) p‖ := by
  intro hrep
  have hl₂ := characteristic_second_lands_at_five hc hl
  obtain ⟨hp₂, hrep₂⟩ := repelling_iterate hp hrep 5
  have hn := common_landing_near_repelling hc hl hl₂ hp hp₂ hrep hrep₂
  by_cases heq : p = (Tantibar c)^[5] p
  · obtain ⟨a, ha, hnear⟩ := ((mem_closure_iff_frequently.mp hright).and_eventually hn).exists
    exact ha.2 (subset_closure ⟨ha.1, (hnear ha.1).mpr heq⟩)
  · obtain ⟨a, ha, hnear⟩ := ((mem_closure_iff_frequently.mp hleft).and_eventually hn).exists
    exact heq ((hnear ha.1).mp ha.2)

/-- The first characteristic ray lands at a multiplier-one point at every
attachment of the closed common-landing locus to its relative complement.
This asserts neutrality; common landing at the attachment is a separate step. -/
theorem relative_common_landing_parabolic {c : ℂ}
    (hc : c ∈ Mandelbar)
    (hleft : c ∈ closure {a : ℂ | a ∈ Mandelbar ∧ CharacteristicCommonLanding a})
    (hright : c ∈ closure (Mandelbar \
      closure {a : ℂ | a ∈ Mandelbar ∧ CharacteristicCommonLanding a})) :
    ∃ p : ℂ, Tendsto (ray (bchart c) 371) atBot (𝓝 p) ∧
      (Tantibar c)^[10] p = p ∧ deriv ((Tantibar c)^[10]) p = 1 := by
  obtain ⟨p, hp, hl⟩ := (bchart_bottcher hc).ray_lands 371
  have hnr := relative_common_landing_not_repelling hc hleft hright hl hp
  have hμ : ‖deriv ((Tantibar c)^[10]) p‖ = 1 :=
    le_antisymm (le_of_not_gt hnr) (le_of_not_gt (not_attracting_of_landing hc hl hp))
  exact ⟨p, hl, hp, periodic_ray_neutral_multiplier_one hc hl hp hμ⟩

end Submission.Obl.attachment_periodic_access_height
