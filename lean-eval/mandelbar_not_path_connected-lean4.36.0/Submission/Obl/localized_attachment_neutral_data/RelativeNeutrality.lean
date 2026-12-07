import Submission.Port.RealIrreducible
import Submission.Obl.relative_characteristic_wake.CharacteristicOddPeriod
import Submission.Obl.attachment_periodic_access_height.RelativeNeutrality

/-! Transfer the accepted relative-neutrality theorem to the canonical chart
used by the marked local estimates. -/

open Set Filter Topology Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.localized_attachment_neutral_data
open Submission.Obl.relative_characteristic_wake

private theorem accepted_ray_eq {c : ℂ} (hc : c ∈ Mandelbar) (k : ℤ) :
    Submission.Obl.attachment_periodic_access_height.ray
      (Submission.Obl.attachment_periodic_access_height.bchart c) k =
    ray (bchart c) k := by
  exact ray_eq_bchart_ray hc
    (show Bottcher c (Submission.Obl.attachment_periodic_access_height.bchart c) from
      Submission.Obl.attachment_periodic_access_height.bchart_bottcher hc) k

/-- Relative attachments have a multiplier-one landing of the first marked ray. -/
theorem relative_common_landing_parabolic {c : ℂ}
    (hc : c ∈ Mandelbar)
    (hleft : c ∈ closure {a : ℂ | a ∈ Mandelbar ∧ CharacteristicCommonLanding a})
    (hright : c ∈ closure (Mandelbar \
      closure {a : ℂ | a ∈ Mandelbar ∧ CharacteristicCommonLanding a})) :
    ∃ p : ℂ, Tendsto (ray (bchart c) 371) atBot (𝓝 p) ∧
      (Tantibar c)^[10] p = p ∧ deriv ((Tantibar c)^[10]) p = 1 := by
  have hset : {a : ℂ | a ∈ Mandelbar ∧ CharacteristicCommonLanding a} =
      {a : ℂ | a ∈ Mandelbar ∧
        Submission.Obl.attachment_periodic_access_height.CharacteristicCommonLanding a} := by
    ext a
    by_cases ha : a ∈ Mandelbar
    · simp only [Set.mem_setOf_eq, ha, true_and]
      unfold CharacteristicCommonLanding
        Submission.Obl.attachment_periodic_access_height.CharacteristicCommonLanding
      rw [accepted_ray_eq ha 371, accepted_ray_eq ha 404]
    · simp only [Set.mem_setOf_eq, ha, false_and]
  rw [hset] at hleft hright
  obtain ⟨p, hl, hp, hd⟩ :=
    Submission.Obl.attachment_periodic_access_height.relative_common_landing_parabolic
      hc hleft hright
  rw [accepted_ray_eq hc 371] at hl
  exact ⟨p, hl, hp, hd⟩

end Submission.Obl.localized_attachment_neutral_data
