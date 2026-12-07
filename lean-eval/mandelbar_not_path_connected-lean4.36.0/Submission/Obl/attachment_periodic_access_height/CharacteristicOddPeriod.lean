import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.CharacteristicSide
import Submission.Obl.attachment_periodic_access_height.RayCycleLanding

/-!
# Common landing and the odd return

The fifth iterate exchanges the two characteristic rays. Thus common landing
is exactly the odd-return fixed-point condition. At a neutral common landing,
the tenth-return multiplier equals one, and the filled Julia set is separated.
-/

open Complex Set Filter Topology Function
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma characteristic_ray_five_exchange {c : ℂ} (hc : c ∈ Mandelbar) (s : ℝ) :
    (Tantibar c)^[5] (ray (bchart c) 371 s) = ray (bchart c) 404 (s + 1 / 2) := by
  rw [iterate_five_ray hc]
  have h := ray_emod (bchart c) (-32 * 371)
  norm_num at h
  convert congrFun h.symm (s + 1 / 2) using 1
  norm_num

lemma characteristic_second_lands_at_five {c p : ℂ} (hc : c ∈ Mandelbar)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p)) :
    Tendsto (ray (bchart c) 404) atBot (𝓝 ((Tantibar c)^[5] p)) := by
  have h := ((continuous_iterate_tantibar' c 5).tendsto p).comp
    (hl.comp (tendsto_atBot_add_const_right _ (-(1 / 2 : ℝ)) tendsto_id))
  refine h.congr (fun s => ?_)
  simp only [Function.comp_apply, id_eq, characteristic_ray_five_exchange hc]
  congr 1
  ring

/-- For a specified first landing point, common landing is equivalent to
being fixed by the fifth return. -/
theorem characteristic_common_iff_five {c p : ℂ} (hc : c ∈ Mandelbar)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p)) :
    CharacteristicCommonLanding c ↔ (Tantibar c)^[5] p = p := by
  exact (common_landing_iff_eq hl (characteristic_second_lands_at_five hc hl)).trans eq_comm

theorem characteristic_common_root {c p : ℂ} (hc : c ∈ Mandelbar)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p))
    (hcommon : CharacteristicCommonLanding c) :
    (Tantibar c)^[5] p = p ∧
      ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} \ {p}) := by
  have hp := (characteristic_common_iff_five hc hl).mp hcommon
  exact ⟨hp, not_isPreconnected_of_ray_period_five hc (by norm_num) hl hp⟩

/-- The multiplier of an odd antiholomorphic return squared is real and
nonnegative; hence neutrality of a common landing means multiplier one. -/
theorem characteristic_common_neutral_deriv_one {c p : ℂ} (hc : c ∈ Mandelbar)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p))
    (hcommon : CharacteristicCommonLanding c)
    (hneutral : ‖deriv ((Tantibar c)^[10]) p‖ = 1) :
    deriv ((Tantibar c)^[10]) p = 1 := by
  have hp := (characteristic_common_iff_five hc hl).mp hcommon
  obtain ⟨d, hd⟩ := deriv_iterate_ten_of_five hp
  rw [hd, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hneutral
  rw [hd, hneutral]
  simp

end Submission.Obl.attachment_periodic_access_height
