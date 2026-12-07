import ChallengeDeps
import Submission.Helpers

open Real

namespace Submission

theorem putnam_2025_a2 (a b : ℝ) :
  ((a, b) = ((1 / π, 4 / π ^ 2) : ℝ × ℝ )) ↔
  (IsGreatest {a' : ℝ | ∀ x ∈ Set.Icc 0 π, a' * x * (π - x) ≤ sin x} a ∧
   IsLeast {b' : ℝ | ∀ x ∈ Set.Icc 0 π, sin x ≤ b' * x * (π - x)} b) := by
  constructor
  · rintro h
    have ha : a = 1 / π := (Prod.ext_iff.mp h).1
    have hb : b = 4 / π ^ 2 := (Prod.ext_iff.mp h).2
    rw [ha, hb]
    exact ⟨⟨Helpers.one_div_pi_mul_self_mul_sub_le_sin,
            fun a' ha' => Helpers.le_one_div_pi_of_forall a' ha'⟩,
           ⟨Helpers.sin_le_four_div_pi_sq_mul,
            fun b' hb' => Helpers.four_div_pi_sq_le_of_forall b' hb'⟩⟩
  · rintro ⟨hga, hlb⟩
    have h1 : a = 1 / π :=
      le_antisymm (Helpers.le_one_div_pi_of_forall a hga.1)
        (hga.2 Helpers.one_div_pi_mul_self_mul_sub_le_sin)
    have h2 : b = 4 / π ^ 2 :=
      le_antisymm (hlb.2 Helpers.sin_le_four_div_pi_sq_mul)
        (Helpers.four_div_pi_sq_le_of_forall b hlb.1)
    rw [h1, h2]

end Submission
