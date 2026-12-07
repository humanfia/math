import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.RepellingSideRealization
import Submission.Obl.attachment_periodic_access_height.CharacteristicExactPeriod
import Submission.Obl.attachment_periodic_access_height.OddAngleExactPeriod

/-! Root separation and periodic access at every phase of the characteristic cycle. -/

open Complex Set Filter Topology Function
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma characteristic_orbit_numerator_nonzero (n : ℕ) :
    ¬ (31 : ℤ) ∣ portraitNumerator 371 n := by
  rw [portraitNumerator_mod_ten 371 n]
  have hn : n % 10 < 10 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 10 <;> norm_num [portraitNumerator]

theorem characteristic_cycle_root_access {c p : ℂ} (hc : c ∈ Mandelbar)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p))
    (hcommon : CharacteristicCommonLanding c) (j : ℕ) :
    (Tantibar c)^[5] ((Tantibar c)^[j] p) = (Tantibar c)^[j] p ∧
      (∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] ((Tantibar c)^[j] p) ≠
        (Tantibar c)^[j] p) ∧
      ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} \
        {(Tantibar c)^[j] p}) ∧
      Access c ((Tantibar c)^[j] p) (ray (bchart c) (portraitNumerator 371 j)) := by
  have hp := (characteristic_common_iff_five hc hl).mp hcommon
  have hj : (Tantibar c)^[5] ((Tantibar c)^[j] p) = (Tantibar c)^[j] p := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hp]
  have hjl := ray_landing_orbit_of_forward 371 (tantibar_ray_of_mem hc) hl j
  have hk := characteristic_orbit_numerator_nonzero j
  exact ⟨hj, odd_angle_landing_exact_five hc hk hjl hj,
    root_access_of_ray_period_five hc (bchart_bottcher hc) hk hjl hj⟩

end Submission.Obl.attachment_periodic_access_height
