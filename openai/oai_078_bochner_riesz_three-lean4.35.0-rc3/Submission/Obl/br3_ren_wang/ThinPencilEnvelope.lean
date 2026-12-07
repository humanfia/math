import Submission.Obl.br3_ren_wang.ThinPencil

namespace Submission.Obl.br3_ren_wang.ThinPencil

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3TwoSided (Rate Configuration)

/-- The explicit spatial envelope includes the degree bound on windows
of point dimension at most one. Its constants and source tolerance are
uniform over the whole closed point-dimension interval [0,2]. -/
theorem uniform_configuration_envelope {ρ η σ d : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane)
    (cfg : Configuration ρ η σ d P m T) :
    (1 / 64 : ℝ) * ρ ^ (-max 0 (d - 1) + η) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  rcases le_total 0 (d - 1) with hpos | hneg
  · rw [max_eq_right hpos]
    exact uniform_configuration_union_bound hρ hρ1 hη hd hd2 P m T cfg
  · rw [max_eq_left hneg, neg_zero, zero_add]
    obtain ⟨x, hx⟩ := cfg.1
    have hdegree : (m : ℝ) ≤ ((P.biUnion T).card : ℝ) := by
      calc
        _ = ((T x).card : ℝ) := by rw [(cfg.2.2.2.2.2 x hx).1]
        _ ≤ _ := Nat.cast_le.mpr (card_le_card (subset_biUnion_of_mem T hx))
    have hp : ρ ^ η ≤ 1 := Real.rpow_le_one hρ.le hρ1 hη
    have hsmall : (1 / 64 : ℝ) * ρ ^ η ≤ 1 := by linarith
    exact (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg m)).trans (by simpa only [one_mul] using hdegree)

/-- The zero-pencil rate is available on every point dimension, with
an explicit estimate and fixed source tolerance uniformly across [0,2]. -/
theorem zero_pencil_rate (d : ℝ) (hd : 0 ≤ d) (hd2 : d ≤ 2) :
    Rate 0 d (max 0 (d - 1)) := by
  intro α hα
  refine ⟨α, 1, 1 / 64, hα, zero_lt_one, by norm_num, ?_⟩
  intro ρ hρ hρ1 P m T cfg
  exact uniform_configuration_envelope hρ hρ1.le hα.le hd hd2 P m T cfg

end Submission.Obl.br3_ren_wang.ThinPencil
