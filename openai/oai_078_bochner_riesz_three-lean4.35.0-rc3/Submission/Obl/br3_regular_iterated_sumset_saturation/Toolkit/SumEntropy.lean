import Submission.Obl.br3_regular_iterated_sumset_saturation.Toolkit.MomentEntropy
import Submission.Obl.br3_regular_iterated_sumset_saturation.Toolkit.FiniteVariance
import Submission.Obl.br3_regular_iterated_sumset_saturation.Toolkit.ProductMoments

-- Adapted from the same LOT tree: obligation o185 (`br3_regular_small_sum_tree_inverse`),
-- session x0675, branch x0675, commit 6dbba09, file `Submission/Obl/br3_regular_small_sum_tree_inverse/SumEntropy.lean`
-- (that session's own original code). Only the namespace and imports were renamed.

namespace Submission.Obl.br3_regular_iterated_sumset_saturation

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- A variance-sensitive concentration bound for a finite independent sum gives
almost full entropy in any block smaller than the sum's standard deviation. -/
theorem product_sum_entropy_increment {Ω : Type*} [Fintype Ω]
    (t : ℕ) (p x : Fin t → Ω → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    {q R C : ℝ} (hq : 0 < q) (hR : 0 < R) (hC : 0 < C)
    (hspread : (q * R) ^ 2 ≤ ∑ i, ∑ a, p i a * (x i a - ∑ b, p i b * x i b) ^ 2)
    (hconc : ∀ c : ℝ,
      (∑ w ∈ (univ : Finset (Fin t → Ω)).filter (fun w => |(∑ i, x i (w i)) - c| ≤ R),
        ∏ i, p i (w i)) ≤
      C * R / Real.sqrt (∑ i, ∑ a, ∑ b, p i a * p i b * (x i a - x i b) ^ 2)) :
    Real.log q - (Real.log (8 * C) + 1) ≤
      Obs.ent (fun w : Fin t → Ω => ∏ i, p i (w i)) (fun w => ⌊(∑ i, x i (w i)) / R⌋) -
      Obs.ent (fun w : Fin t → Ω => ∏ i, p i (w i)) (fun w => ⌊(∑ i, x i (w i)) / (q * R)⌋) := by
  classical
  let P : (Fin t → Ω) → ℝ := fun w => ∏ i, p i (w i)
  let X : (Fin t → Ω) → ℝ := fun w => ∑ i, x i (w i)
  let c : ℝ := ∑ w, P w * X w
  let V : ℝ := ∑ w, P w * (X w - c) ^ 2
  let W : ℝ := ∑ i, ∑ a, p i a * (x i a - ∑ b, p i b * x i b) ^ 2
  let Q : ℝ := ∑ i, ∑ a, ∑ b, p i a * p i b * (x i a - x i b) ^ 2
  have hP : ∀ w, 0 ≤ P w := fun w => prod_nonneg (fun i _ => hp i (w i))
  have hP1 : ∑ w, P w = 1 := product_probability_mass p hp1
  have hVW : V = W := product_probability_variance t p x hp1
  have hQW : Q = 2 * W := by
    dsimp only [Q, W]
    simp_rw [pairwise_second_moment _ _ (hp1 _)]
    exact (mul_sum ..).symm
  have hV0 : 0 ≤ V := sum_nonneg (fun w _ => mul_nonneg (hP w) (sq_nonneg _))
  have hVlarge : (q * R) ^ 2 ≤ V := by rwa [hVW]
  have hVpos : 0 < V := lt_of_lt_of_le (sq_pos_of_pos (mul_pos hq hR)) hVlarge
  have hs : 0 < Real.sqrt V := Real.sqrt_pos.mpr hVpos
  have hslarge : q * R ≤ Real.sqrt V := by
    nlinarith [Real.sq_sqrt hV0, Real.sqrt_nonneg V, mul_pos hq hR]
  have hVQ : V ≤ Q := by rw [hQW, ← hVW]; linarith
  have hden : Real.sqrt V ≤ Real.sqrt Q := Real.sqrt_le_sqrt hVQ
  have hinterval (a : ℝ) :
      ∑ w ∈ univ.filter (fun w => |X w - a| ≤ R), P w ≤ C * R / Real.sqrt V := by
    exact (hconc a).trans (div_le_div_of_nonneg_left (mul_nonneg hC.le hR.le) hs hden)
  have hatom (w : Fin t → Ω) :
      fiberMass P (fun w => ⌊X w / R⌋) ⌊X w / R⌋ ≤ C * R / Real.sqrt V :=
    floor_atom_le_of_interval_bound P hP X hR hinterval _
  exact entropy_increment_of_atom_bound P hP hP1 X c hq hR hC hslarge hatom

end Submission.Obl.br3_regular_iterated_sumset_saturation
