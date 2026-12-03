-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/LocalPointPotential.lean.
-- Original source attributions are retained below.
import Submission.Lib.BR3Incidence

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralPointMoments

open Finset

/-- Absolute point counts of dimension `d` control the local `s`-potential,
with the full radius gain `R^(d-s)`. -/
theorem local_point_potential {E : Type*} [PseudoMetricSpace E] [DecidableEq E]
    (P : Finset E) {δ C d s R : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hR : 0 < R) (hs : 0 ≤ s) (hsd : s < d)
    (hsep : ∀ y ∈ P, ∀ z ∈ P, y ≠ z → δ ≤ dist y z)
    (hcount : ∀ z ρ, δ ≤ ρ →
      ((P.filter (fun y => dist y z ≤ ρ)).card : ℝ) ≤ C * ρ ^ d)
    {x : E} (hx : x ∈ P) :
    (∑ y ∈ (P.filter (fun y => dist y x < R)).erase x, dist y x ^ (-s)) ≤
      C * R ^ (d - s) * Submission.Lib.BR3Incidence.energyConstant d s := by
  classical
  let S := (P.filter (fun y => dist y x < R)).erase x
  let f (y : S) : ℝ := dist (y : E) x / R
  have hmem (y : E) (hy : y ∈ S) : y ≠ x ∧ y ∈ P ∧ dist y x < R := by
    obtain ⟨hne, hy'⟩ := mem_erase.mp hy
    exact ⟨hne, (mem_filter.mp hy').1, (mem_filter.mp hy').2⟩
  have hf (y : S) : 0 < f y ∧ f y ≤ 1 := by
    have h := hmem y y.property
    have hdist : 0 < dist (y : E) x := hδ.trans_le (hsep y h.2.1 x hx h.1)
    exact ⟨div_pos hdist hR, (div_le_iff₀ hR).mpr (by linarith [h.2.2])⟩
  have hcounts (t : ℝ) (ht : 0 < t) :
      ((univ.filter (fun y : S => f y ≤ t)).card : ℝ) ≤ (C * R ^ d) * t ^ d := by
    by_cases hδt : δ ≤ R * t
    · have hcard : (univ.filter (fun y : S => f y ≤ t)).card ≤
          (P.filter (fun y => dist y x ≤ R * t)).card := by
        apply card_le_card_of_injOn (fun y : S => (y : E))
        · intro y hy
          have hyt : dist (y : E) x ≤ R * t := by
            have h := (div_le_iff₀ hR).mp (mem_filter.mp hy).2
            simpa only [mul_comm] using h
          exact mem_filter.mpr ⟨(hmem y y.property).2.1, hyt⟩
        · intro y hy z hz heq
          exact Subtype.ext heq
      calc
        _ ≤ ((P.filter (fun y => dist y x ≤ R * t)).card : ℝ) := Nat.cast_le.mpr hcard
        _ ≤ C * (R * t) ^ d := hcount x (R * t) hδt
        _ = _ := by rw [Real.mul_rpow hR.le ht.le]; ring
    · have hempty : univ.filter (fun y : S => f y ≤ t) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have hyt := (div_le_iff₀ hR).mp (mem_filter.mp hy).2
        have hdist := hsep y (hmem y y.property).2.1 x hx (hmem y y.property).1
        apply hδt
        nlinarith
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
  have henergy := Submission.Lib.BR3Incidence.sum_rpow_neg_le_of_count f
    (show 0 ≤ C * R ^ d by positivity) hs hsd hf hcounts
  have hterm (y : S) : dist (y : E) x ^ (-s) = R ^ (-s) * f y ^ (-s) := by
    dsimp [f]
    rw [Real.div_rpow (dist_nonneg) hR.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hR (-s))]
  have hsum : (∑ y ∈ S, dist y x ^ (-s)) = ∑ y : S, dist (y : E) x ^ (-s) :=
    (sum_coe_sort S (fun y => dist y x ^ (-s))).symm
  change (∑ y ∈ S, dist y x ^ (-s)) ≤ _
  rw [hsum]
  calc
    _ = R ^ (-s) * ∑ y : S, f y ^ (-s) := by
      rw [mul_sum]
      exact sum_congr rfl (fun y _ => hterm y)
    _ ≤ R ^ (-s) * ((C * R ^ d) * (1 / 2 : ℝ) ^ (-s) /
        (1 - (1 / 2 : ℝ) ^ (d - s))) :=
      mul_le_mul_of_nonneg_left henergy (Real.rpow_nonneg hR.le _)
    _ = C * (R ^ (-s) * R ^ d) * Submission.Lib.BR3Incidence.energyConstant d s := by
      unfold Submission.Lib.BR3Incidence.energyConstant
      ring
    _ = _ := by rw [← Real.rpow_add hR]; congr 2; ring

end Submission.Obl.br3_rw_epsilon_gain.GeneralPointMoments
