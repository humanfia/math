import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Predicates
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Conditioning
import Submission.Lib.BR3AffineGain.Affine.SamplingGeometry
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/AtomBounds.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0618; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain

open scoped BigOperators

/-- One original pencil has few parameters in a coarse slope bin. -/
theorem Configuration.slope_bin_count_le {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (hC : Configuration ρ η s d P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {h : ℝ} (hρh : ρ ≤ h) {x : Plane} (hx : x ∈ P) (k : ℤ) :
    (((T x).filter (fun l => slopeLabel h l = k)).card : ℝ) ≤
      4 * ρ ^ (-η) * h ^ s * m := by
  classical
  have hh : 0 < h := hρ.trans_le hρh
  have hNC := hC.toIncidence
  have hconstant : 1 ≤ ρ ^ (-η) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_nonpos.mpr hη)
  have hsub : (T x).filter (fun l => slopeLabel h l = k) ⊆
      (T x).filter (fun l => (k : ℝ) * h ≤ l 0 ∧ l 0 ≤ ((k : ℝ) + 1) * h) := by
    intro l hl
    obtain ⟨hlT, hlk⟩ := Finset.mem_filter.mp hl
    have hlo := Int.floor_le (l 0 / h)
    have hhi := Int.lt_floor_add_one (l 0 / h)
    change ⌊l 0 / h⌋ = k at hlk
    rw [hlk] at hlo hhi
    exact Finset.mem_filter.mpr
      ⟨hlT, (le_div_iff₀ hh).mp hlo, ((div_lt_iff₀ hh).mp hhi).le⟩
  have hinterval := Submission.Lib.BR3AffineGain.Affine.Sampling.slope_interval_count_le
    hρ hs hconstant (hNC.point_bound x hx).1 (hNC.incident x hx)
    (hNC.line_nc x hx) ((k : ℝ) * h) (((k : ℝ) + 1) * h)
  have hdifference : ((k : ℝ) + 1) * h - (k : ℝ) * h = h := by ring
  rw [hdifference, abs_of_pos hh, max_eq_right hρh, Real.mul_rpow (by norm_num) hh.le,
    (hC.2.2.2.2.2 x hx).1] at hinterval
  have hfour : (4 : ℝ) ^ s ≤ 4 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hs1
  calc
    _ ≤ (((T x).filter (fun l => (k : ℝ) * h ≤ l 0 ∧
        l 0 ≤ ((k : ℝ) + 1) * h)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ _ := hinterval.trans (by
      nlinarith [mul_le_mul_of_nonneg_right hfour
        (show 0 ≤ ρ ^ (-η) * h ^ s * (m : ℝ) by positivity)])

/-- The atom cap is uniform over every nonempty subset of source points. -/
theorem Configuration.tagMass_subset_le {ρ η s d : ℝ} {P Q : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (hC : Configuration ρ η s d P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hQP : Q ⊆ P) (hQ : Q.Nonempty) {h : ℝ} (hρh : ρ ≤ h) (k : ℤ) :
    tagMass Q m T (slopeLabel h) k ≤ 4 * ρ ^ (-η) * h ^ s := by
  have hQpos : 0 < (Q.card : ℝ) := Nat.cast_pos.mpr hQ.card_pos
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hC.2.2.2.2.1
  unfold tagMass tagCount
  apply (div_le_iff₀ (mul_pos hQpos hmpos)).mpr
  calc
    _ ≤ ∑ _x ∈ Q, 4 * ρ ^ (-η) * h ^ s * m :=
      Finset.sum_le_sum (fun x hx => hC.slope_bin_count_le hρ hρ1 hη hs hs1 hρh (hQP hx) k)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

theorem Configuration.collision_subset_le {ρ η s d : ℝ} {P Q : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (hC : Configuration ρ η s d P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hQP : Q ⊆ P) (hQ : Q.Nonempty) {h : ℝ} (hρh : ρ ≤ h) :
    collision Q m T (slopeLabel h) ≤ 4 * ρ ^ (-η) * h ^ s := by
  apply collision_le_atom_cap (slopeLabel h) hQ hC.2.2.2.2.1
    (fun x hx => (hC.2.2.2.2.2 x (hQP hx)).1)
  exact fun k _ => hC.tagMass_subset_le hρ hρ1 hη hs hs1 hQP hQ hρh k

/-- Every spatial conditioning has the same original-pencils atom cap. -/
theorem Configuration.conditionalCollision_le {I : Type*} [DecidableEq I]
    {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hC : Configuration ρ η s d P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {h : ℝ} (hρh : ρ ≤ h) (q : Plane → I) :
    conditionalCollision P m T (slopeLabel h) q ≤ 4 * ρ ^ (-η) * h ^ s := by
  calc
    _ ≤ ∑ i ∈ P.image q, (((P.filter (fun x => q x = i)).card : ℝ) / P.card) *
        (4 * ρ ^ (-η) * h ^ s) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (hC.collision_subset_le hρ hρ1 hη hs hs1 (Finset.filter_subset _ _)
          (cell_nonempty hi) hρh) (by positivity)
    _ = _ := by rw [← Finset.sum_mul, sum_cell_weight q hC.1, one_mul]

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain
