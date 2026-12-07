-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/ClipLine.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/ClipLine.lean.
-- Adapted from LOT o011, branch x0328, 712cc4e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/ClipLine.lean.
import Mathlib

/-! A line of barycentric weights cuts the nonnegative orthant in an interval.
Both ends come with the inequalities that first become equalities. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function

variable {I : Type*} [Fintype I]

/-- Find the last lower bound and the first upper bound on the real parameter
of a line through a feasible vector. -/
theorem clip_line (a d : I → ℝ) (base : ∀ i, 0 ≤ a i)
    (up : ∃ i, 0 < d i) (down : ∃ j, d j < 0) :
    ∃ l r : ℝ, l ≤ 0 ∧ 0 ≤ r ∧
      (∀ t, (∀ i, 0 ≤ a i + t * d i) ↔ t ∈ Icc l r) ∧
      (∃ i, 0 < d i ∧ a i + l * d i = 0) ∧
      (∃ j, d j < 0 ∧ a j + r * d j = 0) := by
  classical
  let P := Finset.univ.filter (fun i => 0 < d i)
  let N := Finset.univ.filter (fun i => d i < 0)
  let t (i : I) := -a i / d i
  obtain ⟨ip,hip⟩ := up
  obtain ⟨jn,hjn⟩ := down
  obtain ⟨i,hi,hmax⟩ := P.exists_max_image t ⟨ip,by simpa [P]⟩
  obtain ⟨j,hj,hmin⟩ := N.exists_min_image t ⟨jn,by simpa [N]⟩
  have pos : 0 < d i := (Finset.mem_filter.mp hi).2
  have neg : d j < 0 := (Finset.mem_filter.mp hj).2
  have hit {k : I} (ne : d k ≠ 0) : a k + t k * d k = 0 := by
    simp [t,ne]
  refine ⟨t i,t j,div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (base _)) pos.le,
    (le_div_iff_of_neg neg).mpr (by simpa using neg_nonpos.mpr (base j)),?_,⟨i,pos,hit pos.ne'⟩,⟨j,neg,hit neg.ne⟩⟩
  intro v
  constructor
  · intro h
    exact ⟨(div_le_iff₀ pos).mpr (by linarith [h i]),(le_div_iff_of_neg neg).mpr (by linarith [h j])⟩
  · intro hv k
    rcases lt_trichotomy (d k) 0 with hk|hk|hk
    · have h := (le_div_iff_of_neg hk).mp (hv.2.trans (hmin k (by simp [N,hk])))
      linarith
    · simp [hk,base k]
    · have h := (div_le_iff₀ hk).mp ((hmax k (by simp [P,hk])).trans hv.1)
      linarith

/-- Every nonzero zero-sum vector of real weights moves at least one
coordinate in each direction. -/
theorem both_signs {d : I → ℝ} (sum : ∑ i, d i = 0) (ne : d ≠ 0) :
    (∃ i, 0 < d i) ∧ (∃ i, d i < 0) := by
  constructor
  · by_contra! h
    have all := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp sum
    exact ne (funext fun i => all i (Finset.mem_univ i))
  · by_contra! h
    have all := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp sum
    exact ne (funext fun i => all i (Finset.mem_univ i))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets
