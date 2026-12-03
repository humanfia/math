module

-- Adapted from the supplied Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/RankIntervalPacking.lean.

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Interval.Set.LinearOrder
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks

private theorem exists_odd_mul_of_lt_two_pow (depth : ℕ) {gap : ℕ}
    (hpos : 0 < gap) (hlt : gap < 2 ^ depth) :
    ∃ stride steps period : ℕ, 0 < stride ∧ Odd steps ∧
      gap = stride * steps ∧ 2 ^ depth = stride * (2 * period) := by
  induction depth generalizing gap with
  | zero => simp at hlt; omega
  | succ depth ih =>
    rw [pow_succ'] at hlt ⊢
    rcases Nat.even_or_odd gap with ⟨half, hhalf⟩ | hodd
    · obtain ⟨stride, steps, period, hstride, hsteps, hgap, hperiod⟩ :=
        ih (gap := half) (by omega) (by omega)
      refine ⟨2 * stride, steps, period, by omega, hsteps, ?_, ?_⟩
      · rw [mul_assoc, ← hgap]; omega
      · rw [mul_assoc, ← hperiod]
    · exact ⟨1, gap, 2 ^ depth, by omega, hodd, by simp, by simp⟩

private theorem compare_eq_of_odd_mul {α : Type*} [LinearOrder α] {rank : ℤ → α}
    {lower upper center stride steps : ℤ}
    (hreflect : ∀ pivot radius : ℤ, 0 < radius → lower ≤ pivot - radius →
      pivot + radius ≤ upper →
      compare (rank pivot) (rank (pivot - radius)) =
        compare (rank pivot) (rank (pivot + radius)))
    (hstride : 0 < stride) (hodd : Odd steps)
    (hlower : lower ≤ center - stride * |steps|)
    (hupper : center + stride * |steps| ≤ upper) :
    compare (rank center) (rank (center + stride * steps)) =
      compare (rank center) (rank (center + stride)) := by
  have hsteps : steps ≠ 0 := by obtain ⟨half, hhalf⟩ := hodd; omega
  have habs : 0 < |steps| := abs_pos.mpr hsteps
  have hoddAbs : Odd |steps| := by
    rcases le_total 0 steps with hnonneg | hnonpos
    · rwa [abs_of_nonneg hnonneg]
    · rw [abs_of_nonpos hnonpos]; exact hodd.neg
  let subrank (index : ℤ) := rank (center + stride * index)
  have hsub := compare_add_eq_compare_add_one_of_odd_of_reflection (seq := subrank)
    (lower := -|steps|) (upper := |steps|) (center := 0) (radius := |steps|)
    (fun pivot radius hrad hlo hhi ↦ by
      have h₁ := mul_le_mul_of_nonneg_left hlo hstride.le
      have h₂ := mul_le_mul_of_nonneg_left hhi hstride.le
      have h := hreflect (center + stride * pivot) (stride * radius) (mul_pos hstride hrad)
        (by linarith only [h₁, hlower]) (by linarith only [h₂, hupper])
      simpa only [subrank, mul_sub, mul_add, ← add_sub_assoc, add_assoc] using h)
    hoddAbs habs (by simp) (by simp)
  simp only [subrank, zero_add, mul_zero, add_zero, mul_one] at hsub
  rw [← hsub]
  rcases le_total 0 steps with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg]
  · have hneg : 0 < -steps := by omega
    rw [abs_of_nonpos hnonpos] at hlower hupper ⊢
    rw [show center + stride * steps = center - stride * -steps by ring]
    exact hreflect center (stride * -steps) (mul_pos hstride hneg) hlower hupper

private theorem disjoint_Ioo_of_compare_eq {Rank : Type*} [LinearOrder Rank]
    {first second third fourth : Rank}
    (hrow : compare first third = compare first fourth)
    (hcol : compare first third = compare second third)
    (hcorner : compare second third = compare second fourth) :
    Disjoint (Ioo (min first second) (max first second))
      (Ioo (min third fourth) (max third fourth)) := by
  rw [Set.disjoint_left]
  intro value hfirst hsecond
  rw [mem_Ioo, min_lt_iff, lt_max_iff] at hfirst hsecond
  cases h : compare first third
  · have h₁ := compare_lt_iff_lt.mp h
    have h₂ := compare_lt_iff_lt.mp (hrow.symm.trans h)
    have h₃ := compare_lt_iff_lt.mp (hcol.symm.trans h)
    have h₄ := compare_lt_iff_lt.mp (hcorner.symm.trans (hcol.symm.trans h))
    grind
  · have h₁ := compare_eq_iff_eq.mp h
    have h₂ := compare_eq_iff_eq.mp (hrow.symm.trans h)
    have h₃ := compare_eq_iff_eq.mp (hcol.symm.trans h)
    grind
  · have h₁ := compare_gt_iff_gt.mp h
    have h₂ := compare_gt_iff_gt.mp (hrow.symm.trans h)
    have h₃ := compare_gt_iff_gt.mp (hcol.symm.trans h)
    have h₄ := compare_gt_iff_gt.mp (hcorner.symm.trans (hcol.symm.trans h))
    grind

theorem pairwise_disjoint_rankIntervals_of_reflection {Rank : Type*} [LinearOrder Rank]
    (depth : ℕ) (rank : ℤ → Rank)
    (hreflect : ∀ pivot radius : ℤ, 0 < radius → -2 * (2 : ℤ) ^ depth ≤ pivot - radius →
      pivot + radius ≤ 4 * (2 : ℤ) ^ depth →
      compare (rank pivot) (rank (pivot - radius)) =
        compare (rank pivot) (rank (pivot + radius))) :
    Pairwise (fun first second : Fin (2 ^ depth) ↦ Disjoint
      (Ioo (min (rank first.val) (rank (first.val + (2 : ℤ) ^ depth)))
        (max (rank first.val) (rank (first.val + (2 : ℤ) ^ depth))))
      (Ioo (min (rank second.val) (rank (second.val + (2 : ℤ) ^ depth)))
        (max (rank second.val) (rank (second.val + (2 : ℤ) ^ depth))))) := by
  intro first second hne
  wlog hlt : first.val < second.val generalizing first second
  · have hgt : second.val < first.val := by
      have := Fin.val_ne_of_ne hne
      omega
    exact (this hne.symm hgt).symm
  let size : ℤ := (2 : ℤ) ^ depth
  let left : ℤ := first.val
  let right : ℤ := second.val
  have hleft : 0 ≤ left := by positivity
  have hright : right < size := by dsimp [right, size]; exact_mod_cast second.isLt
  have horder : left < right := by dsimp [left, right]; exact_mod_cast hlt
  obtain ⟨step, oddGap, period, hstep, hodd, hgap, hperiod⟩ := exists_odd_mul_of_lt_two_pow
    depth (gap := second.val - first.val) (by omega) (lt_of_le_of_lt (Nat.sub_le ..) second.isLt)
  let stride : ℤ := step
  let steps : ℤ := oddGap
  let periods : ℤ := period
  have hstride : 0 < stride := by dsimp [stride]; exact_mod_cast hstep
  have hsteps : Odd steps := by
    obtain ⟨half, hhalf⟩ := hodd
    refine ⟨half, ?_⟩
    dsimp [steps]
    exact_mod_cast hhalf
  have hgap' : right - left = stride * steps := by
    have heq : second.val = first.val + step * oddGap := by omega
    have heq' : (second.val : ℤ) = (first.val : ℤ) + (step : ℤ) * oddGap := by
      exact_mod_cast heq
    dsimp [right, left, stride, steps]
    omega
  have hperiod' : size = stride * (2 * periods) := by
    dsimp [size, stride, periods]
    exact_mod_cast hperiod
  have hcross (pivot target coeff : ℤ) (hp : 0 ≤ pivot) (hp' : pivot ≤ 2 * size)
      (ht : 0 ≤ target) (ht' : target ≤ 2 * size) (hc : target - pivot = stride * coeff)
      (hoddCoeff : Odd coeff) : compare (rank pivot) (rank target) =
        compare (rank pivot) (rank (pivot + stride)) := by
    have habs : stride * |coeff| = |target - pivot| := by
      rw [hc, abs_mul, abs_of_pos hstride]
    have hbound : |target - pivot| ≤ 2 * size := abs_le.mpr ⟨by omega, by omega⟩
    have h := compare_eq_of_odd_mul hreflect hstride hoddCoeff
      (show -2 * size ≤ pivot - stride * |coeff| by omega)
      (show pivot + stride * |coeff| ≤ 4 * size by omega)
    rwa [show pivot + stride * coeff = target by omega] at h
  have hshift : Even (2 * periods) := ⟨periods, by ring⟩
  have hrow : compare (rank left) (rank right) = compare (rank left) (rank (right + size)) :=
    (hcross left right steps (by omega) (by omega) (by omega) (by omega) hgap' hsteps).trans
      (hcross left (right + size) (steps + 2 * periods) (by omega) (by omega) (by omega)
        (by omega) (by linarith only [hgap', hperiod']) (hsteps.add_even hshift)).symm
  have hcol : compare (rank right) (rank left) = compare (rank right) (rank (left + size)) :=
    (hcross right left (-steps) (by omega) (by omega) (by omega) (by omega)
      (by linarith only [hgap']) hsteps.neg).trans
      (hcross right (left + size) (-steps + 2 * periods) (by omega) (by omega) (by omega)
        (by omega) (by linarith only [hgap', hperiod']) (hsteps.neg.add_even hshift)).symm
  have hcorner : compare (rank (left + size)) (rank right) =
      compare (rank (left + size)) (rank (right + size)) :=
    (hcross (left + size) right (steps - 2 * periods) (by omega) (by omega) (by omega)
      (by omega) (by linarith only [hgap', hperiod']) (hsteps.sub_even hshift)).trans
      (hcross (left + size) (right + size) steps (by omega) (by omega) (by omega)
        (by omega) (by omega) hsteps).symm
  refine disjoint_Ioo_of_compare_eq hrow ?_ hcorner
  calc
    compare (rank left) (rank right) = (compare (rank right) (rank left)).swap :=
      Std.OrientedCmp.eq_swap
    _ = (compare (rank right) (rank (left + size))).swap := congrArg Ordering.swap hcol
    _ = compare (rank (left + size)) (rank right) := Std.OrientedCmp.eq_swap.symm

end Submission.Obl.E197__half_arc_at_two_varying_ranks
