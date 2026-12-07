-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homotopy/CubeRadius.lean, DifferentialGeometry/Topology/Homotopy/CubePrism.lean, DifferentialGeometry/Topology/Homotopy/CubePrismImage.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homotopy/CubeRadius.lean ======
section








noncomputable section

open Set Function
open scoped Topology

namespace DifferentialGeometry.Topology


def cubeRadius (n : ℕ) (v : Fin (n + 1) → unitInterval) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |2 * (v i).val - 1|)


theorem cubeRadius_coordinate_le (n : ℕ) (v : Fin (n + 1) → unitInterval) (i : Fin (n + 1)) :
    |2 * (v i).val - 1| ≤ cubeRadius n v :=
  Finset.le_sup' (fun i => |2 * (v i).val - 1|) (Finset.mem_univ i)

theorem cubeRadius_nonneg (n : ℕ) (v : Fin (n + 1) → unitInterval) : 0 ≤ cubeRadius n v :=
  (abs_nonneg _).trans (cubeRadius_coordinate_le n v 0)

theorem cubeRadius_le_one (n : ℕ) (v : Fin (n + 1) → unitInterval) : cubeRadius n v ≤ 1 := by
  apply Finset.sup'_le
  intro i _
  exact abs_le.mpr ⟨by linarith [(v i).property.1], by linarith [(v i).property.2]⟩


theorem continuous_cubeRadius (n : ℕ) : Continuous (cubeRadius n) := by
  apply Continuous.finset_sup'_apply
  intro i _
  exact ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
    continuous_const).abs


theorem cubeRadius_attained (n : ℕ) (v : Fin (n + 1) → unitInterval) :
    ∃ i : Fin (n + 1), cubeRadius n v = |2 * (v i).val - 1| := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
    (fun i => |2 * (v i).val - 1|)
  exact ⟨i, hi⟩


theorem cubeRadius_eq_one_iff (n : ℕ) (v : Fin (n + 1) → unitInterval) :
    cubeRadius n v = 1 ↔ v ∈ Cube.boundary (Fin (n + 1)) := by
  constructor
  · intro hr
    obtain ⟨i, hi⟩ := cubeRadius_attained n v
    rw [hr] at hi
    have hab := abs_eq (show (0 : ℝ) ≤ 1 by norm_num) |>.mp hi.symm
    refine ⟨i, ?_⟩
    rcases hab with h | h
    · exact Or.inr (Subtype.ext (show (v i).val = (1 : ℝ) by linarith))
    · exact Or.inl (Subtype.ext (show (v i).val = (0 : ℝ) by linarith))
  · rintro ⟨i, hi | hi⟩
    all_goals
      apply le_antisymm (cubeRadius_le_one n v)
      have h := cubeRadius_coordinate_le n v i
      rw [hi] at h
    · change |2 * (0 : ℝ) - 1| ≤ cubeRadius n v at h
      norm_num at h
      exact h
    · change |2 * (1 : ℝ) - 1| ≤ cubeRadius n v at h
      norm_num at h
      exact h

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/CubeRadius.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/CubePrism.lean ======
section








noncomputable section

open Set Function
open scoped Topology

namespace DifferentialGeometry.Topology


def cubePrismScale (n : ℕ) (z : unitInterval × (Fin (n + 1) → unitInterval)) : ℝ :=
  max (cubeRadius n z.2) (1 - z.1.val / 2)

theorem half_le_cubePrismScale (n : ℕ) (z : unitInterval × (Fin (n + 1) → unitInterval)) :
    (1 / 2 : ℝ) ≤ cubePrismScale n z := by
  apply le_trans _ (le_max_right _ _)
  linarith [z.1.property.2]

theorem cubePrismScale_pos (n : ℕ) (z : unitInterval × (Fin (n + 1) → unitInterval)) :
    0 < cubePrismScale n z := lt_of_lt_of_le (by norm_num) (half_le_cubePrismScale n z)

theorem cubePrismScale_le_one (n : ℕ) (z : unitInterval × (Fin (n + 1) → unitInterval)) :
    cubePrismScale n z ≤ 1 :=
  max_le (cubeRadius_le_one n z.2) (by linarith [z.1.property.1])

theorem continuous_cubePrismScale (n : ℕ) : Continuous (cubePrismScale n) :=
  (continuous_cubeRadius n |>.comp continuous_snd).max
    (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2))


def cubePrismTime (n : ℕ) (z : unitInterval × (Fin (n + 1) → unitInterval)) : unitInterval :=
  ⟨2 - (2 - z.1.val) / cubePrismScale n z, by
    have hr := cubePrismScale_pos n z
    have hlow : 1 - z.1.val / 2 ≤ cubePrismScale n z := le_max_right _ _
    have hhigh := cubePrismScale_le_one n z
    have hdiv0 : (2 - z.1.val) / cubePrismScale n z ≤ 2 :=
      (div_le_iff₀ hr).mpr (by linarith)
    have hdiv1 : 1 ≤ (2 - z.1.val) / cubePrismScale n z :=
      (le_div_iff₀ hr).mpr (by linarith [z.1.property.2])
    exact ⟨by linarith, by linarith⟩⟩


def cubePrismPosition (n : ℕ) (z : unitInterval × (Fin (n + 1) → unitInterval)) :
    Fin (n + 1) → unitInterval := fun i =>
  ⟨((2 * (z.2 i).val - 1) / cubePrismScale n z + 1) / 2, by
    have hr := cubePrismScale_pos n z
    have hbound : |2 * (z.2 i).val - 1| ≤ cubePrismScale n z :=
      (cubeRadius_coordinate_le n z.2 i).trans (le_max_left _ _)
    have hb := abs_le.mp hbound
    have hlow : -1 ≤ (2 * (z.2 i).val - 1) / cubePrismScale n z :=
      (le_div_iff₀ hr).mpr (by linarith [hb.1])
    have hhigh : (2 * (z.2 i).val - 1) / cubePrismScale n z ≤ 1 :=
      (div_le_iff₀ hr).mpr (by linarith [hb.2])
    exact ⟨by linarith, by linarith⟩⟩


def cubePrismRetract (n : ℕ) (z : unitInterval × (Fin (n + 1) → unitInterval)) :
    unitInterval × (Fin (n + 1) → unitInterval) := (cubePrismTime n z, cubePrismPosition n z)



theorem continuous_cubePrismRetract (n : ℕ) : Continuous (cubePrismRetract n) := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact continuous_const.sub
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
        (continuous_cubePrismScale n) (fun z => (cubePrismScale_pos n z).ne'))
  · apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact (((continuous_const.mul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub continuous_const).div
        (continuous_cubePrismScale n) (fun z => (cubePrismScale_pos n z).ne')).add
          continuous_const |>.div_const 2


theorem cubePrismRetract_bottom (n : ℕ) (v : Fin (n + 1) → unitInterval) :
    cubePrismRetract n (0, v) = (0, v) := by
  have hs : cubePrismScale n (0, v) = 1 := by
    change max (cubeRadius n v) (1 - (0 : ℝ) / 2) = 1
    simpa only [zero_div, sub_zero] using max_eq_right (cubeRadius_le_one n v)
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (2 - (0 : ℝ)) / cubePrismScale n (0, v) = 0
    rw [hs]
    norm_num
  · funext i
    apply Subtype.ext
    change ((2 * (v i).val - 1) / cubePrismScale n (0, v) + 1) / 2 = (v i).val
    rw [hs]
    ring


theorem cubePrismRetract_side (n : ℕ) (t : unitInterval)
    (v : Fin (n + 1) → unitInterval) (hv : v ∈ Cube.boundary (Fin (n + 1))) :
    cubePrismRetract n (t, v) = (t, v) := by
  have hs : cubePrismScale n (t, v) = 1 := by
    change max (cubeRadius n v) (1 - t.val / 2) = 1
    rw [(cubeRadius_eq_one_iff n v).mpr hv]
    exact max_eq_left (by linarith [t.property.1])
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (2 - t.val) / cubePrismScale n (t, v) = t.val
    rw [hs]
    ring
  · funext i
    apply Subtype.ext
    change ((2 * (v i).val - 1) / cubePrismScale n (t, v) + 1) / 2 = (v i).val
    rw [hs]
    ring

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/CubePrism.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/CubePrismImage.lean ======
section




noncomputable section

open Set Function
open scoped Topology

namespace DifferentialGeometry.Topology


theorem cubePrismRetract_time_zero (n : ℕ)
    (z : unitInterval × (Fin (n + 1) → unitInterval))
    (h : cubeRadius n z.2 ≤ 1 - z.1.val / 2) : (cubePrismRetract n z).1 = 0 := by
  have hr := cubePrismScale_pos n z
  have hs : cubePrismScale n z = 1 - z.1.val / 2 := max_eq_right h
  have hd : (2 - z.1.val) / cubePrismScale n z = 2 :=
    (div_eq_iff hr.ne').mpr (by rw [hs]; ring)
  apply Subtype.ext
  change 2 - (2 - z.1.val) / cubePrismScale n z = 0
  rw [hd, sub_self]


theorem cubePrismRetract_position_boundary (n : ℕ)
    (z : unitInterval × (Fin (n + 1) → unitInterval))
    (h : 1 - z.1.val / 2 ≤ cubeRadius n z.2) :
    (cubePrismRetract n z).2 ∈ Cube.boundary (Fin (n + 1)) := by
  have hr := cubePrismScale_pos n z
  have hs : cubePrismScale n z = cubeRadius n z.2 := max_eq_left h
  obtain ⟨i, hi⟩ := cubeRadius_attained n z.2
  have ha : |2 * (z.2 i).val - 1| = cubePrismScale n z := hi.symm.trans hs.symm
  have hcoord : |2 * ((cubePrismRetract n z).2 i).val - 1| = 1 := by
    change |2 * (((2 * (z.2 i).val - 1) / cubePrismScale n z + 1) / 2) - 1| = 1
    have heq : 2 * (((2 * (z.2 i).val - 1) / cubePrismScale n z + 1) / 2) - 1 =
        (2 * (z.2 i).val - 1) / cubePrismScale n z := by ring
    rw [heq, abs_div, abs_of_pos hr, ha, div_self hr.ne']
  apply (cubeRadius_eq_one_iff n _).mp
  apply le_antisymm (cubeRadius_le_one n _)
  rw [← hcoord]
  exact cubeRadius_coordinate_le n _ i



theorem cubePrismRetract_image (n : ℕ)
    (z : unitInterval × (Fin (n + 1) → unitInterval)) :
    (cubePrismRetract n z).1 = 0 ∨
      (cubePrismRetract n z).2 ∈ Cube.boundary (Fin (n + 1)) := by
  rcases le_total (cubeRadius n z.2) (1 - z.1.val / 2) with h | h
  · exact Or.inl (cubePrismRetract_time_zero n z h)
  · exact Or.inr (cubePrismRetract_position_boundary n z h)


theorem cubePrismRetract_idempotent (n : ℕ)
    (z : unitInterval × (Fin (n + 1) → unitInterval)) :
    cubePrismRetract n (cubePrismRetract n z) = cubePrismRetract n z := by
  rcases cubePrismRetract_image n z with h | h
  · have heq : cubePrismRetract n z = (0, (cubePrismRetract n z).2) :=
      Prod.ext h rfl
    rw [heq]
    exact cubePrismRetract_bottom n _
  · exact cubePrismRetract_side n _ _ h

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/CubePrismImage.lean ======
