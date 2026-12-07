import Submission.Lib.BR3CellCollision.Coarse
import Submission.Lib.BR3TwoSided.Repair

/-! Adapted from: here:o161
Small original point cells carry little original collision. -/

namespace Submission.Lib.BR3CellCollision

open Submission.Lib.BR3TwoSided
open scoped BigOperators

/-- The original mass of any family of small occupied cells is bounded using
the TOTAL occupied-cell covering estimate. No cell lower bound is assumed. -/
theorem Lower.small_cells_mass {ρ η d a α : ℝ} {P : Finset Plane} {J : Finset (ℤ × ℤ)}
    (hL : Lower ρ η d P) (hP : P.Nonempty) (hρ : 0 < ρ)
    (hρa : ρ ≤ a) (ha1 : a ≤ 1) (hα : 0 ≤ α) (hJ : J ⊆ P.image (cells a))
    (hsmall : ∀ c ∈ J, ((P.filter (fun x => cells a x = c)).card : ℝ) ≤
      α * a ^ d * P.card) :
    (∑ c ∈ J, ((P.filter (fun x => cells a x = c)).card : ℝ) / P.card) ≤
      9 * ρ ^ (-η) * α := by
  classical
  have hp : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hcover := hL.occupied_cells hP hρ hρa ha1
  have hpow : 0 < ρ ^ η := Real.rpow_pos_of_pos hρ _
  have hcov : ((P.image (cells a)).card : ℝ) * a ^ d ≤ 9 * ρ ^ (-η) := by
    apply (mul_le_mul_iff_right₀ hpow).mp
    calc
      ρ ^ η * (((P.image (cells a)).card : ℝ) * a ^ d) =
          ((P.image (cells a)).card : ℝ) * (ρ ^ η * a ^ d) := by ring
      _ ≤ 9 := hcover
      _ = ρ ^ η * (9 * ρ ^ (-η)) := by
        rw [Real.rpow_neg hρ.le]
        field_simp
  have hc (c : ℤ × ℤ) (hc : c ∈ J) :
      ((P.filter (fun x => cells a x = c)).card : ℝ) / P.card ≤ α * a ^ d :=
    (div_le_iff₀ hp).mpr (hsmall c hc)
  calc
    _ ≤ ∑ _c ∈ J, α * a ^ d := Finset.sum_le_sum hc
    _ = (J.card : ℝ) * (α * a ^ d) := by simp
    _ ≤ ((P.image (cells a)).card : ℝ) * (α * a ^ d) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hJ))
        (mul_nonneg hα (Real.rpow_nonneg (hρ.trans_le hρa).le d))
    _ = α * (((P.image (cells a)).card : ℝ) * a ^ d) := by ring
    _ ≤ α * (9 * ρ ^ (-η)) := mul_le_mul_of_nonneg_left hcov hα
    _ = _ := by ring

/-- Deleting small source point cells loses little averaged ORIGINAL slope
collision. The source tolerance is chosen only after the scale exponent. -/
theorem Configuration.small_cells_collision {ρ η s d a h α : ℝ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane} {J : Finset (ℤ × ℤ)}
    (hC : Configuration ρ η s d P m T) (hL : Lower ρ η d P)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s) (hs2 : s ≤ 2)
    (hρa : ρ ≤ a) (ha1 : a ≤ 1) (hρh : ρ ≤ h) (hα : 0 ≤ α)
    (hJ : J ⊆ P.image (cells a))
    (hsmall : ∀ c ∈ J, ((P.filter (fun x => cells a x = c)).card : ℝ) ≤
      α * a ^ d * P.card) :
    (∑ c ∈ J, (((P.filter (fun x => cells a x = c)).card : ℝ) / P.card) *
      slopeCollision h (P.filter (fun x => cells a x = c)) m T) ≤
      144 * ρ ^ (-2 * η) * α * h ^ s := by
  classical
  have hp : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hC.1.card_pos
  have hh : 0 < h := hρ.trans_le hρh
  have hmass := Submission.Lib.BR3CellCollision.Lower.small_cells_mass hL hC.1 hρ hρa ha1 hα hJ hsmall
  have hcap (c : ℤ × ℤ) (hc : c ∈ J) :
      slopeCollision h (P.filter (fun x => cells a x = c)) m T ≤
        16 * ρ ^ (-η) * h ^ s := by
    obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (hJ hc)
    exact Submission.Lib.BR3CellCollision.Configuration.slope_collision_at_le hC hρ hρ1 hη hs hs2 hρh
      (Finset.filter_subset _ _) ⟨x, Finset.mem_filter.mpr ⟨hx, hxc⟩⟩
  calc
    _ ≤ ∑ c ∈ J, (((P.filter (fun x => cells a x = c)).card : ℝ) / P.card) *
        (16 * ρ ^ (-η) * h ^ s) := by
      apply Finset.sum_le_sum
      intro c hc
      exact mul_le_mul_of_nonneg_left (hcap c hc) (by positivity)
    _ = (∑ c ∈ J, ((P.filter (fun x => cells a x = c)).card : ℝ) / P.card) *
        (16 * ρ ^ (-η) * h ^ s) := by rw [Finset.sum_mul]
    _ ≤ (9 * ρ ^ (-η) * α) * (16 * ρ ^ (-η) * h ^ s) :=
      mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = _ := by
      have hp : ρ ^ (-η) * ρ ^ (-η) = ρ ^ (-2 * η) := by
        rw [← Real.rpow_add hρ]
        congr 1
        ring
      calc
        _ = 144 * (ρ ^ (-η) * ρ ^ (-η)) * α * h ^ s := by ring
        _ = _ := by rw [hp]

end Submission.Lib.BR3CellCollision
