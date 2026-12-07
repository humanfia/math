-- Packaged from this workspace: x0114-sampling_lib, commit 537c09190a12, Submission/Lib/BR3Sampling/Packing.lean.
import Submission.Lib.BR3AffineGain.SamplingCore.PointGrid

/-! Adapted from: here:o005 -/

namespace Submission.Lib.BR3AffineGain.SamplingCore

open Submission.Lib.BR3Incidence

/-- A separated population in the bounded planar chart has polynomial size. -/
theorem plane_card_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (P : Finset Plane) (hb : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) :
    (P.card : ℝ) ≤ 64 / ρ ^ 2 := by
  classical
  have hinj : Set.InjOn (Submission.Lib.BR3AffineGain.SamplingCore.pointCell (ρ / 2))
      (P : Set Plane) := by
    intro x hx y hy hxy
    by_contra hne
    have h := Submission.Lib.BR3AffineGain.SamplingCore.pointCell_close
      (by positivity : 0 < ρ / 2) hxy
    linarith [hsep x hx y hy hne]
  calc
    (P.card : ℝ) = (P.image (Submission.Lib.BR3AffineGain.SamplingCore.pointCell (ρ / 2))).card := by
      rw [Finset.card_image_of_injOn hinj]
    _ ≤ 16 / (ρ / 2) ^ 2 :=
      Submission.Lib.BR3AffineGain.SamplingCore.pointCell_card (by positivity)
        (by linarith) P hb
    _ = _ := by ring

/-- The whole line union has polynomial size, even before global separation. -/
theorem line_union_card_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {P : Finset Plane} {T : Plane → Finset Plane}
    (hPb : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPs : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hTb : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hTs : ∀ x ∈ P, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') :
    ((P.biUnion T).card : ℝ) ≤ 4096 / ρ ^ 4 := by
  classical
  calc
    ((P.biUnion T).card : ℝ) ≤ ∑ x ∈ P, ((T x).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ x ∈ P, 64 / ρ ^ 2 := Finset.sum_le_sum fun x hx =>
      plane_card_le hρ hρ1 _ (hTb x hx) (hTs x hx)
    _ = (P.card : ℝ) * (64 / ρ ^ 2) := by simp
    _ ≤ (64 / ρ ^ 2) * (64 / ρ ^ 2) :=
      mul_le_mul_of_nonneg_right (plane_card_le hρ hρ1 P hPb hPs) (by positivity)
    _ = _ := by ring

/-- Normalized parameter nonconcentration controls arbitrary slope intervals
within one incident bush. -/
theorem slope_interval_count_le {ρ s C : ℝ} {T : Finset Plane} {x : Plane}
    (hρ : 0 < ρ) (hs : 0 ≤ s) (hC : 1 ≤ C)
    (hx : |x 0| ≤ 1) (hinc : ∀ l ∈ T, |residual x l| ≤ ρ)
    (hNC : Nonconcentrated ρ s C T) (u v : ℝ) :
    ((T.filter (fun l => u ≤ l 0 ∧ l 0 ≤ v)).card : ℝ) ≤
      C * (4 * max ρ |v - u|) ^ s * T.card := by
  classical
  let F := T.filter (fun l => u ≤ l 0 ∧ l 0 ≤ v)
  let q := max ρ |v - u|
  have hqρ : ρ ≤ q := le_max_left _ _
  have hqpos : 0 < q := hρ.trans_le hqρ
  by_cases hF : F.Nonempty
  · obtain ⟨l₀, hl₀⟩ := hF
    obtain ⟨hl₀T, hu₀, hv₀⟩ := Finset.mem_filter.mp hl₀
    have hsub : F ⊆ T.filter (fun l => dist l l₀ ≤ 4 * q) := by
      intro l hl
      obtain ⟨hlT, hu, hv⟩ := Finset.mem_filter.mp hl
      have ha : |l 0 - l₀ 0| ≤ q := by
        apply abs_le.mpr
        have hw : |v - u| ≤ q := le_max_right _ _
        have huv : v - u ≤ |v - u| := le_abs_self _
        constructor <;> linarith
      have hi := incident_intercept_bound hx (hinc l hlT) (hinc l₀ hl₀T)
      exact Finset.mem_filter.mpr ⟨hlT, by linarith [plane_dist_le l l₀]⟩
    exact (show (F.card : ℝ) ≤ (T.filter (fun l => dist l l₀ ≤ 4 * q)).card by
      exact_mod_cast Finset.card_le_card hsub).trans
        (hNC.count_le hC hs l₀ _ (by linarith))
  · have hzero : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change (F.card : ℝ) ≤ _
    rw [hzero, Finset.card_empty, Nat.cast_zero]
    positivity

end Submission.Lib.BR3AffineGain.SamplingCore
