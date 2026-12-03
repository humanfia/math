-- Adapted from this LOT tree, o250 session x1221, commit 0adf69f7.
-- Source: Submission/Obl/hs304_translated_region_contraction/GlobalCutoff.lean.
import Submission.Obl.hs304_supported_global_region_contraction.CenteredSphere

set_option autoImplicit false

namespace Submission.Obl.hs304_supported_global_region_contraction

open Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs

noncomputable section

/-- All functionals occurring in one of the positive intersections. -/
def activeIndices {k : ℕ} (F : Finset (Finset (Fin k))) : Finset (Fin k) :=
  F.biUnion id

/-- A continuous global cutoff equal to one on the positive region and zero
at the antipode of its center. Each summand uses only a fixed scalar division. -/
def regionCutoff {n k : ℕ}
    (l : Fin k → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (F : Finset (Finset (Fin k))) (c : (TestSpace.sphere n).top)
    (x : (TestSpace.sphere n).top) : ℝ :=
  min 1 (∑ i ∈ activeIndices F, max 0 (1 + l i x.val / l i c.val))

theorem regionCutoff_nonneg {n k : ℕ}
    (l : Fin k → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (F : Finset (Finset (Fin k))) (c x : (TestSpace.sphere n).top) :
    0 ≤ regionCutoff l F c x :=
  le_min zero_le_one (Finset.sum_nonneg (fun _ _ => le_max_left _ _))

theorem regionCutoff_le_one {n k : ℕ}
    (l : Fin k → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (F : Finset (Finset (Fin k))) (c x : (TestSpace.sphere n).top) :
    regionCutoff l F c x ≤ 1 := min_le_left _ _

theorem regionCutoff_continuous {n k : ℕ}
    (l : Fin k → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (F : Finset (Finset (Fin k))) (c : (TestSpace.sphere n).top) :
    Continuous (regionCutoff l F c) := by
  unfold regionCutoff
  fun_prop

theorem regionCutoff_eq_one {n k : ℕ}
    (l : Fin k → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (F : Finset (Finset (Fin k))) (c : (TestSpace.sphere n).top)
    (hF : ∀ t ∈ F, t.Nonempty) (hc : ∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val)
    (x : (TestSpace.sphere n).top) (hx : x ∈ positiveRegion n l F) :
    regionCutoff l F c x = 1 := by
  classical
  obtain ⟨t, ht, hx⟩ := hx
  obtain ⟨i, hi⟩ := hF t ht
  have hpos : 0 < l i x.val / l i c.val := div_pos (hx i hi) (hc t ht i hi)
  apply min_eq_left
  calc
    1 ≤ max 0 (1 + l i x.val / l i c.val) :=
      (by linarith : 1 ≤ 1 + l i x.val / l i c.val).trans (le_max_right _ _)
    _ ≤ ∑ j ∈ activeIndices F, max 0 (1 + l j x.val / l j c.val) :=
      Finset.single_le_sum
        (f := fun j : Fin k => max 0 (1 + l j x.val / l j c.val))
        (s := activeIndices F) (a := i) (fun _ _ => le_max_left _ _)
        (Finset.mem_biUnion.mpr ⟨t, ht, hi⟩)

theorem regionCutoff_antipode {n k : ℕ}
    (l : Fin k → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (F : Finset (Finset (Fin k))) (c : (TestSpace.sphere n).top)
    (hc : ∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val)
    (x : (TestSpace.sphere n).top) (hx : x.val = -c.val) :
    regionCutoff l F c x = 0 := by
  have hsum : (∑ i ∈ activeIndices F, max 0 (1 + l i x.val / l i c.val)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.mp hi
    simp [hx, (hc t ht i hit).ne']
  simp only [regionCutoff, hsum, min_eq_right zero_le_one]

end
end Submission.Obl.hs304_supported_global_region_contraction
