import Mathlib

namespace Submission.Obl.br3_rw_two_scale_projection_exclusion

open Finset

/-- A robust image lower bound inside original cells bounds the total
retained mass in cells that fail the image lower bound. -/
theorem bad_robust_cell_mass_le {X I J : Type*} [DecidableEq I] [DecidableEq J]
    (S F R : Finset X) (μ : X → ℝ) (cell : X → I) (f : X → J)
    {τ L : ℝ} (hτ : 0 ≤ τ) (hF : F ⊆ S) (hR : R ⊆ F)
    (hμ : ∀ x ∈ S, 0 ≤ μ x)
    (hrobust : ∀ i : I, 0 < ∑ x ∈ S.filter (fun x => cell x = i), μ x →
      ∀ Q : Finset X, Q ⊆ F.filter (fun x => cell x = i) →
      τ * (∑ x ∈ S.filter (fun x => cell x = i), μ x) ≤ ∑ x ∈ Q, μ x →
      L ≤ ((Q.image f).card : ℝ)) :
    (∑ x ∈ R.filter (fun x =>
      (((R.filter (fun y => cell y = cell x)).image f).card : ℝ) < L), μ x) ≤
        τ * (∑ x ∈ S, μ x) := by
  classical
  let B := R.filter (fun x =>
    (((R.filter (fun y => cell y = cell x)).image f).card : ℝ) < L)
  have hRS : R ⊆ S := hR.trans hF
  have hBS : B ⊆ S := (filter_subset _ _).trans hRS
  have hsplit : (∑ x ∈ B, μ x) =
      ∑ i ∈ S.image cell, ∑ x ∈ B.filter (fun x => cell x = i), μ x := by
    symm
    exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem cell (hBS hx)) μ
  rw [hsplit]
  calc
    (∑ i ∈ S.image cell, ∑ x ∈ B.filter (fun x => cell x = i), μ x) ≤
        ∑ i ∈ S.image cell, τ * (∑ x ∈ S.filter (fun x => cell x = i), μ x) := by
      apply sum_le_sum
      intro i hi
      have hm : 0 ≤ ∑ x ∈ S.filter (fun x => cell x = i), μ x :=
        sum_nonneg fun x hx => hμ x (mem_filter.mp hx).1
      have hsub : R.filter (fun x => cell x = i) ⊆
          S.filter (fun x => cell x = i) := filter_subset_filter _ hRS
      have hmass : (∑ x ∈ R.filter (fun x => cell x = i), μ x) ≤
          ∑ x ∈ S.filter (fun x => cell x = i), μ x :=
        sum_le_sum_of_subset_of_nonneg hsub
          (fun x hx _ => hμ x (mem_filter.mp hx).1)
      by_cases hbad : (((R.filter (fun x => cell x = i)).image f).card : ℝ) < L
      · have hn : (∑ x ∈ R.filter (fun x => cell x = i), μ x) ≤
            τ * (∑ x ∈ S.filter (fun x => cell x = i), μ x) := by
          rcases hm.eq_or_lt with hm0 | hmpos
          · rw [← hm0] at hmass ⊢
            simpa only [mul_zero] using hmass
          · apply le_of_lt
            by_contra hn
            have hcard := hrobust i hmpos (R.filter (fun x => cell x = i))
              (filter_subset_filter _ hR) (le_of_not_gt hn)
            exact (not_le_of_gt hbad) hcard
        exact (sum_le_sum_of_subset_of_nonneg
          (filter_subset_filter _ (filter_subset _ _))
          (fun x hx _ => hμ x (hRS (mem_filter.mp hx).1))).trans hn
      · have hempty : B.filter (fun x => cell x = i) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hxB, hxi⟩ := mem_filter.mp hx
          have hh := (mem_filter.mp hxB).2
          rw [hxi] at hh
          exact hbad hh
        rw [hempty, sum_empty]
        exact mul_nonneg hτ hm
    _ = τ * (∑ x ∈ S, μ x) := by
      rw [← mul_sum, sum_fiberwise_of_maps_to
        (fun x hx => mem_image_of_mem cell hx) μ]

end Submission.Obl.br3_rw_two_scale_projection_exclusion
