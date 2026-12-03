import Submission.Obl.br3_averaged_raw_chart_normalization.Geometry

set_option autoImplicit false

namespace Submission.Obl.br3_averaged_raw_chart_normalization

open Finset
open scoped Classical

noncomputable def rich (r u L : ℝ) (P Q : Finset Plane) (y : Plane) : Prop :=
  L ≤ ((((P ∩ Q).filter (fun x => cell r x = cell r y)).image (fine r u)).card : ℝ)

theorem rich_congr_cell (r u L : ℝ) (P Q : Finset Plane) {x y : Plane}
    (h : cell r x = cell r y) : rich r u L P Q x ↔ rich r u L P Q y := by
  unfold rich
  rw [h]

/-- A rich old cell supplies a rich refined cell on the same common point population. -/
theorem rich_cell_refines {σ t u L : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 < t) (hL : 0 < L) (Y P Q : Finset Plane) {y : Plane} (hy : y ∈ Y)
    (hrich : 2560*L ≤
      ((((P ∩ Q).filter (fun x => cell t x = cell t y)).image (fine t u)).card : ℝ)) :
    ∃ z ∈ nearCells t Y P, cell t z = cell t y ∧
      rich (t/16) (direction σ u) L ((nearCells t Y P).image (chart σ))
        (Q.image (chart σ)) (chart σ z) := by
  classical
  let S := (P ∩ Q).filter (fun x => cell t x = cell t y)
  let d := fun x => cell (t/16) (chart σ x)
  let f := fun x => fine (t/16) (direction σ u) (chart σ x)
  change 2560*L ≤ ((S.image (fine t u)).card : ℝ) at hrich
  have hS : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, image_empty, card_empty, Nat.cast_zero] at hrich
    linarith
  obtain ⟨z, hz, hmax⟩ := S.exists_max_image
    (fun x => ((S.filter (fun x' => d x' = d x)).image f).card) hS
  have hbound : ∀ c : Fin 2 → ℤ,
      (((S.filter (fun x => d x = c)).image f).card : ℝ) ≤
        (((S.filter (fun x => d x = d z)).image f).card : ℝ) := by
    intro c
    by_cases hc : (S.filter (fun x => d x = c)).Nonempty
    · obtain ⟨x, hx⟩ := hc
      have hh := hmax x (mem_filter.mp hx).1
      rw [(mem_filter.mp hx).2] at hh
      exact_mod_cast hh
    · rw [not_nonempty_iff_eq_empty.mp hc, image_empty, card_empty, Nat.cast_zero]
      positivity
  have hnew := br3_isotropic_grid_projections.image_card_le_of_fibers S f d hbound
  have hd : ((S.image d).card : ℝ) ≤ 512 := by
    apply le_trans _ (chart_cell_count hσ ht P (cell t y))
    exact_mod_cast card_le_card (image_subset_image (by
      intro x hx
      exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩))
  have hold := fine_chart_lower hσ ht (u := u) S
  have hlarge : L ≤ (((S.filter (fun x => d x = d z)).image f).card : ℝ) := by
    change 2560*L ≤ ((S.image (fine t u)).card : ℝ) at hrich
    change ((S.image (fine t u)).card : ℝ) ≤ 5 * ((S.image f).card : ℝ) at hold
    nlinarith [mul_le_mul_of_nonneg_left hd
      (show 0 ≤ (((S.filter (fun x => d x = d z)).image f).card : ℝ) by positivity)]
  have hnear (x : Plane) (hx : x ∈ S) : x ∈ nearCells t Y P := by
    apply mem_filter.mpr
    refine ⟨(mem_inter.mp (mem_filter.mp hx).1).1, ?_⟩
    rw [(mem_filter.mp hx).2]
    exact mem_image_of_mem _ hy
  refine ⟨z, hnear z hz, (mem_filter.mp hz).2, ?_⟩
  apply hlarge.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
  apply mem_image.mpr
  refine ⟨chart σ x, mem_filter.mpr ⟨?_, (mem_filter.mp hx).2⟩, rfl⟩
  apply mem_inter.mpr
  refine ⟨mem_image_of_mem _ (hnear x (mem_filter.mp hx).1), ?_⟩
  exact mem_image_of_mem _ (mem_inter.mp (mem_filter.mp (mem_filter.mp hx).1).1).2

end Submission.Obl.br3_averaged_raw_chart_normalization
