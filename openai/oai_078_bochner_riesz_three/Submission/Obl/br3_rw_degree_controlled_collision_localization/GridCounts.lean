import Submission.Obl.br3_rw_degree_controlled_collision_localization.MappedCover
import Submission.Obl.br3_rw_two_scale_projection_exclusion.Geometry

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

open Submission.Lib.BR3TwoSided (cells)
open scoped BigOperators

/-- Comparison of two arbitrary floor meshes, with their ratio explicit. -/
theorem cells_compare {r R K : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hK : 0 ≤ K) (hRr : R ≤ K * r) (S : Finset Plane) :
    ((S.image (cells r)).card : ℝ) ≤
      (2 * K + 5) ^ 2 * (S.image (cells R)).card := by
  classical
  apply Submission.Obl.br3_isotropic_grid_projections.image_card_le_of_fibers
    S (cells r) (cells R)
  intro c
  let Q := S.filter (fun x => cells R x = c)
  have hcoord (j : Fin 2) :
      ((Q.image (fun x => ⌊x j / r⌋)).card : ℝ) ≤ 2 * K + 5 := by
    apply Submission.Obl.br3_rw_two_scale_projection_exclusion.floor_image_card_of_diameter
      Q (fun x => x j / r) hK
    intro x hx y hy
    have hc : cells R x = cells R y :=
      (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    have hxy : |x j - y j| ≤ R := by
      fin_cases j
      · exact (Submission.Lib.BR3TwoSided.Cells.coord_close_of_cell_eq hR hc).1.le
      · exact (Submission.Lib.BR3TwoSided.Cells.coord_close_of_cell_eq hR hc).2.le
    rw [← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    exact hxy.trans hRr
  have hsub : Q.image (cells r) ⊆
      (Q.image (fun x => ⌊x 0 / r⌋)) ×ˢ (Q.image (fun x => ⌊x 1 / r⌋)) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
  calc
    _ ≤ (((Q.image (fun x => ⌊x 0 / r⌋)) ×ˢ
        (Q.image (fun x => ⌊x 1 / r⌋))).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ = ((Q.image (fun x => ⌊x 0 / r⌋)).card : ℝ) *
        (Q.image (fun x => ⌊x 1 / r⌋)).card := by
      rw [Finset.card_product, Nat.cast_mul]
    _ ≤ (2 * K + 5) * (2 * K + 5) :=
      mul_le_mul (hcoord 0) (hcoord 1) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

/-- A separated population has bounded multiplicity in each cell at its
separation scale. -/
theorem separated_card_le_cells {δ : ℝ} (hδ : 0 < δ) (S : Finset Plane)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) :
    (S.card : ℝ) ≤ 400 * (S.image (cells δ)).card := by
  classical
  apply Submission.Obl.br3_isotropic_grid_projections.card_le_of_fibers
    S (cells δ)
  intro c
  by_cases hc : (S.filter (fun x => cells δ x = c)).Nonempty
  · obtain ⟨x, hx⟩ := hc
    have hsub : S.filter (fun y => cells δ y = c) ⊆
        S.filter (fun y => dist y x ≤ 2 * δ) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
        (Submission.Lib.BR3TwoSided.Cells.dist_lt_of_cell_eq hδ
          ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx).2.symm)).le⟩
    have hb := Submission.Lib.BR3TwoSided.Packing.separated_ball_card hδ
      (by linarith : δ ≤ 2 * δ) S hsep x
    have he : (2 * δ / δ) ^ 2 = (4 : ℝ) := by field_simp; norm_num
    rw [he] at hb
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hc, Finset.card_empty, Nat.cast_zero]
    norm_num

/-- A lower-population source controls covers of an approximate image. The
two maps may differ, so target representatives need not belong to the image. -/
theorem approximate_image_cover {ρ η s δ : ℝ} {T S : Finset Plane}
    (F G : Plane → Plane) (hρ : 0 < ρ) (hδ : 0 < δ) (hρδ : ρ ≤ δ)
    (hT : T.Nonempty) (hL : Submission.Lib.BR3TwoSided.Lower ρ η s T)
    (hS : S ⊆ T.image F)
    (hmap : ∀ r : ℝ, δ ≤ r → r ≤ 1 →
      ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ r → dist (F x) (G y) ≤ 4 * r) :
    ∀ r : ℝ, δ ≤ r → r ≤ 1 →
      ((S.image (cells r)).card : ℝ) * (ρ ^ η * r ^ s) ≤ 1521 := by
  classical
  intro r hδr hr1
  have hr : 0 < r := hδ.trans_le hδr
  have hb := occupied_mapped_cells F G (by positivity : 0 < 4 * r)
    hρ (hρδ.trans hδr) hr1 hT hL (Finset.Subset.refl T)
      (hmap r hδr hr1)
  have hc := cells_compare hr (by positivity : 0 < 4 * r)
    (by norm_num : (0 : ℝ) ≤ 4) (le_refl (4 * r)) S
  have hs : ((S.image (cells (4 * r))).card : ℝ) ≤
      ((T.image (fun x => cells (4 * r) (F x))).card : ℝ) := by
    have hc : ((S.image (cells (4 * r))).card : ℝ) ≤
        (((T.image F).image (cells (4 * r))).card : ℝ) :=
      Nat.cast_le.mpr
        (Finset.card_le_card (Finset.image_subset_image (f := cells (4 * r)) hS))
    simpa only [Finset.image_image, Function.comp_def] using hc
  have hp : 0 ≤ ρ ^ η * r ^ s := by positivity
  norm_num at hc
  calc
    _ ≤ (169 * (S.image (cells (4 * r))).card) * (ρ ^ η * r ^ s) :=
      mul_le_mul_of_nonneg_right hc hp
    _ ≤ (169 * (T.image (fun x => cells (4 * r) (F x))).card) *
        (ρ ^ η * r ^ s) := by gcongr
    _ = 169 * (((T.image (fun x => cells (4 * r) (F x))).card : ℝ) *
        (ρ ^ η * r ^ s)) := by ring
    _ ≤ 169 * 9 := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by norm_num

end Submission.Obl.br3_rw_degree_controlled_collision_localization
