/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/ChargedLift.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PencilChart
import Submission.Obl.br3_rw_multiscale_of_expansion.Windows
import Submission.Obl.br3_rw_critical_endpoint.Cells
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Fragmentation

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_mono mesh_window_factor)

theorem cell_mesh_eq_pair (N k : ℕ) (l : Plane) :
    Submission.Obl.br3_rw_critical_endpoint.Boot.cell (mesh N k) l =
      (blockGrid N k l 0, blockGrid N k l 1) := by
  simp [Submission.Obl.br3_rw_critical_endpoint.Boot.cell, blockGrid, mesh,
    div_eq_mul_inv, mul_comm]

/-- Original fine line cells map to only boundedly many chart cells. The
fine mesh is the parent mesh times the relative window mesh. -/
theorem chart_cells_le_original_prefix (N a b : ℕ) (hab : a ≤ b)
    (o : Plane) (ho : |o 0| ≤ 1) (L : Finset Plane) :
    ((((L.image (pencilChart (mesh N a) o)).image
      (Submission.Obl.br3_rw_critical_endpoint.Boot.cell (mesh N (b - a)))).card : ℝ)) ≤
      49 * (L.image (blockGrid N b)).card := by
  classical
  rw [image_image]
  apply Submission.Obl.br3_isotropic_grid_projections.image_card_le_of_fibers
  intro c
  let S := L.filter (fun l => blockGrid N b l = c)
  have hdiam : ∀ l ∈ S.image (pencilChart (mesh N a) o),
      ∀ l' ∈ S.image (pencilChart (mesh N a) o), ∀ i : Fin 2,
      |l i - l' i| ≤ 1 / (2 : ℝ) ^ (N * (b - a)) := by
    intro v hv v' hv' i
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hv
    obtain ⟨l', hl', rfl⟩ := mem_image.mp hv'
    have hq := (mem_filter.mp hl).2.trans (mem_filter.mp hl').2.symm
    have h0 := (Submission.Obl.br3_rw_regularize.blockGrid_coordinate_close N b l l' hq 0).le
    have h1 := (Submission.Obl.br3_rw_regularize.blockGrid_coordinate_close N b l l' hq 1).le
    change |l 0 - l' 0| ≤ mesh N b at h0
    change |l 1 - l' 1| ≤ mesh N b at h1
    have hmesh : mesh N b = mesh N a * mesh N (b - a) := mesh_window_factor N a b hab
    have hscale : mesh N b ≤ mesh N (b - a) := mesh_mono N (Nat.sub_le b a)
    fin_cases i
    · change |pencilChart (mesh N a) o l 0 - pencilChart (mesh N a) o l' 0| ≤ mesh N (b - a)
      exact h0.trans hscale
    · change |pencilChart (mesh N a) o l 1 - pencilChart (mesh N a) o l' 1| ≤ mesh N (b - a)
      have heq : pencilChart (mesh N a) o l 1 - pencilChart (mesh N a) o l' 1 =
          ((l 1 - l' 1) + (l 0 - l' 0) * o 0) / (4 * mesh N a) := by
        rw [pencilChart_one, pencilChart_one]
        ring
      have hden : 0 < 4 * mesh N a := mul_pos (by norm_num) (mesh_pos N a)
      rw [heq, abs_div, abs_of_pos hden]
      apply (div_le_iff₀ hden).mpr
      have hp : |(l 0 - l' 0) * o 0| ≤ mesh N b := by
        rw [abs_mul]
        simpa only [mul_one] using mul_le_mul h0 ho (abs_nonneg _) (mesh_pos N b).le
      have hh := abs_add_le (l 1 - l' 1) ((l 0 - l' 0) * o 0)
      nlinarith [mesh_pos N b]
  have hgrid := grid_image_card_of_coordinate_diameter N (b - a)
    (S.image (pencilChart (mesh N a) o)) (A := 1) (by norm_num) hdiam
  have hgrid' : (((S.image (pencilChart (mesh N a) o)).image
      (blockGrid N (b - a))).card : ℝ) ≤ 49 := by
    simpa only [show ((2 : ℝ) * 1 + 5) ^ 2 = 49 by norm_num] using hgrid
  let pair : (Fin 2 → ℤ) → ℤ × ℤ := fun c => (c 0, c 1)
  have heq : (S.image (fun l =>
      Submission.Obl.br3_rw_critical_endpoint.Boot.cell (mesh N (b - a))
        (pencilChart (mesh N a) o l))) =
      (((S.image (pencilChart (mesh N a) o)).image (blockGrid N (b - a))).image pair) := by
    simp only [image_image]
    congr 1
    funext l
    exact cell_mesh_eq_pair N (b - a) _
  change ((S.image (fun l =>
    Submission.Obl.br3_rw_critical_endpoint.Boot.cell (mesh N (b - a))
      (pencilChart (mesh N a) o l))).card : ℝ) ≤ 49
  rw [heq]
  exact (Nat.cast_le.mpr card_image_le).trans hgrid'

/-- Every distinct original line label in the union pays its original
attached-pencil population once. This imports the accepted heavy-label lift. -/
theorem original_prefix_population_lift (N b : ℕ) (p : ℝ)
    (P : Finset Plane) (T : Plane → Finset Plane)
    (hpop : ∀ x ∈ P, ∀ l ∈ T x,
      p ≤ (((T x).filter (fun l' => blockGrid N b l' = blockGrid N b l)).card : ℝ)) :
    p * ((P.biUnion T).image (blockGrid N b)).card ≤ ((P.biUnion T).card : ℝ) := by
  classical
  have hh := Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.heavy_label_union_lift
    P T (fun x => (T x).image (blockGrid N b)) (blockGrid N b) p (by
      intro x hx c hc
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hc
      exact hpop x hx l hl)
  have heq : P.biUnion (fun x => (T x).image (blockGrid N b)) =
      (P.biUnion T).image (blockGrid N b) := by
    ext c
    simp only [mem_biUnion, mem_image]
    aesop
  rwa [heq] at hh

/-- Lift one local chart-cell estimate while keeping the actual original
fine-cell population. In particular a later use with local mass `m/p_k`
retains the scale-shift factor `p_b/p_k` explicitly. -/
theorem charged_chart_lift (N a b : ℕ) (hab : a ≤ b) (o : Plane) (ho : |o 0| ≤ 1)
    (P S : Finset Plane) (T : Plane → Finset Plane) (hSP : S ⊆ P)
    {G p : ℝ} (hp : 0 ≤ p)
    (hpop : ∀ x ∈ P, ∀ l ∈ T x,
      p ≤ (((T x).filter (fun l' => blockGrid N b l' = blockGrid N b l)).card : ℝ))
    (hlocal : G ≤ ((((S.biUnion T).image (pencilChart (mesh N a) o)).image
      (Submission.Obl.br3_rw_critical_endpoint.Boot.cell (mesh N (b - a)))).card : ℝ)) :
    G * p ≤ 49 * ((P.biUnion T).card : ℝ) := by
  classical
  have hsub : (S.biUnion T).image (blockGrid N b) ⊆ (P.biUnion T).image (blockGrid N b) := by
    apply image_subset_image
    intro l hl
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    exact mem_biUnion.mpr ⟨x, hSP hx, hl⟩
  have hcount := chart_cells_le_original_prefix N a b hab o ho (S.biUnion T)
  have hmass := original_prefix_population_lift N b p P T hpop
  calc
    G * p ≤ (49 * (((S.biUnion T).image (blockGrid N b)).card : ℝ)) * p :=
      mul_le_mul_of_nonneg_right (hlocal.trans hcount) hp
    _ ≤ (49 * (((P.biUnion T).image (blockGrid N b)).card : ℝ)) * p := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) (by norm_num)) hp
    _ = 49 * (p * (((P.biUnion T).image (blockGrid N b)).card : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by norm_num)

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
