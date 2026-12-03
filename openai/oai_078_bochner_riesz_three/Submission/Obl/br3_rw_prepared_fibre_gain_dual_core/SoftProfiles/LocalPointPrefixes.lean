/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/LocalPointPrefixes.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.AffinePrefix
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CellPopulation
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalModel
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointPrefixes
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GridInterface

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalDegree

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid blockGrid_injective)
open Submission.Obl.br3_rw_multiscale_of_expansion
  (mesh mesh_pos mesh_window_factor cell cell_nonempty cell_subset card_eq_cells_mul_population)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
  (pointChart pointChart_apply pointOrigin pointChart_prefix_mul_le)

/-- The canonical point chart contracts each coordinate of the aligned
quarter-square chart. Arbitrary translations cause only four grid cells. -/
theorem canonical_chart_prefix_comparison (S : Finset Plane) {w r : ℝ}
    (hw : 0 < w) (hr : 0 < r) (hwr : 2 * w ≤ r) (o q : Plane) (N j : ℕ) :
    (((S.image (localPoint r q)).image (blockGrid N j)).card : ℝ) ≤
      4 * ((S.image (pointChart w o)).image (blockGrid N j)).card := by
  let a : Fin 2 → ℝ := ![2 * w / r, w / r]
  let b : Fin 2 → ℝ := ![(o 0 - q 0) / (2 * r), (o 1 - q 1) / (4 * r)]
  apply chart_prefix_comparison S (pointChart w o) (localPoint r q) a b
  · intro i
    fin_cases i
    · change 0 ≤ 2 * w / r
      positivity
    · change 0 ≤ w / r
      positivity
  · intro i
    fin_cases i
    · change 2 * w / r ≤ 1
      exact (div_le_one hr).mpr hwr
    · change w / r ≤ 1
      exact (div_le_one hr).mpr (by linarith)
  · intro x i
    rw [pointChart_apply]
    fin_cases i
    · change (x 0 - q 0) / (2 * r) =
        (2 * w / r) * ((x 0 - o 0) / (4 * w)) + (o 0 - q 0) / (2 * r)
      field_simp
      ring
    · change (x 1 - q 1) / (4 * r) =
        (w / r) * ((x 1 - o 1) / (4 * w)) + (o 1 - q 1) / (4 * r)
      field_simp
      ring

/-- Cancel the actual parent population in an occupied-count estimate. -/
theorem relative_count_from_parent {ρ w h η ψ d Z F : ℝ}
    (hρ : 0 < ρ) (hw : 0 < w) (hh : 0 < h) (hZ : 0 ≤ Z)
    (hparent : 1 ≤ ρ ^ (-η) * (2 * w) ^ d * F)
    (hcount : Z * F ≤ ρ ^ (-ψ) * (w * h) ^ (-d)) :
    Z ≤ (2 : ℝ) ^ d * ρ ^ (-(η + ψ)) * h ^ (-d) := by
  calc
    Z ≤ Z * (ρ ^ (-η) * (2 * w) ^ d * F) :=
      le_mul_of_one_le_right hZ hparent
    _ = (ρ ^ (-η) * (2 * w) ^ d) * (Z * F) := by ring
    _ ≤ (ρ ^ (-η) * (2 * w) ^ d) * (ρ ^ (-ψ) * (w * h) ^ (-d)) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hw.le,
        Real.mul_rpow hw.le hh.le,
        show -(η + ψ) = -η + -ψ by ring, Real.rpow_add hρ,
        Real.rpow_neg hw.le]
      field_simp

/-- An actual upper point bound and exact parent populations bound the
parent's occupied count from below, with its normalization kept intact. -/
theorem parent_mass_lower {ρ η d : ℝ} {N a : ℕ} {P : Finset Plane}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hρw : ρ ≤ 2 * mesh N a)
    (hNC : Nonconcentrated ρ d (ρ ^ (-η)) P)
    (hreg : ∀ x ∈ P, ∀ y ∈ P,
      (cell P (blockGrid N a) x).card = (cell P (blockGrid N a) y).card)
    {x : Plane} (hx : x ∈ P) :
    1 ≤ ρ ^ (-η) * (2 * mesh N a) ^ d * (P.image (blockGrid N a)).card := by
  have hC : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith)
  have hbound : ((cell P (blockGrid N a) x).card : ℝ) ≤
      ρ ^ (-η) * (2 * mesh N a) ^ d * P.card :=
    (Nat.cast_le.mpr (card_le_card (FlatLower.cell_subset_ball N a P x))).trans
      (hNC.count_le hC hd x (2 * mesh N a) hρw)
  have htotal : (P.card : ℝ) = ((P.image (blockGrid N a)).card : ℝ) *
      (cell P (blockGrid N a) x).card := by
    exact_mod_cast card_eq_cells_mul_population P (blockGrid N a) x hx (fun y hy => hreg y hy x hx)
  have hp : 0 < ((cell P (blockGrid N a) x).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (cell_nonempty hx))
  apply (mul_le_mul_iff_of_pos_right hp).mp
  rw [htotal] at hbound
  convert hbound using 1 <;> ring

/-- Global point prefixes and exact populations control the aligned
point chart AND its actual endpoint cardinality. -/
theorem aligned_point_prefix_bounds {N a k : ℕ} {ρ η ψ d : ℝ}
    {P S : Finset Plane} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hscale : mesh N (a + k) ≤ ρ / 4) (hρw : ρ ≤ 2 * mesh N a)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hNC : Nonconcentrated ρ d (ρ ^ (-η)) P)
    (hreg : ∀ j : ℕ, j ≤ a + k → ∀ x ∈ P, ∀ y ∈ P,
      (cell P (blockGrid N j) x).card = (cell P (blockGrid N j) y).card)
    (hprefix : ∀ j : ℕ, j ≤ a + k → ((P.image (blockGrid N j)).card : ℝ) ≤
      ρ ^ (-ψ) * (mesh N j) ^ (-d))
    {x : Plane} (hx : x ∈ P) (hS : S ⊆ cell P (blockGrid N a) x) :
    (∀ j : ℕ, j ≤ k →
      (((S.image (pointChart (mesh N a) (pointOrigin N a x))).image (blockGrid N j)).card : ℝ) ≤
        (2 : ℝ) ^ d * ρ ^ (-(η + ψ)) * (mesh N j) ^ (-d)) ∧
    (S.card : ℝ) ≤ (2 : ℝ) ^ d * ρ ^ (-(η + ψ)) * (mesh N k) ^ (-d) := by
  classical
  have hparent := parent_mass_lower hρ hρ1 hη hd hρw hNC (hreg a (by omega)) hx
  have hfactor j : mesh N (a + j) = mesh N a * mesh N j := by
    have hh := mesh_window_factor N a (a + j) (by omega)
    simpa only [Nat.add_sub_cancel_left] using hh
  constructor
  · intro j hj
    have hn := pointChart_prefix_mul_le N a j P S hx hS
      (fun y hy => hreg a (by omega) y hy x hx)
      (fun y hy => hreg (a + j) (by omega) y hy x hx)
    have hnR :
        (((S.image (pointChart (mesh N a) (pointOrigin N a x))).image (blockGrid N j)).card : ℝ) *
        (P.image (blockGrid N a)).card ≤ (P.image (blockGrid N (a + j))).card := by
      dsimp only [mesh]
      exact_mod_cast hn
    apply relative_count_from_parent hρ (mesh_pos N a) (mesh_pos N j) (Nat.cast_nonneg _) hparent
    exact hnR.trans (by simpa only [hfactor] using hprefix (a + j) (by omega))
  · have hPcap : (P.card : ℝ) ≤ ρ ^ (-ψ) * (mesh N (a + k)) ^ (-d) := by
      have hh := hprefix (a + k) le_rfl
      rw [card_image_of_injOn (blockGrid_injective N (a + k) ρ hρ hscale P hsep)] at hh
      exact hh
    have htotal : (P.card : ℝ) = ((P.image (blockGrid N a)).card : ℝ) *
        (cell P (blockGrid N a) x).card := by
      exact_mod_cast card_eq_cells_mul_population P (blockGrid N a) x hx
        (fun y hy => hreg a (by omega) y hy x hx)
    apply relative_count_from_parent hρ (mesh_pos N a) (mesh_pos N k) (Nat.cast_nonneg _) hparent
    calc
      (S.card : ℝ) * (P.image (blockGrid N a)).card ≤
          ((cell P (blockGrid N a) x).card : ℝ) * (P.image (blockGrid N a)).card :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hS)) (Nat.cast_nonneg _)
      _ = (P.card : ℝ) := by rw [htotal]; ring
      _ ≤ ρ ^ (-ψ) * (mesh N (a + k)) ^ (-d) := hPcap
      _ = _ := by rw [hfactor]

/-- Every subset of the original parent cell has an actual canonical
point chart with controlled prefixes at ALL binary levels. The displayed
block coefficient is independent of the depth and the chosen subset. -/
theorem local_point_all_prefixes {N a k : ℕ} {ρ η ψ d r : ℝ}
    {P S : Finset Plane} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hr : 0 < r) (hwr : 2 * mesh N a ≤ r)
    (hscale : mesh N (a + k) ≤ ρ / 4) (hρw : ρ ≤ 2 * mesh N a)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hNC : Nonconcentrated ρ d (ρ ^ (-η)) P)
    (hreg : ∀ j : ℕ, j ≤ a + k → ∀ x ∈ P, ∀ y ∈ P,
      (cell P (blockGrid N j) x).card = (cell P (blockGrid N j) y).card)
    (hprefix : ∀ j : ℕ, j ≤ a + k → ((P.image (blockGrid N j)).card : ℝ) ≤
      ρ ^ (-ψ) * (mesh N j) ^ (-d))
    {x : Plane} (hx : x ∈ P) (hS : S ⊆ cell P (blockGrid N a) x) :
    ∀ j : ℕ, (((S.image (localPoint r x)).image (blockGrid 1 j)).card : ℝ) ≤
      (4 * (2 : ℝ) ^ d * ((2 : ℝ) ^ N) ^ d) * ρ ^ (-(η + ψ)) * ((2 : ℝ) ^ j) ^ d := by
  classical
  obtain ⟨hblock, hsize⟩ := aligned_point_prefix_bounds hρ hρ1 hη hd hscale hρw hsep hNC hreg hprefix hx hS
  let C := 4 * (2 : ℝ) ^ d * ρ ^ (-(η + ψ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsizeS : (S.card : ℝ) ≤ (2 : ℝ) ^ d * ρ ^ (-(η + ψ)) * ((2 : ℝ) ^ (N * k)) ^ d := by
    simpa only [Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.mesh_rpow_eq, neg_neg] using hsize
  have hsizeNew : ((S.image (localPoint r x)).card : ℝ) ≤ C * ((2 : ℝ) ^ (N * k)) ^ d := by
    calc
      _ ≤ (S.card : ℝ) := Nat.cast_le.mpr card_image_le
      _ ≤ (2 : ℝ) ^ d * ρ ^ (-(η + ψ)) * ((2 : ℝ) ^ (N * k)) ^ d := hsizeS
      _ ≤ _ := by
        have hh := le_mul_of_one_le_left
          (show 0 ≤ (2 : ℝ) ^ d * ρ ^ (-(η + ψ)) * ((2 : ℝ) ^ (N * k)) ^ d by positivity)
          (by norm_num : (1 : ℝ) ≤ 4)
        convert hh using 1 <;> dsimp [C] <;> ring
  have hblockNew j (hj : j ≤ k) :
      (((S.image (localPoint r x)).image (blockGrid N j)).card : ℝ) ≤ C * ((2 : ℝ) ^ (N * j)) ^ d := by
    calc
      _ ≤ (4 : ℝ) * (((S.image (pointChart (mesh N a) (pointOrigin N a x))).image (blockGrid N j)).card : ℝ) :=
        canonical_chart_prefix_comparison S (mesh_pos N a) hr hwr (pointOrigin N a x) x N j
      _ ≤ 4 * ((2 : ℝ) ^ d * ρ ^ (-(η + ψ)) * (mesh N j) ^ (-d)) :=
        mul_le_mul_of_nonneg_left (hblock j hj) (by norm_num)
      _ = _ := by
        rw [Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.mesh_rpow_eq, neg_neg]
        dsimp [C]
        ring
  intro j
  have hh := block_to_bit_coefficient (S.image (localPoint r x)) hC hd hsizeNew hblockNew j
  convert hh using 1 <;> dsimp [C] <;> ring

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalDegree
