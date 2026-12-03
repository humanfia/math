-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part25.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part24

/-! Furstenberg bush estimate: dependency-ordered adaptation of accepted LOT code.
Each declaration keeps its exact returned provenance. The namespaces are owned
by this obligation. Simp registrations are local; decidability helpers are
transparent abbreviations. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

noncomputable section WZAdaptation
attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_zero Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_zero Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.rot_zero
-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.frame_rot_norm, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WideStripPacking.lean:62-66, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half (exists_maximal_pairwise)

private lemma frame_rot_norm (e : E2) : ‖rot e‖ = ‖e‖ := by
  have h := norm_sq_coords (rot e)
  have h' := norm_sq_coords e
  simp only [rot_zero, rot_one, neg_sq] at h
  nlinarith [norm_nonneg (rot e), norm_nonneg e]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.frame_rot_orthogonal, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WideStripPacking.lean:68-71, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half (exists_maximal_pairwise)

private lemma frame_rot_orthogonal (e : E2) : inner ℝ e (rot e) = 0 := by
  rw [inner_coords]
  simp only [rot_zero, rot_one]
  ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.close_orthogonal_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WideStripPacking.lean:73-81, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half (exists_maximal_pairwise)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

private lemma close_orthogonal_bound {e v u : E2} {w : ℝ}
    (hu : ‖u‖ = 1) (hvu : inner ℝ v u = 0) (hclose : dist e v < w) :
    |inner ℝ e u| < w := by
  have hid : inner ℝ e u = inner ℝ (e - v) u := by rw [inner_sub_left, hvu, sub_zero]
  rw [hid]
  calc
    |inner ℝ (e - v) u| ≤ ‖e - v‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ = dist e v := by rw [hu, mul_one, dist_eq_norm]
    _ < w := hclose

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.unoriented_angle_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WideStripPacking.lean:83-88, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half (exists_maximal_pairwise)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

private lemma unoriented_angle_bound {e v u : E2} {w : ℝ}
    (hu : ‖u‖ = 1) (hvu : inner ℝ v u = 0)
    (hclose : dist e v < w ∨ dist e (-v) < w) : |inner ℝ e u| < w := by
  rcases hclose with hp | hn
  · exact close_orthogonal_bound hu hvu hp
  · exact close_orthogonal_bound hu (by rw [inner_neg_left, hvu, neg_zero]) hn

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.close_offset_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WideStripPacking.lean:90-102, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half (exists_maximal_pairwise)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

private lemma close_offset_bound {x e v : E2} {w : ℝ} (hx : ‖x‖ ≤ 8)
    (hbase : |inner ℝ x v| < w) (hclose : dist e v < w) :
    |inner ℝ x e| < 9 * w := by
  have hid : inner ℝ x e = inner ℝ x v + inner ℝ x (e - v) := by
    rw [inner_sub_right]
    ring
  have herr : |inner ℝ x (e - v)| < 8 * w := by
    calc
      |inner ℝ x (e - v)| ≤ ‖x‖ * ‖e - v‖ := abs_real_inner_le_norm _ _
      _ ≤ 8 * ‖e - v‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ < 8 * w := by rw [← dist_eq_norm]; linarith
  rw [hid]
  exact (abs_add_le _ _).trans_lt (by linarith)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.unoriented_offset_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WideStripPacking.lean:104-109, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half (exists_maximal_pairwise)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

private lemma unoriented_offset_bound {x e v : E2} {w : ℝ} (hx : ‖x‖ ≤ 8)
    (hbase : |inner ℝ x v| < w)
    (hclose : dist e v < w ∨ dist e (-v) < w) : |inner ℝ x e| < 9 * w := by
  rcases hclose with hp | hn
  · exact close_offset_bound hx hbase hp
  · exact close_offset_bound hx (by simpa only [inner_neg_right, abs_neg] using hbase) hn

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.wide_frame_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WideStripPacking.lean:15-60, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half (exists_maximal_pairwise)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A framed strip count with separate incidence width and label separation. -/
theorem wide_frame_count {u y : E2} {r a w : ℝ} (hu : ‖u‖ = 1)
    (hr : 0 < r) (ha : 0 ≤ a) (hw : 0 ≤ w)
    (J : Finset (E2 × E2)) (hsep : (J : Set (E2 × E2)).Pairwise (StripSep r))
    (hJ : ∀ j ∈ J, ‖j.2‖ = 1 ∧ ‖y - j.1‖ ≤ 8 ∧
      (inner ℝ j.2 u) ^ 2 ≤ 1 / 2 ∧ |inner ℝ j.2 u| ≤ a ∧
      |inner ℝ (y - j.1) j.2| ≤ w) :
    (J.card : ℝ) ≤ 2 * (64 * a / r + 2) * (4 * w / r + 2) := by
  classical
  let box : Finset (ℤ × ℤ × ℤ) := Finset.Icc 0 1 ×ˢ
    (Finset.Icc ⌊-(32 * a / r)⌋ ⌊32 * a / r⌋ ×ˢ
      Finset.Icc ⌊-(2 * w / r)⌋ ⌊2 * w / r⌋)
  have hmaps : Set.MapsTo (stripCode u y (r / 32) (r / 2)) (↑J) (↑box) := by
    intro j hj
    obtain ⟨_, _, _, hangle, hoff⟩ := hJ j hj
    simp only [box, stripCode, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩,
      ⟨Int.floor_le_floor ?_, Int.floor_le_floor ?_⟩,
      ⟨Int.floor_le_floor ?_, Int.floor_le_floor ?_⟩⟩
    · apply (le_div_iff₀ (by positivity : 0 < r / 32)).mpr
      field_simp
      nlinarith [(abs_le.mp hangle).1]
    · apply (div_le_iff₀ (by positivity : 0 < r / 32)).mpr
      field_simp
      nlinarith [(abs_le.mp hangle).2]
    · apply (le_div_iff₀ (by positivity : 0 < r / 2)).mpr
      field_simp
      nlinarith [(abs_le.mp hoff).1]
    · apply (div_le_iff₀ (by positivity : 0 < r / 2)).mpr
      field_simp
      nlinarith [(abs_le.mp hoff).2]
  have hinj := stripCode_injOn hu (show 0 < r / 32 by positivity)
    (show 0 < r / 2 by positivity) (by linarith) hsep
    (fun j hj => ⟨(hJ j hj).1, (hJ j hj).2.1, (hJ j hj).2.2.1⟩)
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  have ha' := card_Icc_floor_le (show 0 ≤ 32 * a / r by positivity)
  have hw' := card_Icc_floor_le (show 0 ≤ 2 * w / r by positivity)
  have hbox : (box.card : ℝ) ≤ 2 * (64 * a / r + 2) * (4 * w / r + 2) := by
    simp only [box, Finset.card_product]
    push_cast
    have h01 : ((Finset.Icc (0 : ℤ) 1).card : ℝ) = 2 := by norm_num
    rw [h01]
    have hmul := mul_le_mul ha' hw' (Nat.cast_nonneg _)
      (show 0 ≤ 2 * (32 * a / r) + 2 by positivity)
    convert mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> ring
  exact (Nat.cast_le.mpr hcard).trans hbox

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.strip_neighbor_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WideStripPacking.lean:111-159, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half (exists_maximal_pairwise)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The neighbors excluded by a coarse separation condition have bounded
cardinality inside a finer separated family. Both orders of `StripSep` are kept. -/
theorem strip_neighbor_count {r w : ℝ} (hr : 0 < r) (hw : 0 < w) (hw2 : w ≤ 1 / 2)
    (J : Finset (E2 × E2)) (hJ : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hsep : (J : Set (E2 × E2)).Pairwise (StripSep r))
    {k : E2 × E2} (hk : k ∈ J) :
    ((J.filter (fun j => ¬ StripSep w j k ∨ ¬ StripSep w k j)).card : ℝ) ≤
      2 * (64 * w / r + 2) * (36 * w / r + 2) := by
  classical
  let F := J.filter fun j => ¬ StripSep w j k ∨ ¬ StripSep w k j
  have hu : ‖rot k.2‖ = 1 := by rw [frame_rot_norm, (hJ k hk).2]
  have hb := wide_frame_count (y := k.1) (u := rot k.2) hu hr hw.le
    (show 0 ≤ 9 * w by positivity) F
    (hsep.mono (Finset.filter_subset _ _)) (by
      intro j hj
      obtain ⟨hjJ, hnear⟩ := Finset.mem_filter.mp hj
      have hclose : dist j.2 k.2 < w ∨ dist j.2 (-k.2) < w := by
        rcases hnear with hforward | hbackward
        · have hh : (dist j.2 k.2 < w ∨ dist j.2 (-k.2) < w) ∧
              |inner ℝ (j.1 - k.1) j.2| < w := by
            simpa only [StripSep, not_or, not_and_or, not_le] using hforward
          exact hh.1
        · have hh : (dist k.2 j.2 < w ∨ dist k.2 (-j.2) < w) ∧
              |inner ℝ (k.1 - j.1) k.2| < w := by
            simpa only [StripSep, not_or, not_and_or, not_le] using hbackward
          rcases hh.1 with hp | hn
          · exact Or.inl (by simpa only [dist_comm] using hp)
          · exact Or.inr (by simpa only [dist_eq_norm, sub_neg_eq_add, add_comm] using hn)
      have ha := unoriented_angle_bound hu (frame_rot_orthogonal k.2) hclose
      have hoff : |inner ℝ (k.1 - j.1) j.2| < 9 * w := by
        rcases hnear with hforward | hbackward
        · have hh : (dist j.2 k.2 < w ∨ dist j.2 (-k.2) < w) ∧
              |inner ℝ (j.1 - k.1) j.2| < w := by
            simpa only [StripSep, not_or, not_and_or, not_le] using hforward
          have hid : |inner ℝ (k.1 - j.1) j.2| = |inner ℝ (j.1 - k.1) j.2| := by
            rw [← neg_sub j.1 k.1, inner_neg_left, abs_neg]
          rw [hid]
          linarith [hh.2]
        · have hh : (dist k.2 j.2 < w ∨ dist k.2 (-j.2) < w) ∧
              |inner ℝ (k.1 - j.1) k.2| < w := by
            simpa only [StripSep, not_or, not_and_or, not_le] using hbackward
          exact unoriented_offset_bound (norm_le_eight_of_norm_le_four
            (hJ k hk).1 (hJ j hjJ).1) hh.2 hclose
      refine ⟨(hJ j hjJ).2, norm_le_eight_of_norm_le_four (hJ k hk).1 (hJ j hjJ).1,
        ?_, ha.le, hoff.le⟩
      rw [← sq_abs]
      have hnonneg := abs_nonneg (inner ℝ j.2 (rot k.2))
      nlinarith)
  convert hb using 1 <;> ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.strip_coarse_subfamily, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WideStripPacking.lean:161-189, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half (exists_maximal_pairwise)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A separated strip family has a large subfamily separated at any prescribed
coarser scale, with a quadratic loss in the ratio of scales. -/
theorem strip_coarse_subfamily {r w : ℝ} (hr : 0 < r) (hw : 0 < w) (hw2 : w ≤ 1 / 2)
    (J : Finset (E2 × E2)) (hJ : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hsep : (J : Set (E2 × E2)).Pairwise (StripSep r)) :
    ∃ F ⊆ J, (F : Set (E2 × E2)).Pairwise (StripSep w) ∧
      (J.card : ℝ) ≤ 2 * (64 * w / r + 2) * (36 * w / r + 2) * F.card := by
  classical
  obtain ⟨F, hFJ, hFsep, hmax⟩ := exists_maximal_pairwise J (StripSep w)
  let N : (E2 × E2) → Finset (E2 × E2) :=
    fun k => J.filter fun j => ¬ StripSep w j k ∨ ¬ StripSep w k j
  have hcover : J ⊆ F.biUnion N := by
    intro j hj
    by_cases hjF : j ∈ F
    · apply Finset.mem_biUnion.mpr
      refine ⟨j, hjF, Finset.mem_filter.mpr ⟨hj, Or.inl ?_⟩⟩
      simp only [StripSep, dist_self, le_zero_iff, sub_self, inner_zero_left, abs_zero]
      intro hh
      rcases hh with h | h <;> linarith [hw]
    · obtain ⟨k, hk, hnear⟩ := hmax j hj hjF
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hj, hnear⟩⟩
  have hcount : J.card ≤ ∑ k ∈ F, (N k).card :=
    (Finset.card_le_card hcover).trans (Finset.card_biUnion_le)
  refine ⟨F, hFJ, hFsep, ?_⟩
  calc
    (J.card : ℝ) ≤ ∑ k ∈ F, ((N k).card : ℝ) := by exact_mod_cast hcount
    _ ≤ ∑ _k ∈ F, 2 * (64 * w / r + 2) * (36 * w / r + 2) :=
      Finset.sum_le_sum fun k hk => strip_neighbor_count hr hw hw2 J hJ hsep (hFJ hk)
    _ = 2 * (64 * w / r + 2) * (36 * w / r + 2) * F.card := by simp [mul_comm]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.wide_rich_strip_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WideIncidence.lean:14-39, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
--     Ported from internal o141, session x0563's WideIncidence.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The rich-strip estimate remains valid when the strip width exceeds the
label separation; the extra cost is quadratic in their ratio. -/
theorem wide_rich_strip_count {r w C l : ℝ} (hr : 0 < r) (hrw : r ≤ w) (hw2 : w ≤ 1 / 2)
    (hC : 0 ≤ C) (hl : 0 ≤ l) (Y : Finset E2) (hYne : Y.Nonempty)
    (hY4 : ∀ y ∈ Y, ‖y‖ ≤ 4)
    (hFr : ∀ (x : E2) (ρ : ℝ), r ≤ ρ →
      ((Y.filter (fun z => z ∈ Metric.closedBall x ρ)).card : ℝ) ≤ C * ρ * Y.card)
    (J : Finset (E2 × E2)) (hJ : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hsep : (J : Set (E2 × E2)).Pairwise (StripSep r))
    (hrich : ∀ j ∈ J, l * Y.card ≤
      ((Y.filter (fun y => |inner ℝ (y - j.1) j.2| < w)).card : ℝ)) :
    l ^ 2 * J.card ≤
      32000 * (64 * w / r + 2) * (36 * w / r + 2) * C * (1 + Real.log (1 / w)) := by
  have hw : 0 < w := hr.trans_le hrw
  obtain ⟨F, hFJ, hFsep, hlarge⟩ := strip_coarse_subfamily hr hw hw2 J hJ hsep
  have hcount := rich_strip_count_finset hw (by linarith) hC hl Y hYne hY4
    (fun x ρ hρ => hFr x ρ (hrw.trans hρ)) F (fun j hj => hJ j (hFJ hj))
    hFsep (fun j hj => hrich j (hFJ hj))
  calc
    l ^ 2 * J.card ≤ l ^ 2 * (2 * (64 * w / r + 2) * (36 * w / r + 2) * F.card) :=
      mul_le_mul_of_nonneg_left hlarge (sq_nonneg l)
    _ = (2 * (64 * w / r + 2) * (36 * w / r + 2)) * (l ^ 2 * F.card) := by ring
    _ ≤ (2 * (64 * w / r + 2) * (36 * w / r + 2)) *
        (16000 * C * (1 + Real.log (1 / w))) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.wide_strip_incidence_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WideIncidence.lean:41-77, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
--     Ported from internal o141, session x0563's WideIncidence.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Quadratic incidence bound for strips of width `w` with labels separated at
the possibly finer scale `r`. -/
theorem wide_strip_incidence_bound {r w C m : ℝ} (hr : 0 < r) (hrw : r ≤ w)
    (hw2 : w ≤ 1 / 2) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (Y : Finset E2) (hYne : Y.Nonempty) (hY4 : ∀ y ∈ Y, ‖y‖ ≤ 4)
    (hFr : ∀ (x : E2) (ρ : ℝ), r ≤ ρ →
      ((Y.filter (fun z => z ∈ Metric.closedBall x ρ)).card : ℝ) ≤ C * ρ * Y.card)
    (J : Finset (E2 × E2)) (hJ : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hsep : (J : Set (E2 × E2)).Pairwise (StripSep r))
    (K : ℕ) (hK : (Y.card : ℝ) ≤ (2 : ℝ) ^ K)
    (hinc : m * Y.card ≤ ∑ j ∈ J,
      ((Y.filter (fun y => |inner ℝ (y - j.1) j.2| < w)).card : ℝ)) :
    m ^ 2 ≤ 128000 * (64 * w / r + 2) * (36 * w / r + 2) *
      C * (1 + Real.log (1 / w)) * (K + 1) ^ 2 * J.card := by
  classical
  have hY : (0 : ℝ) < Y.card := Nat.cast_pos.mpr hYne.card_pos
  let n : E2 × E2 → ℕ := fun j =>
    (Y.filter (fun y => |inner ℝ (y - j.1) j.2| < w)).card
  let B : ℝ := 32000 * (64 * w / r + 2) * (36 * w / r + 2) *
    C * (1 + Real.log (1 / w))
  have hb := weak_quadratic_sum J n K (B * (Y.card : ℝ) ^ 2)
    (fun j hj => (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hK) (by
      intro a ha S hSJ hrich
      have hcount := wide_rich_strip_count hr hrw hw2 hC (div_nonneg ha.le hY.le)
        Y hYne hY4 hFr S (fun j hj => hJ j (hSJ hj)) (hsep.mono hSJ)
        (fun j hj => by simpa [div_mul_cancel₀ _ hY.ne', n] using hrich j hj)
      have hmul := mul_le_mul_of_nonneg_right hcount (sq_nonneg (Y.card : ℝ))
      have hid : (a / (Y.card : ℝ)) ^ 2 * (S.card : ℝ) * (Y.card : ℝ) ^ 2 =
          a ^ 2 * S.card := by field_simp
      rwa [hid] at hmul)
  have hsq := (pow_le_pow_left₀ (mul_nonneg hm hY.le) hinc 2).trans hb
  dsimp only [B] at hsq
  have hh : m ^ 2 * (Y.card : ℝ) ^ 2 ≤
      (128000 * (64 * w / r + 2) * (36 * w / r + 2) *
        C * (1 + Real.log (1 / w)) * (K + 1) ^ 2 * J.card) * (Y.card : ℝ) ^ 2 := by
    convert hsq using 1 <;> ring
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hY)).mp hh

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cell_tubes_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/SharedArcs.lean:84-109, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A4: points each within `w` of at least `B` tubes of a `StripSep ρ` family, `ρ ≤ w ≤ 1/2`. -/
theorem cell_tubes_bound {ρ w C B : ℝ} (hρ : 0 < ρ) (hρw : ρ ≤ w) (hw2 : w ≤ 1 / 2) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (Y : Finset E2) (hYne : Y.Nonempty) (hY4 : ∀ y ∈ Y, ‖y‖ ≤ 4)
    (hFr : ∀ (x : E2) (t : ℝ), ρ ≤ t →
      ((Y.filter (fun z => z ∈ Metric.closedBall x t)).card : ℝ) ≤ C * t * Y.card)
    (T : Finset (E2 × E2)) (hT : ∀ j ∈ T, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → StripSep ρ x y)
    (K : ℕ) (hK : (Y.card : ℝ) ≤ (2 : ℝ) ^ K)
    (hinc : ∀ y ∈ Y, B ≤ ((T.filter (fun j => |inner ℝ (y - j.1) j.2| < w)).card : ℝ)) :
    B ^ 2 ≤ 128000 * (64 * w / ρ + 2) * (36 * w / ρ + 2) *
      C * (1 + Real.log (1 / w)) * (K + 1) ^ 2 * T.card := by
  classical
  have hsum : B * Y.card ≤ ∑ j ∈ T,
      ((Y.filter (fun y => |inner ℝ (y - j.1) j.2| < w)).card : ℝ) := by
    have hswap : ∑ j ∈ T, ((Y.filter (fun y => |inner ℝ (y - j.1) j.2| < w)).card : ℝ) =
        ∑ y ∈ Y, ((T.filter (fun j => |inner ℝ (y - j.1) j.2| < w)).card : ℝ) := by
      simp only [Finset.card_filter]
      push_cast
      exact Finset.sum_comm
    rw [hswap]
    calc B * Y.card = ∑ _y ∈ Y, B := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hinc
  have hsep' : (T : Set (E2 × E2)).Pairwise
      (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.StripSep ρ) :=
    fun x hx y hy hne => hsep x hx y hy hne
  exact wide_strip_incidence_bound hρ hρw hw2 hC hB Y hYne hY4 hFr T hT hsep' K hK hsum

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.occupied_tubes_ge, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeDictionary.lean:194-260, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Occupied tubes, Cauchy--Schwarz with the pins as points** (`cell_tubes_bound`, as inside
`tube_lines_upper`): if every pin meets at least `B` tubes,
`B² ≤ pinConst w (r^(-η') / r / #pins) K_Y · #occupied tubes`. -/
theorem occupied_tubes_ge {r s ε₀ η' w B : ℝ} (hrw : r ≤ w) (hw2 : 26 * w ≤ 1 / 2) (hB : 0 ≤ B)
    {S : Finset (E2 × E2)} (hS : FailData r s ε₀ η' (S.image Prod.fst) S)
    {cls tb : E2 × E2 → E2 × E2} {J₁ : Finset (E2 × E2)}
    (hcls4 : ∀ q ∈ S, ‖(cls q).1‖ ≤ 4) (hcls1 : ∀ q ∈ S, ‖(cls q).2‖ = 1)
    (hgeo : ∀ q ∈ S, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    (htbJ : ∀ q ∈ S, tb (cls q) ∈ J₁) (hJ₁ : ∀ j ∈ J₁, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hJ₁sep : ∀ x ∈ J₁, ∀ y ∈ J₁, x ≠ y → StripSep w x y)
    (htb : ∀ q ∈ S, |inner ℝ ((cls q).1 - (tb (cls q)).1) (tb (cls q)).2| < 9 * w ∧
      (dist (cls q).2 (tb (cls q)).2 < w ∨ dist (cls q).2 (-(tb (cls q)).2) < w))
    (hBpin : ∀ p ∈ S.image Prod.fst, B ≤ ((pinTubes S cls tb p).card : ℝ))
    (KY : ℕ) (hKY : ((S.image Prod.fst).card : ℝ) ≤ 2 ^ KY) :
    B ^ 2 ≤ pinConst w (r ^ (-η') / r / ((S.image Prod.fst).card : ℝ)) KY *
      (S.image (fun q => tb (cls q))).card := by
  classical
  have hr := hS.r_pos
  have hw : 0 < w := lt_of_lt_of_le hr hrw
  set Q := S.image Prod.fst with hQ
  set T := S.image (fun a => tb (cls a)) with hT
  have hQpos : (0 : ℝ) < Q.card := by
    obtain ⟨a, ha⟩ := hS.P_ne
    exact_mod_cast Finset.card_pos.mpr ⟨a, ha⟩
  have hCY0 : 0 ≤ r ^ (-η') / r / (Q.card : ℝ) :=
    div_nonneg (div_nonneg (Real.rpow_nonneg hr.le _) hr.le) hQpos.le
  have hYfr : ∀ (x : E2) (t : ℝ), w ≤ t →
      ((Q.filter (fun z => z ∈ Metric.closedBall x t)).card : ℝ) ≤
        (r ^ (-η') / r / (Q.card : ℝ)) * t * Q.card := by
    intro x t ht
    have h1 := hS.P_kt x t (hrw.trans ht)
    have heq : Q.filter (fun z => z ∈ Metric.closedBall x t) = Q.filter (fun p => dist p x ≤ t) := by
      ext z; simp [Metric.mem_closedBall]
    rw [heq]
    calc ((Q.filter (fun p => dist p x ≤ t)).card : ℝ) ≤ r ^ (-η') * (t / r) := h1
      _ = (r ^ (-η') / r / (Q.card : ℝ)) * t * Q.card := by field_simp
  have hY4 : ∀ y ∈ Q, ‖y‖ ≤ 4 := fun y hy => hS.P_norm y hy
  have hTJ₁ : T ⊆ J₁ := by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
    exact htbJ a ha
  have hTprop : ∀ j ∈ T, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1 := fun j hj => hJ₁ j (hTJ₁ hj)
  have hinc : ∀ y ∈ Q, B ≤ ((T.filter (fun j => |inner ℝ (y - j.1) j.2| < 26 * w)).card : ℝ) := by
    intro y hy
    refine (hBpin y hy).trans ?_
    have hsub : pinTubes S cls tb y ⊆ T.filter (fun j => |inner ℝ (y - j.1) j.2| < 26 * w) := by
      intro j hj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hbS, hby⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, hbS, rfl⟩, ?_⟩
      have hj1 : ‖(tb (cls b)).2‖ = 1 := (hJ₁ _ (htbJ b hbS)).2
      have hb4 : ‖b.1‖ ≤ 4 := hS.P_norm _ (Finset.mem_image_of_mem _ hbS)
      have hnear := pin_near_tube hb4 (hcls4 b hbS) (hcls1 b hbS) hj1
        (hgeo b hbS).1 (htb b hbS).1 (htb b hbS).2
      rw [← hby]
      linarith
    exact_mod_cast Finset.card_le_card hsub
  have hQne : Q.Nonempty := hS.P_ne
  have hCS := cell_tubes_bound hw (by linarith : w ≤ 26 * w) hw2 hCY0 hB Q hQne hY4 hYfr T hTprop
    (fun x hx y hy hne => hJ₁sep x (hTJ₁ hx) y (hTJ₁ hy) hne) KY hKY hinc
  have hCSeq : 128000 * (64 * (26 * w) / w + 2) * (36 * (26 * w) / w + 2) *
      (r ^ (-η') / r / (Q.card : ℝ)) * (1 + Real.log (1 / (26 * w))) * ((KY : ℝ) + 1) ^ 2 *
        T.card = pinConst w (r ^ (-η') / r / (Q.card : ℝ)) KY * T.card := by
    unfold pinConst; ring
  rw [hCSeq] at hCS
  exact hCS

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.abs_coord_le_norm, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseWolff.lean:28-31, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A coordinate of a vector in the plane is at most its norm. -/
theorem abs_coord_le_norm (v : E2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v i
  simpa [Real.norm_eq_abs] using h

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.floor_sub_le_three, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseWolff.lean:33-48, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Floors of two reals at distance at most `3` differ by at most `3`. -/
theorem floor_sub_le_three {x y : ℝ} (h : |x - y| ≤ 3) :
    ⌊y⌋ - 3 ≤ ⌊x⌋ ∧ ⌊x⌋ ≤ ⌊y⌋ + 3 := by
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  constructor
  · have : ⌊y⌋ - 3 ≤ ⌊x⌋ := by
      rw [Int.le_floor]
      push_cast
      linarith [Int.floor_le y]
    exact this
  · have : ⌊x⌋ < ⌊y⌋ + 4 := by
      rw [Int.floor_lt]
      push_cast
      linarith [Int.lt_floor_add_one y]
    omega

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.arcOf_mem_box, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseWolff.lean:50-66, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The `ρ`-arcs (squares of the `ρ`-grid) met by the normals within `3 ρ` of `u` lie in a
`7 × 7` box. -/
theorem arcOf_mem_box {ρ : ℝ} (hρ : 0 < ρ) {e u : E2} (h : dist e u ≤ 3 * ρ) :
    arcOf ρ e ∈ (Finset.Icc (⌊u 0 / ρ⌋ - 3) (⌊u 0 / ρ⌋ + 3) ×ˢ
      Finset.Icc (⌊u 1 / ρ⌋ - 3) (⌊u 1 / ρ⌋ + 3)) := by
  have hcoord : ∀ i : Fin 2, |e i / ρ - u i / ρ| ≤ 3 := by
    intro i
    have h1 : |e i - u i| ≤ dist e u := by
      rw [dist_eq_norm]
      have := abs_coord_le_norm (e - u) i
      simpa using this
    rw [← sub_div, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
    linarith
  obtain ⟨a0, b0⟩ := floor_sub_le_three (hcoord 0)
  obtain ⟨a1, b1⟩ := floor_sub_le_three (hcoord 1)
  simp only [arcOf, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.bush_cap_le_arcs, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseWolff.lean:68-108, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A `3 ρ`-cap of a bush meets at most `49` arcs: if every arc holds at most `M` normals of
the bush of `p`, the cap holds at most `49 M`. -/
theorem bush_cap_le_arcs {ρ M : ℝ} (hρ : 0 < ρ) (hM0 : 0 ≤ M) {S : Finset (E2 × E2)} {p u : E2}
    (hM : ∀ e ∈ bushOf S p, ((arcNormals ρ S p e).card : ℝ) ≤ M) :
    (((bushOf S p).filter (fun e => dist e u ≤ 3 * ρ)).card : ℝ) ≤ 49 * M := by
  classical
  set A := (bushOf S p).filter (fun e => dist e u ≤ 3 * ρ) with hA
  set box : Finset (ℤ × ℤ) := Finset.Icc (⌊u 0 / ρ⌋ - 3) (⌊u 0 / ρ⌋ + 3) ×ˢ
      Finset.Icc (⌊u 1 / ρ⌋ - 3) (⌊u 1 / ρ⌋ + 3) with hbox
  have hboxcard : (box.card : ℝ) ≤ 49 := by
    have : box.card = 49 := by
      rw [hbox, Finset.card_product, Int.card_Icc, Int.card_Icc]
      have e1 : (⌊u 0 / ρ⌋ + 3 + 1 - (⌊u 0 / ρ⌋ - 3)).toNat = 7 := by omega
      have e2 : (⌊u 1 / ρ⌋ + 3 + 1 - (⌊u 1 / ρ⌋ - 3)).toNat = 7 := by omega
      rw [e1, e2]
    rw [this]; norm_num
  have himg : A.image (arcOf ρ) ⊆ box := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    exact arcOf_mem_box hρ (Finset.mem_filter.mp he).2
  have hfib : ∀ a ∈ A.image (arcOf ρ), ((A.filter (fun e => arcOf ρ e = a)).card : ℝ) ≤ M := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    have hsub : A.filter (fun f => arcOf ρ f = arcOf ρ e) ⊆ arcNormals ρ S p e := by
      intro f hf
      obtain ⟨hfA, hfa⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfA).1, hfa⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
      (hM e (Finset.mem_filter.mp he).1)
  have hsum : (A.card : ℝ) ≤ ∑ a ∈ A.image (arcOf ρ),
      ((A.filter (fun e => arcOf ρ e = a)).card : ℝ) := by
    have := Finset.card_eq_sum_card_image (arcOf ρ) A
    exact_mod_cast this.le
  calc (A.card : ℝ) ≤ ∑ a ∈ A.image (arcOf ρ), ((A.filter (fun e => arcOf ρ e = a)).card : ℝ) :=
        hsum
    _ ≤ ∑ _a ∈ A.image (arcOf ρ), M := Finset.sum_le_sum hfib
    _ = (A.image (arcOf ρ)).card * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (box.card : ℝ) * M := by
        apply mul_le_mul_of_nonneg_right _ hM0
        exact_mod_cast Finset.card_le_card himg
    _ ≤ 49 * M := mul_le_mul_of_nonneg_right hboxcard hM0

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.pin_tube_labels_le_caps, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeDictionary.lean:140-181, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Labels of a pin in one tube.** Their normals lie within `r + w ≤ 3 w` of `± (tube normal)`,
so at most `2 · 49 · M` of them when every `w`-arc holds at most `M` normals of the pin. -/
theorem pin_tube_labels_le_caps {r w M : ℝ} (hr : 0 ≤ r) (hrw : r ≤ 2 * w) (hw : 0 < w)
    (hM0 : 0 ≤ M) {S : Finset (E2 × E2)} {cls tb : E2 × E2 → E2 × E2} {p : E2}
    (hgeo : ∀ q ∈ S, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    (htb : ∀ q ∈ S, |inner ℝ ((cls q).1 - (tb (cls q)).1) (tb (cls q)).2| < 9 * w ∧
      (dist (cls q).2 (tb (cls q)).2 < w ∨ dist (cls q).2 (-(tb (cls q)).2) < w))
    (hM : ∀ e ∈ bushOf S p, ((arcNormals w S p e).card : ℝ) ≤ M)
    {q : E2 × E2} (hq : q ∈ S) (hqp : q.1 = p) :
    ((S.filter (fun a => a.1 = p ∧ tb (cls a) = tb (cls q))).card : ℝ) ≤ 2 * (49 * M) := by
  classical
  set k := tb (cls q) with hk
  set A := S.filter (fun a => a.1 = p ∧ tb (cls a) = k) with hA
  have hinj : (A.image Prod.snd).card = A.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2.1
    have hb' := (Finset.mem_filter.mp hb).2.1
    exact Prod.ext (ha'.trans hb'.symm) hab
  have hsub : A.image Prod.snd ⊆ (bushOf S p).filter (fun e => dist e k.2 ≤ 3 * w) ∪
      (bushOf S p).filter (fun e => dist e (-k.2) ≤ 3 * w) := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨haS, hap, hak⟩ := Finset.mem_filter.mp ha
    have hmem : a.2 ∈ bushOf S p := by rw [mem_bushOf, ← hap]; exact haS
    have hn := normal_close_trans (hgeo a haS).2 (htb a haS).2
    rw [hak] at hn
    rcases hn with hn | hn
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, by linarith⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, by linarith⟩)
  have h1 := bush_cap_le_arcs (u := k.2) hw hM0 hM
  have h2 := bush_cap_le_arcs (u := -k.2) hw hM0 hM
  calc (A.card : ℝ) = (A.image Prod.snd).card := by rw [hinj]
    _ ≤ ((bushOf S p).filter (fun e => dist e k.2 ≤ 3 * w) ∪
          (bushOf S p).filter (fun e => dist e (-k.2) ≤ 3 * w)).card := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((bushOf S p).filter (fun e => dist e k.2 ≤ 3 * w)).card +
          ((bushOf S p).filter (fun e => dist e (-k.2) ≤ 3 * w)).card := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ 49 * M + 49 * M := add_le_add h1 h2
    _ = 2 * (49 * M) := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.pinTubes_ge_of_caps, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeDictionary.lean:183-192, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **A pin meets many tubes.** `|bush p| ≤ #tubes(p) · 98 M` (`bush_le_pinTubes`). -/
theorem pinTubes_ge_of_caps {r w M : ℝ} (hr : 0 ≤ r) (hrw : r ≤ 2 * w) (hw : 0 < w)
    (hM0 : 0 ≤ M) {S : Finset (E2 × E2)} {cls tb : E2 × E2 → E2 × E2} (p : E2)
    (hgeo : ∀ q ∈ S, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    (htb : ∀ q ∈ S, |inner ℝ ((cls q).1 - (tb (cls q)).1) (tb (cls q)).2| < 9 * w ∧
      (dist (cls q).2 (tb (cls q)).2 < w ∨ dist (cls q).2 (-(tb (cls q)).2) < w))
    (hM : ∀ e ∈ bushOf S p, ((arcNormals w S p e).card : ℝ) ≤ M) :
    ((bushOf S p).card : ℝ) ≤ (pinTubes S cls tb p).card * (2 * (49 * M)) :=
  bush_le_pinTubes p (fun q hq hqp => pin_tube_labels_le_caps hr hrw hw hM0 hgeo htb hM hq hqp)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.tubes_lower, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowCounts.lean:214-260, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Lower count of the occupied tubes at a palette index** (`occupied_tubes_ge`): every pin
meets at least `r^(ε-s) / (98 K avg)` tubes (`pinTubes_ge_of_caps`, arcs at most `K avg`), so
`(r^(ε-s) / (98 K avg))² ≤ pinConst · #tubes`. -/
theorem HighConfig.tubes_lower (hC : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    {j : ℕ} (hj : j ≤ n) (hrw : 2 * r ≤ palScale r n j) (hw2 : 26 * palScale r n j ≤ 1 / 2)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) (KY : ℕ)
    (hKY : ((S.image Prod.fst).card : ℝ) ≤ 2 ^ KY) :
    (r ^ (ε - s) / (2 * (49 * (r ^ (-ε) * arcAvg (palScale r n j) S p₀)))) ^ 2 ≤
      pinConst (palScale r n j) (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY *
        (S.image (fun q => tb j (cls q))).card := by
  classical
  have hr := hC.fail.r_pos
  have hw : 0 < palScale r n j := by linarith
  obtain ⟨htbJ₁, htbJ₀, hJ₀4, hJ₁n, hJ₁sep, htbgeo⟩ := hC.tube_facts hj
  set M := r ^ (-ε) * arcAvg (palScale r n j) S p₀ with hM
  have hM0 : 0 ≤ M := by
    rw [hM]; unfold arcAvg
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (by positivity)
  have hgeo : ∀ q ∈ S, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r) := fun q hq =>
    (hC.label_facts hq).2.2.2.2.2.2
  have htb : ∀ q ∈ S, |inner ℝ ((cls q).1 - (tb j (cls q)).1) (tb j (cls q)).2| <
      9 * palScale r n j ∧ (dist (cls q).2 (tb j (cls q)).2 < palScale r n j ∨
        dist (cls q).2 (-(tb j (cls q)).2) < palScale r n j) := fun q hq =>
    htbgeo _ (hC.label_facts hq).2.2.2.1
  have harc : ∀ p ∈ S.image Prod.fst, ∀ e ∈ bushOf S p,
      ((arcNormals (palScale r n j) S p e).card : ℝ) ≤ M := by
    intro p _ e he
    have hpe : (p, e) ∈ S := by rw [← mem_bushOf]; exact he
    exact (hC.arc_avg_bounds hj hp₀ (p, e) hpe).1
  have hBpin : ∀ p ∈ S.image Prod.fst,
      r ^ (ε - s) / (2 * (49 * M)) ≤ ((pinTubes S cls (tb j) p).card : ℝ) := by
    intro p hp
    have h1 := pinTubes_ge_of_caps hr.le (by linarith) hw hM0 p hgeo htb (harc p hp)
    have h2 := hC.failS.D_card p hp
    by_cases hMpos : 0 < M
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · have hM0' : M = 0 := le_antisymm (not_lt.mp hMpos) hM0
      rw [hM0', mul_zero, mul_zero, div_zero]
      exact Nat.cast_nonneg _
  have hB0 : 0 ≤ r ^ (ε - s) / (2 * (49 * M)) := by
    have : 0 ≤ r ^ (ε - s) := Real.rpow_nonneg hr.le _
    positivity
  exact occupied_tubes_ge (by linarith) hw2 hB0 hC.failS
    (fun q hq => (hC.label_facts hq).2.2.2.2.1) (fun q hq => (hC.label_facts hq).2.2.2.2.2.1)
    hgeo (fun q hq => htbJ₁ _ (hC.label_facts hq).2.2.2.1) hJ₁n hJ₁sep htb hBpin KY hKY

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.coarse_lines_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseWolff.lean:635-646, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Number of occupied coarse tubes.** With the quadratic bound
`(labels per (pin, tube))² ≤ C_q #(lines in the tube)` at every label and the lower bound
`pin_tube_labels_ge`: `#tubes · (M / (K² arcTubeConst))² ≤ C_q #lines`. -/
theorem coarse_lines_count {m₁ Cq : ℝ} (hm₁ : 0 ≤ m₁) (hCq : 0 ≤ Cq)
    {S : Finset (E2 × E2)} {cls tb : E2 × E2 → E2 × E2}
    (hlow : ∀ q ∈ S, m₁ ≤ ((S.filter (fun a => a.1 = q.1 ∧ tb (cls a) = tb (cls q))).card : ℝ))
    (hquad : ∀ q₀ ∈ S,
      ((S.filter (fun q => q.1 = q₀.1 ∧ tb (cls q) = tb (cls q₀))).card : ℝ) ^ 2 ≤
        Cq * ((S.filter (fun q => tb (cls q) = tb (cls q₀))).image cls).card) :
    ((S.image (fun q => tb (cls q))).card : ℝ) * m₁ ^ 2 ≤ Cq * (S.image cls).card :=
  tube_count (S := S) (cls := cls) (tb := tb) (C := Cq) (m := m₁) hCq (fun q₀ hq₀ =>
    (pow_le_pow_left₀ hm₁ (hlow q₀ hq₀) 2).trans (hquad q₀ hq₀))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.arcs_mul_le_bush, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseWolff.lean:442-457, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A bush holds at least `(#arcs) · μ` normals if every occupied arc holds at least `μ`. -/
theorem arcs_mul_le_bush {ρ μ : ℝ} {S : Finset (E2 × E2)} {p : E2}
    (hμ : ∀ e ∈ bushOf S p, μ ≤ ((arcNormals ρ S p e).card : ℝ)) :
    (((bushOf S p).image (arcOf ρ)).card : ℝ) * μ ≤ (bushOf S p).card := by
  classical
  have hsum := Finset.card_eq_sum_card_image (arcOf ρ) (bushOf S p)
  have hfib : ∀ a ∈ (bushOf S p).image (arcOf ρ),
      μ ≤ (((bushOf S p).filter (fun e => arcOf ρ e = a)).card : ℝ) := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    exact hμ e he
  calc (((bushOf S p).image (arcOf ρ)).card : ℝ) * μ = ∑ _a ∈ (bushOf S p).image (arcOf ρ), μ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ (bushOf S p).image (arcOf ρ),
          (((bushOf S p).filter (fun e => arcOf ρ e = a)).card : ℝ) := Finset.sum_le_sum hfib
    _ = (bushOf S p).card := by exact_mod_cast hsum.symm

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.normal_close_symm, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeUpper.lean:202-209, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem normal_close_symm {a b : E2} {d : ℝ} (h : dist a b < d ∨ dist a (-b) < d) :
    dist b a < d ∨ dist b (-a) < d := by
  rcases h with h | h
  · left; rwa [dist_comm]
  · right
    have : dist b (-a) = dist a (-b) := by
      rw [dist_eq_norm, dist_eq_norm, show b - -a = a - -b by abel]
    rwa [this]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.lines_close_same_arc, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseWolff.lean:316-352, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Two labels of one pin with normals at most `2 ρ` apart have `(36 ρ, 4 ρ)`-close lines
(for `10 r ≤ ρ`). -/
theorem lines_close_same_arc {r ρ : ℝ} (hrρ : 10 * r ≤ ρ) {p e e' : E2} {ℓ ℓ' : E2 × E2}
    (hp4 : ‖p‖ ≤ 4) (hℓ4 : ‖ℓ.1‖ ≤ 4)
    (hg : |inner ℝ (p - ℓ.1) ℓ.2| < 9 * r ∧ (dist e ℓ.2 < r ∨ dist e (-ℓ.2) < r))
    (hg' : |inner ℝ (p - ℓ'.1) ℓ'.2| < 9 * r ∧ (dist e' ℓ'.2 < r ∨ dist e' (-ℓ'.2) < r))
    (hee' : dist e e' ≤ 2 * ρ) (hr : 0 < r) :
    |inner ℝ (ℓ.1 - ℓ'.1) ℓ'.2| < 9 * (4 * ρ) ∧
      (dist ℓ.2 ℓ'.2 < 4 * ρ ∨ dist ℓ.2 (-ℓ'.2) < 4 * ρ) := by
  have h1 : dist ℓ.2 e < r ∨ dist ℓ.2 (-e) < r := normal_close_symm hg.2
  have h2 : dist e e' < 2 * ρ + r ∨ dist e (-e') < 2 * ρ + r := Or.inl (by linarith)
  have h12 := normal_close_trans h1 h2
  have h123 := normal_close_trans h12 hg'.2
  -- the normals of the two lines are within `3 r + 2 ρ`
  have hn : dist ℓ.2 ℓ'.2 < 3 * r + 2 * ρ ∨ dist ℓ.2 (-ℓ'.2) < 3 * r + 2 * ρ := by
    rcases h123 with h | h
    · left; linarith
    · right; linarith
  refine ⟨?_, ?_⟩
  · have hv : ‖ℓ.1 - p‖ ≤ 8 := by
      calc ‖ℓ.1 - p‖ ≤ ‖ℓ.1‖ + ‖p‖ := norm_sub_le _ _
        _ ≤ 8 := by linarith
    have hA : |inner ℝ (ℓ.1 - p) ℓ.2| < 9 * r := by
      rw [show ℓ.1 - p = -(p - ℓ.1) by abel, inner_neg_left, abs_neg]; exact hg.1
    have hn' : dist ℓ'.2 ℓ.2 < 3 * r + 2 * ρ ∨ dist ℓ'.2 (-ℓ.2) < 3 * r + 2 * ρ :=
      normal_close_symm hn
    have hb := inner_le_of_close hv hA hn'
    have hsplit : inner ℝ (ℓ.1 - ℓ'.1) ℓ'.2 = inner ℝ (ℓ.1 - p) ℓ'.2 + inner ℝ (p - ℓ'.1) ℓ'.2 := by
      rw [← inner_add_left]; congr 1; abel
    rw [hsplit]
    calc |inner ℝ (ℓ.1 - p) ℓ'.2 + inner ℝ (p - ℓ'.1) ℓ'.2|
        ≤ |inner ℝ (ℓ.1 - p) ℓ'.2| + |inner ℝ (p - ℓ'.1) ℓ'.2| := abs_add_le _ _
      _ < (9 * r + 8 * (3 * r + 2 * ρ)) + 9 * r := by linarith [hg'.1]
      _ ≤ 9 * (4 * ρ) := by linarith
  · rcases hn with h | h
    · left; linarith
    · right; linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.tubes_close_of_lines_close, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeUpper.lean:211-257, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Lines close at scale `W` have tubes (of a `w`-family) close at scale `25 W + 42 w`. -/
theorem tubes_close_of_lines_close {ℓ ℓ₀ k k₀ : E2 × E2} {W w : ℝ}
    (hℓ4 : ‖ℓ.1‖ ≤ 4) (hℓ₀4 : ‖ℓ₀.1‖ ≤ 4) (hk4 : ‖k.1‖ ≤ 4) (hk₀4 : ‖k₀.1‖ ≤ 4)
    (hclose : |inner ℝ (ℓ.1 - ℓ₀.1) ℓ₀.2| < 9 * W ∧ (dist ℓ.2 ℓ₀.2 < W ∨ dist ℓ.2 (-ℓ₀.2) < W))
    (hk : |inner ℝ (ℓ.1 - k.1) k.2| < 9 * w ∧ (dist ℓ.2 k.2 < w ∨ dist ℓ.2 (-k.2) < w))
    (hk₀ : |inner ℝ (ℓ₀.1 - k₀.1) k₀.2| < 9 * w ∧ (dist ℓ₀.2 k₀.2 < w ∨ dist ℓ₀.2 (-k₀.2) < w)) :
    ¬ StripSep (25 * W + 42 * w) k k₀ := by
  -- normals of the tubes
  have hn1 : dist k.2 ℓ.2 < w ∨ dist k.2 (-ℓ.2) < w := normal_close_symm hk.2
  have hn2 : dist k.2 ℓ₀.2 < w + W ∨ dist k.2 (-ℓ₀.2) < w + W := normal_close_trans hn1 hclose.2
  have hn3 : dist k.2 k₀.2 < w + W + w ∨ dist k.2 (-k₀.2) < w + W + w :=
    normal_close_trans hn2 hk₀.2
  -- offsets
  have hv1 : ‖ℓ.1 - k.1‖ ≤ 8 := norm_le_eight_of_norm_le_four hℓ4 hk4
  have hv2 : ‖ℓ.1 - ℓ₀.1‖ ≤ 8 := norm_le_eight_of_norm_le_four hℓ4 hℓ₀4
  have hv3 : ‖ℓ₀.1 - k₀.1‖ ≤ 8 := norm_le_eight_of_norm_le_four hℓ₀4 hk₀4
  have t1 : |inner ℝ (k.1 - ℓ.1) k.2| < 9 * w := by
    rw [show k.1 - ℓ.1 = -(ℓ.1 - k.1) by abel, inner_neg_left, abs_neg]; exact hk.1
  have t2 : |inner ℝ (ℓ.1 - ℓ₀.1) k.2| < 9 * W + 8 * (w + W) := inner_le_of_close hv2 hclose.1 hn2
  have t3 : |inner ℝ (ℓ₀.1 - k₀.1) k.2| < 9 * w + 8 * (w + W + w) :=
    inner_le_of_close hv3 hk₀.1 hn3
  have hsplit : inner ℝ (k.1 - k₀.1) k.2 =
      inner ℝ (k.1 - ℓ.1) k.2 + inner ℝ (ℓ.1 - ℓ₀.1) k.2 + inner ℝ (ℓ₀.1 - k₀.1) k.2 := by
    rw [← inner_add_left, ← inner_add_left]; congr 1; abel
  have hoff : |inner ℝ (k.1 - k₀.1) k.2| < 25 * W + 42 * w := by
    rw [hsplit]
    calc |inner ℝ (k.1 - ℓ.1) k.2 + inner ℝ (ℓ.1 - ℓ₀.1) k.2 + inner ℝ (ℓ₀.1 - k₀.1) k.2|
        ≤ |inner ℝ (k.1 - ℓ.1) k.2 + inner ℝ (ℓ.1 - ℓ₀.1) k.2| + |inner ℝ (ℓ₀.1 - k₀.1) k.2| :=
          abs_add_le _ _
      _ ≤ |inner ℝ (k.1 - ℓ.1) k.2| + |inner ℝ (ℓ.1 - ℓ₀.1) k.2| + |inner ℝ (ℓ₀.1 - k₀.1) k.2| := by
          linarith [abs_add_le (inner ℝ (k.1 - ℓ.1) k.2) (inner ℝ (ℓ.1 - ℓ₀.1) k.2)]
      _ < 25 * W + 42 * w := by linarith
  unfold StripSep
  push Not
  have hwW : w + W + w ≤ 25 * W + 42 * w := by
    have h0 : 0 ≤ W := by
      rcases hclose.2 with h | h <;> linarith [dist_nonneg (x := ℓ.2) (y := ℓ₀.2),
        dist_nonneg (x := ℓ.2) (y := -ℓ₀.2)]
    have h0' : 0 ≤ w := by
      rcases hk.2 with h | h <;> linarith [dist_nonneg (x := ℓ.2) (y := k.2),
        dist_nonneg (x := ℓ.2) (y := -k.2)]
    linarith
  refine ⟨?_, hoff⟩
  intro hfar
  rcases hn3 with h | h
  · linarith
  · linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.pinTubes_le_arcs, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseWolff.lean:357-440, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Tubes of a pin versus its arcs.** The labels of one pin with normals in one `ρ`-arc have
`(36 ρ, 4 ρ)`-close lines (`lines_close_same_arc`), hence coarse tubes that are not
`StripSep (142 ρ)`-separated (`tubes_close_of_lines_close`); a `StripSep ρ` family has at
most `arcTubeConst` such tubes (`strip_neighbor_count`). So a pin meets at most
`arcTubeConst` tubes per occupied arc. -/
theorem pinTubes_le_arcs {r ρ : ℝ} (hr : 0 < r) (hrρ : 10 * r ≤ ρ) (hρ2 : 142 * ρ ≤ 1 / 2)
    {S : Finset (E2 × E2)} {cls tb : E2 × E2 → E2 × E2} {p : E2} (hp4 : ‖p‖ ≤ 4)
    (hcls4 : ∀ q ∈ S, ‖(cls q).1‖ ≤ 4)
    (hgeo : ∀ q ∈ S, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    (htb4 : ∀ q ∈ S, ‖(tb (cls q)).1‖ ≤ 4 ∧ ‖(tb (cls q)).2‖ = 1)
    (htb : ∀ q ∈ S, |inner ℝ ((cls q).1 - (tb (cls q)).1) (tb (cls q)).2| < 9 * ρ ∧
      (dist (cls q).2 (tb (cls q)).2 < ρ ∨ dist (cls q).2 (-(tb (cls q)).2) < ρ))
    (hsep : ∀ x ∈ S.image (fun a => tb (cls a)), ∀ y ∈ S.image (fun a => tb (cls a)), x ≠ y →
      StripSep ρ x y) :
    ((pinTubes S cls tb p).card : ℝ) ≤ arcTubeConst * ((bushOf S p).image (arcOf ρ)).card := by
  classical
  have hρ : 0 < ρ := by linarith
  set J := S.image (fun a => tb (cls a)) with hJ
  have hJ4 : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1 := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    exact htb4 q hq
  have hJsep : (J : Set (E2 × E2)).Pairwise (StripSep ρ) := by
    intro x hx y hy hxy
    exact hsep x (by simpa using hx) y (by simpa using hy) hxy
  set arcs := (bushOf S p).image (arcOf ρ) with harcs
  set tubesOfArc : ℤ × ℤ → Finset (E2 × E2) := fun a =>
    (S.filter (fun q => q.1 = p ∧ arcOf ρ q.2 = a)).image (fun q => tb (cls q)) with htoa
  have hsub : pinTubes S cls tb p ⊆ arcs.biUnion tubesOfArc := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hqS, hqp⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_biUnion.mpr ⟨arcOf ρ q.2, ?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨q.2, ?_, rfl⟩
      rw [mem_bushOf, ← hqp]
      exact hqS
    · exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqS, hqp, rfl⟩, rfl⟩
  have hper : ∀ a ∈ arcs, ((tubesOfArc a).card : ℝ) ≤ arcTubeConst := by
    intro a _
    by_cases hne : (S.filter (fun q => q.1 = p ∧ arcOf ρ q.2 = a)).Nonempty
    · obtain ⟨q₀, hq₀⟩ := hne
      obtain ⟨hq₀S, hq₀p, hq₀a⟩ := Finset.mem_filter.mp hq₀
      have hk : tb (cls q₀) ∈ J := Finset.mem_image_of_mem _ hq₀S
      have hsubk : tubesOfArc a ⊆
          J.filter (fun j =>
            ¬ Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.StripSep (142 * ρ) j (tb (cls q₀)) ∨
            ¬ Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.StripSep (142 * ρ) (tb (cls q₀)) j) := by
        intro j hj
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hqS, hqp, hqa⟩ := Finset.mem_filter.mp hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hqS, Or.inl ?_⟩
        have hee : dist q.2 q₀.2 ≤ 2 * ρ := dist_le_of_arcOf_eq hρ (hqa.trans hq₀a.symm)
        have hg : |inner ℝ (p - (cls q).1) (cls q).2| < 9 * r ∧
            (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r) := by
          rw [← hqp]; exact hgeo q hqS
        have hg₀ : |inner ℝ (p - (cls q₀).1) (cls q₀).2| < 9 * r ∧
            (dist q₀.2 (cls q₀).2 < r ∨ dist q₀.2 (-(cls q₀).2) < r) := by
          rw [← hq₀p]; exact hgeo q₀ hq₀S
        have hclose := lines_close_same_arc hrρ hp4 (hcls4 q hqS) hg hg₀ hee hr
        have hnot := tubes_close_of_lines_close (hcls4 q hqS) (hcls4 q₀ hq₀S)
          (htb4 q hqS).1 (htb4 q₀ hq₀S).1 hclose (htb q hqS) (htb q₀ hq₀S)
        have h142 : 25 * (4 * ρ) + 42 * ρ = 142 * ρ := by ring
        rw [h142] at hnot
        exact hnot
      have hcount := strip_neighbor_count hρ (by linarith : 0 < 142 * ρ) hρ2 J hJ4 hJsep hk
      have hr64 : 64 * (142 * ρ) / ρ = 64 * 142 := by field_simp
      have hr36 : 36 * (142 * ρ) / ρ = 36 * 142 := by field_simp
      rw [hr64, hr36] at hcount
      calc ((tubesOfArc a).card : ℝ) ≤ (J.filter (fun j =>
            ¬ Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.StripSep (142 * ρ) j (tb (cls q₀)) ∨
            ¬ Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.StripSep (142 * ρ) (tb (cls q₀)) j)).card := by
            exact_mod_cast Finset.card_le_card hsubk
        _ ≤ arcTubeConst := by rw [arcTubeConst]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : tubesOfArc a = ∅ := by
        simp only [htoa, hne, Finset.image_empty]
      rw [this, Finset.card_empty, Nat.cast_zero, arcTubeConst]
      norm_num
  calc ((pinTubes S cls tb p).card : ℝ) ≤ (arcs.biUnion tubesOfArc).card := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ a ∈ arcs, ((tubesOfArc a).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ arcs, arcTubeConst := Finset.sum_le_sum hper
    _ = arcTubeConst * arcs.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.pin_tube_labels_ge, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseWolff.lean:585-633, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Every (pin, coarse tube) holds at least `M / (K² arcTubeConst)` labels** when the labels
per (pin, tube) are balanced with ratio `K` and the normals per occupied (pin, `ρ`-arc) lie
in `[M / K, M]`. -/
theorem pin_tube_labels_ge {r ρ M K : ℝ} (hr : 0 < r) (hrρ : 10 * r ≤ ρ)
    (hρ2 : 142 * ρ ≤ 1 / 2) (hK : 0 < K)
    {Q : Finset E2} {S : Finset (E2 × E2)} {cls tb : E2 × E2 → E2 × E2}
    (hS : ∀ q ∈ S, q.1 ∈ Q ∧ ‖q.2‖ = 1) (hQ4 : ∀ p ∈ Q, ‖p‖ ≤ 4)
    (harcmin : ∀ p ∈ Q, ∀ e ∈ bushOf S p, M ≤ K * ((arcNormals ρ S p e).card : ℝ))
    (hcls4 : ∀ q ∈ S, ‖(cls q).1‖ ≤ 4)
    (hgeo : ∀ q ∈ S, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    (htb4 : ∀ q ∈ S, ‖(tb (cls q)).1‖ ≤ 4 ∧ ‖(tb (cls q)).2‖ = 1)
    (htb : ∀ q ∈ S, |inner ℝ ((cls q).1 - (tb (cls q)).1) (tb (cls q)).2| < 9 * ρ ∧
      (dist (cls q).2 (tb (cls q)).2 < ρ ∨ dist (cls q).2 (-(tb (cls q)).2) < ρ))
    (hsep : ∀ x ∈ S.image (fun a => tb (cls a)), ∀ y ∈ S.image (fun a => tb (cls a)), x ≠ y →
      StripSep ρ x y)
    (hbal : Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement.Balanced S
      (fun q => (q.1, tb (cls q))) K)
    {q : E2 × E2} (hq : q ∈ S) :
    M / (K ^ 2 * arcTubeConst) ≤
      ((S.filter (fun a => a.1 = q.1 ∧ tb (cls a) = tb (cls q))).card : ℝ) := by
  classical
  have hCp : 0 < arcTubeConst := by rw [arcTubeConst]; norm_num
  have hqQ := (hS q hq).1
  have hsh := shared_tubes_pin hbal hq
  have hpt := pinTubes_le_arcs (p := q.1) hr hrρ hρ2 (hQ4 _ hqQ) hcls4 hgeo htb4 htb hsep
  have hμ : ∀ e ∈ bushOf S q.1, M / K ≤ ((arcNormals ρ S q.1 e).card : ℝ) := by
    intro e he
    rw [div_le_iff₀ hK]
    linarith [harcmin q.1 hqQ e he]
  have hab := arcs_mul_le_bush hμ
  set A : ℝ := (((bushOf S q.1).image (arcOf ρ)).card : ℝ) with hA
  set mq : ℝ := ((S.filter (fun a => a.1 = q.1 ∧ tb (cls a) = tb (cls q))).card : ℝ) with hmq
  have hApos : 0 < A := by
    have hmem : q.2 ∈ bushOf S q.1 := by rw [mem_bushOf]; exact hq
    have : ((bushOf S q.1).image (arcOf ρ)).Nonempty := ⟨_, Finset.mem_image_of_mem _ hmem⟩
    rw [hA]; exact_mod_cast Finset.card_pos.mpr this
  have hmq0 : 0 ≤ mq := by positivity
  have hchain : A * (M / K) ≤ A * (arcTubeConst * (K * mq)) := by
    calc A * (M / K) ≤ (bushOf S q.1).card := hab
      _ ≤ (pinTubes S cls tb q.1).card * (K * mq) := hsh
      _ ≤ (arcTubeConst * A) * (K * mq) := by
          apply mul_le_mul_of_nonneg_right hpt (by positivity)
      _ = A * (arcTubeConst * (K * mq)) := by ring
  have hchain' : M / K ≤ arcTubeConst * (K * mq) := le_of_mul_le_mul_left hchain hApos
  rw [div_le_iff₀ (by positivity)]
  have : M ≤ K * (arcTubeConst * (K * mq)) := by
    rw [div_le_iff₀ hK] at hchain'; linarith
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.tubes_upper, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowCounts.lean:146-212, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Upper count of the occupied tubes at a palette index** (`coarse_lines_count`): with the
two-ends radius `c` of `line_frostman` (`r^(-κ) c^(1-s) ≤ 1/2`), the occupied `palScale j`-tubes
satisfy `#tubes · (avg / (K² arcTubeConst))² ≤ quadConst · #lines`, where `avg` is the
average number of normals of a reference pin per occupied arc. -/
theorem HighConfig.tubes_upper (hC : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {j : ℕ} (hj : j ≤ n)
    (hrρ : 10 * r ≤ palScale r n j) (hρ2 : 142 * palScale r n j ≤ 1 / 2)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) {c : ℝ} (hrc : r ≤ c)
    (hcfar : r ^ (-κ) * c ^ (1 - s) ≤ 1 / 2) :
    ((S.image (fun q => tb j (cls q))).card : ℝ) *
        (arcAvg (palScale r n j) S p₀ / ((r ^ (-ε)) ^ 2 * arcTubeConst)) ^ 2 ≤
      quadConst r s ε (r ^ (-ε)) c * (S.image cls).card := by
  classical
  have hr := hC.fail.r_pos
  have hK : 0 < r ^ (-ε) := Real.rpow_pos_of_pos hr _
  have hc : 0 < c := lt_of_lt_of_le hr hrc
  obtain ⟨htbJ₁, htbJ₀, hJ₀4, hJ₁n, hJ₁sep, htbgeo⟩ := hC.tube_facts hj
  have hS : ∀ q ∈ S, q.1 ∈ S.image Prod.fst ∧ ‖q.2‖ = 1 := fun q hq =>
    ⟨Finset.mem_image_of_mem _ hq, (hC.label_facts hq).2.2.1⟩
  have hQ4 : ∀ p ∈ S.image Prod.fst, ‖p‖ ≤ 4 := fun p hp => hC.failS.P_norm p hp
  have harcmin : ∀ p ∈ S.image Prod.fst, ∀ e ∈ bushOf S p,
      arcAvg (palScale r n j) S p₀ ≤ r ^ (-ε) * (arcNormals (palScale r n j) S p e).card := by
    intro p _ e he
    have hpe : (p, e) ∈ S := by rw [← mem_bushOf]; exact he
    exact (hC.arc_avg_bounds hj hp₀ (p, e) hpe).2
  have hcls4 : ∀ q ∈ S, ‖(cls q).1‖ ≤ 4 := fun q hq => (hC.label_facts hq).2.2.2.2.1
  have hgeo : ∀ q ∈ S, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r) := fun q hq =>
    (hC.label_facts hq).2.2.2.2.2.2
  have htb4 : ∀ q ∈ S, ‖(tb j (cls q)).1‖ ≤ 4 ∧ ‖(tb j (cls q)).2‖ = 1 := fun q hq =>
    hJ₁n _ (htbJ₁ _ (hC.label_facts hq).2.2.2.1)
  have htb : ∀ q ∈ S, |inner ℝ ((cls q).1 - (tb j (cls q)).1) (tb j (cls q)).2| <
      9 * palScale r n j ∧ (dist (cls q).2 (tb j (cls q)).2 < palScale r n j ∨
        dist (cls q).2 (-(tb j (cls q)).2) < palScale r n j) := fun q hq =>
    htbgeo _ (hC.label_facts hq).2.2.2.1
  have hsep : ∀ x ∈ S.image (fun a => tb j (cls a)), ∀ y ∈ S.image (fun a => tb j (cls a)),
      x ≠ y → StripSep (palScale r n j) x y := by
    intro x hx y hy hxy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hy
    exact hJ₁sep _ (htbJ₁ _ (hC.label_facts hq).2.2.2.1) _ (htbJ₁ _ (hC.label_facts hq').2.2.2.1) hxy
  have hlow : ∀ q ∈ S, arcAvg (palScale r n j) S p₀ / ((r ^ (-ε)) ^ 2 * arcTubeConst) ≤
      ((S.filter (fun a => a.1 = q.1 ∧ tb j (cls a) = tb j (cls q))).card : ℝ) :=
    fun q hq => pin_tube_labels_ge hr hrρ hρ2 hK hS hQ4 harcmin hcls4 hgeo htb4 htb hsep
      (hC.bal_pin_tube j hj) hq
  have hcls1D : ∀ q ∈ D, ‖(cls q).2‖ = 1 := fun q hq =>
    (hC.fail.D_mem _ (hC.lines_sub (hC.cls_mem q hq))).2
  have hfar : ∀ q ∈ S, 2 * ((((S.filter (fun q' => cls q' = cls q)).filter
      (fun q' => dist q'.1 q.1 < c)).card : ℝ)) ≤ (S.filter (fun q' => cls q' = cls q)).card := by
    intro q hq
    have h1 := hC.line_frostman q hq c hrc
    have h0 : (0 : ℝ) ≤ (S.filter (fun q' => cls q' = cls q)).card := Nat.cast_nonneg _
    nlinarith
  have hquad : ∀ q₀ ∈ S,
      ((S.filter (fun q => q.1 = q₀.1 ∧ tb j (cls q) = tb j (cls q₀))).card : ℝ) ^ 2 ≤
        quadConst r s ε (r ^ (-ε)) c *
          ((S.filter (fun q => tb j (cls q) = tb j (cls q₀))).image cls).card := by
    intro q₀ hq₀
    have := tube_quadratic_of_fail (tb := tb j) hC.fail hs0 hs1 hc hK hcls1D hC.cls_geo hC.sub
      (hC.bal_pin_tube j hj) hC.bal_cls hfar hq₀
    unfold quadConst
    exact this
  have hm0 : 0 ≤ arcAvg (palScale r n j) S p₀ / ((r ^ (-ε)) ^ 2 * arcTubeConst) := by
    unfold arcAvg
    have : 0 < arcTubeConst := by rw [arcTubeConst]; norm_num
    positivity
  exact coarse_lines_count hm0 (quadConst_nonneg hr hK.le hc) hlow hquad

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.card_image_ge_of_fibers, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseTubeCounts.lean:140-156, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A set of labels with at most `L` labels per `δ`-tube meets at least `#labels / L` tubes. -/
theorem card_image_ge_of_fibers {L : ℝ} {A S : Finset (E2 × E2)} (hAS : A ⊆ S)
    {f : E2 × E2 → E2 × E2} (hL : ∀ q ∈ A, ((S.filter (fun q' => f q' = f q)).card : ℝ) ≤ L) :
    (A.card : ℝ) ≤ (A.image f).card * L := by
  classical
  have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := A) (t := A.image f)
    (fun q hq => Finset.mem_image_of_mem f hq)
  have h2 : ∀ b ∈ A.image f, ((A.filter (fun q => f q = b)).card : ℝ) ≤ L := by
    intro b hb
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    have hsub : A.filter (fun q' => f q' = f q) ⊆ S.filter (fun q' => f q' = f q) :=
      Finset.filter_subset_filter _ hAS
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hL q hq)
  calc (A.card : ℝ) = ∑ b ∈ A.image f, ((A.filter (fun q => f q = b)).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ _b ∈ A.image f, L := Finset.sum_le_sum h2
    _ = (A.image f).card * L := by rw [Finset.sum_const, nsmul_eq_mul]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

end WZAdaptation
