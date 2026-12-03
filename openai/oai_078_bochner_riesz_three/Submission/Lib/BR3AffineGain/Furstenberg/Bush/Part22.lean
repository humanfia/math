-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part22.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part21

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
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.card_le_of_frame, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/StripCode.lean:100-144, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Separated labels whose strips contain `y` and whose normals are nearly
orthogonal to a unit vector `u` (`|⟪e, u⟫| ≤ amax`, `⟪e, u⟫ ^ 2 ≤ 1/2`) are at most
`2 (64 amax / r + 2) * 6`. -/
lemma card_le_of_frame {u y : E2} {r amax : ℝ} (hu : ‖u‖ = 1) (hr : 0 < r) (hamax : 0 ≤ amax)
    (Jy : Finset (E2 × E2)) (hsep : (Jy : Set (E2 × E2)).Pairwise (StripSep r))
    (hJ : ∀ j ∈ Jy, ‖j.2‖ = 1 ∧ ‖y - j.1‖ ≤ 8 ∧ (inner ℝ j.2 u) ^ 2 ≤ 1 / 2 ∧
      |inner ℝ j.2 u| ≤ amax ∧ |inner ℝ (y - j.1) j.2| < r) :
    (Jy.card : ℝ) ≤ 12 * (64 * amax / r + 2) := by
  set s := r / 32 with hsdef
  set s' := r / 2 with hs'def
  have hs : 0 < s := by positivity
  have hs' : 0 < s' := by positivity
  let box : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc (0 : ℤ) 1 ×ˢ (Finset.Icc ⌊-(amax / s)⌋ ⌊amax / s⌋ ×ˢ Finset.Icc ⌊-(r / s')⌋ ⌊r / s'⌋)
  have hmaps : Set.MapsTo (stripCode u y s s') (Jy : Set (E2 × E2)) (box : Set (ℤ × ℤ × ℤ)) := by
    intro j hj
    obtain ⟨_, _, _, ha, hc⟩ := hJ j hj
    simp only [box, stripCode, Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
    refine ⟨⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩,
      ⟨Int.floor_le_floor ?_, Int.floor_le_floor ?_⟩, ⟨Int.floor_le_floor ?_, Int.floor_le_floor ?_⟩⟩
    · rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_le.mp ha).1 hs.le
    · exact div_le_div_of_nonneg_right (abs_le.mp ha).2 hs.le
    · rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_lt.mp hc).1.le hs'.le
    · exact div_le_div_of_nonneg_right (abs_lt.mp hc).2.le hs'.le
  have hinj := stripCode_injOn (Jy := (Jy : Set (E2 × E2))) hu hs hs' (by rw [hsdef, hs'def]; linarith)
    hsep (fun j hj => ⟨(hJ j hj).1, (hJ j hj).2.1, (hJ j hj).2.2.1⟩)
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  have hbox : (box.card : ℝ) ≤ 12 * (64 * amax / r + 2) := by
    simp only [box, Finset.card_product]
    push_cast
    have h1 : ((Finset.Icc (0 : ℤ) 1).card : ℝ) = 2 := by simp
    have hrs' : r / s' = 2 := by rw [hs'def]; field_simp
    have has : amax / s = 32 * amax / r := by rw [hsdef]; field_simp
    have h2 : ((Finset.Icc ⌊-(amax / s)⌋ ⌊amax / s⌋).card : ℝ) ≤ 2 * (32 * amax / r) + 2 :=
      (card_Icc_floor_le (x := amax / s) (by positivity)).trans_eq (by rw [has])
    have h3 : ((Finset.Icc ⌊-(r / s')⌋ ⌊r / s'⌋).card : ℝ) ≤ 2 * 2 + 2 :=
      (card_Icc_floor_le (x := r / s') (by positivity)).trans_eq (by rw [hrs'])
    rw [h1]
    have h2' : 0 ≤ ((Finset.Icc ⌊-(amax / s)⌋ ⌊amax / s⌋).card : ℝ) := Nat.cast_nonneg _
    calc 2 * (((Finset.Icc ⌊-(amax / s)⌋ ⌊amax / s⌋).card : ℝ) *
          ((Finset.Icc ⌊-(r / s')⌋ ⌊r / s'⌋).card : ℝ))
        ≤ 2 * ((2 * (32 * amax / r) + 2) * (2 * 2 + 2)) := by
          gcongr
      _ = 12 * (64 * amax / r + 2) := by ring
  exact (Nat.cast_le.mpr hcard).trans hbox

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.inner_ax0, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/StripCount.lean:25-26, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma inner_ax0 (e : E2) : inner ℝ e ax0 = e 0 := by
  rw [inner_coords]; simp [ax0]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.inner_ax1, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/StripCount.lean:28-29, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma inner_ax1 (e : E2) : inner ℝ e ax1 = e 1 := by
  rw [inner_coords]; simp [ax1]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.norm_ax0, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/StripCount.lean:19-20, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma norm_ax0 : ‖ax0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [ax0]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.norm_ax1, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/StripCount.lean:22-23, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma norm_ax1 : ‖ax1‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [ax1]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.card_strips_through_point, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/StripCount.lean:31-71, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- One-point bound. -/
lemma card_strips_through_point {r : ℝ} (hr : 0 < r) (J : Finset (E2 × E2))
    (hJ : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1) (hsep : (J : Set (E2 × E2)).Pairwise (StripSep r))
    {y : E2} (hy : ‖y‖ ≤ 4) :
    ((J.filter (fun j => |inner ℝ (y - j.1) j.2| < r)).card : ℝ) ≤ 1536 / r + 48 := by
  classical
  set F := J.filter (fun j => |inner ℝ (y - j.1) j.2| < r) with hF
  set F0 := F.filter (fun j => (j.2 0) ^ 2 ≤ 1 / 2) with hF0
  set F1 := F.filter (fun j => ¬ (j.2 0) ^ 2 ≤ 1 / 2) with hF1
  have hsplit : F.card = F0.card + F1.card := (Finset.card_filter_add_card_filter_not _).symm
  have hsepF : ∀ G ⊆ F, (G : Set (E2 × E2)).Pairwise (StripSep r) := fun G hG =>
    hsep.mono (fun x hx => (Finset.mem_filter.mp (hG hx)).1)
  have hmemF : ∀ j ∈ F, ‖j.2‖ = 1 ∧ ‖y - j.1‖ ≤ 8 ∧ |inner ℝ (y - j.1) j.2| < r := by
    intro j hj
    obtain ⟨hjJ, hjr⟩ := Finset.mem_filter.mp hj
    exact ⟨(hJ j hjJ).2, norm_le_eight_of_norm_le_four hy (hJ j hjJ).1, hjr⟩
  have hb0 : (F0.card : ℝ) ≤ 12 * (64 * 1 / r + 2) := by
    apply card_le_of_frame norm_ax0 hr zero_le_one F0 (hsepF F0 (Finset.filter_subset _ _))
    intro j hj
    obtain ⟨hjF, hj0⟩ := Finset.mem_filter.mp hj
    obtain ⟨he, hy8, hjr⟩ := hmemF j hjF
    refine ⟨he, hy8, by rw [inner_ax0]; exact hj0, ?_, hjr⟩
    calc |inner ℝ j.2 ax0| ≤ ‖j.2‖ * ‖ax0‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [he, norm_ax0]; norm_num
  have hb1 : (F1.card : ℝ) ≤ 12 * (64 * 1 / r + 2) := by
    apply card_le_of_frame norm_ax1 hr zero_le_one F1 (hsepF F1 (Finset.filter_subset _ _))
    intro j hj
    obtain ⟨hjF, hj0⟩ := Finset.mem_filter.mp hj
    obtain ⟨he, hy8, hjr⟩ := hmemF j hjF
    refine ⟨he, hy8, ?_, ?_, hjr⟩
    · rw [inner_ax1]
      have h := norm_sq_coords j.2
      rw [he] at h
      replace hj0 := not_le.mp hj0
      nlinarith
    · calc |inner ℝ j.2 ax1| ≤ ‖j.2‖ * ‖ax1‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [he, norm_ax1]; norm_num
  have : (F.card : ℝ) = F0.card + F1.card := by exact_mod_cast hsplit
  rw [this]
  have : 12 * (64 * 1 / r + 2) + 12 * (64 * 1 / r + 2) = 1536 / r + 48 := by ring
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.card_strips_through_two_points, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/StripCount.lean:73-112, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Two-point bound. -/
lemma card_strips_through_two_points {r : ℝ} (hr : 0 < r) (J : Finset (E2 × E2))
    (hJ : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1) (hsep : (J : Set (E2 × E2)).Pairwise (StripSep r))
    {y y' : E2} (hy : ‖y‖ ≤ 4) (hd : 4 * r ≤ ‖y - y'‖) :
    ((J.filter (fun j => |inner ℝ (y - j.1) j.2| < r ∧ |inner ℝ (y' - j.1) j.2| < r)).card : ℝ) ≤
      1536 / ‖y - y'‖ + 24 := by
  classical
  set d := ‖y - y'‖ with hddef
  have hd0 : 0 < d := by linarith
  set u : E2 := d⁻¹ • (y - y') with hudef
  have hu : ‖u‖ = 1 := by
    rw [hudef, norm_smul, norm_inv, norm_norm, ← hddef]; field_simp
  set F := J.filter (fun j => |inner ℝ (y - j.1) j.2| < r ∧ |inner ℝ (y' - j.1) j.2| < r)
  have hbound := card_le_of_frame (y := y) (amax := 2 * r / d) hu hr (by positivity) F
    (hsep.mono (fun x hx => (Finset.mem_filter.mp hx).1)) ?_
  · have : 12 * (64 * (2 * r / d) / r + 2) = 1536 / d + 24 := by field_simp; ring
    linarith
  intro j hj
  obtain ⟨hjJ, h1, h2⟩ := Finset.mem_filter.mp hj
  have he := (hJ j hjJ).2
  have hinner : inner ℝ j.2 u = d⁻¹ * (inner ℝ (y - j.1) j.2 - inner ℝ (y' - j.1) j.2) := by
    rw [hudef, inner_smul_right, real_inner_comm]
    congr 1
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm j.2 y, real_inner_comm j.2 y']
    ring
  have habs : |inner ℝ j.2 u| ≤ 2 * r / d := by
    rw [hinner, abs_mul, abs_inv, abs_of_pos hd0]
    have : |inner ℝ (y - j.1) j.2 - inner ℝ (y' - j.1) j.2| ≤ 2 * r := by
      have := abs_sub (inner ℝ (y - j.1) j.2) (inner ℝ (y' - j.1) j.2)
      linarith
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right this hd0.le
  have hsmall : 2 * r / d ≤ 1 / 2 := by
    rw [div_le_iff₀ hd0]; linarith
  refine ⟨he, norm_le_eight_of_norm_le_four hy (hJ j hjJ).1, ?_, habs, h1⟩
  have : |inner ℝ j.2 u| ≤ 1 / 2 := habs.trans hsmall
  have h0 : 0 ≤ |inner ℝ j.2 u| := abs_nonneg _
  rw [← sq_abs]
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.exists_shell_count, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/RichStrip.lean:93-124, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Finset
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The number of dyadic shells, in terms of `log (1 / r)`. -/
lemma exists_shell_count {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ K : ℕ, 8 < 2 ^ K * (4 * r) ∧ (K : ℝ) ≤ 2 + 3 / 2 * Real.log (1 / r) := by
  classical
  have hex : ∃ K : ℕ, 8 < 2 ^ K * (4 * r) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (8 / (4 * r)) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, by rwa [div_lt_iff₀ (by positivity)] at hn⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  set K := Nat.find hex with hKdef
  have hK0 : K ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [← hKdef, h0] at this
    simp at this; linarith
  obtain ⟨m, hm⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  have hmin := Nat.find_min hex (show m < K by omega)
  have hle : (2 : ℝ) ^ m ≤ 2 / r := by
    rw [le_div_iff₀ hr]; replace hmin := not_lt.mp hmin; linarith
  have hlog : (m : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log (1 / r) := by
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at h1
    rw [show (2 : ℝ) / r = 2 * (1 / r) by ring, Real.log_mul (by norm_num) (by positivity)] at h1
    exact h1
  have hl2 := Real.log_two_gt_d9
  have hlr : 0 ≤ Real.log (1 / r) := Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)
  have hm' : (m : ℝ) ≤ 1 + 3 / 2 * Real.log (1 / r) := by
    by_contra hcon
    replace hcon := not_le.mp hcon
    have : (1 + 3 / 2 * Real.log (1 / r)) * Real.log 2 < (m : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_right hcon (by linarith)
    nlinarith
  rw [hm]; push_cast; linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.shell_sum, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/RichStrip.lean:33-91, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Finset
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Dyadic shells: `∑ 1 / |y - y'|` over far points is `≤ 2 C K #Y`. -/
lemma shell_sum {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (Y : Finset E2) (y : E2)
    (hY8 : ∀ y' ∈ Y, ‖y - y'‖ ≤ 8)
    (hFr : ∀ (x : E2) (ρ : ℝ), r ≤ ρ →
      ((Y.filter (fun z => z ∈ Metric.closedBall x ρ)).card : ℝ) ≤ C * ρ * Y.card)
    (K : ℕ) (hK : 8 < 2 ^ K * (4 * r)) :
    ∑ y' ∈ Y.filter (fun z => 4 * r ≤ ‖y - z‖), 1 / ‖y - y'‖ ≤ 2 * C * K * Y.card := by
  classical
  set f : E2 → ℝ := fun y' => ∑ k ∈ range K,
    if y' ∈ Metric.closedBall y (2 ^ (k + 1) * (4 * r)) then 1 / (2 ^ k * (4 * r)) else 0 with hfdef
  have hf0 : ∀ y', 0 ≤ f y' := by
    intro y'; apply Finset.sum_nonneg; intro k _; split_ifs <;> positivity
  have hpt : ∀ y' ∈ Y.filter (fun z => 4 * r ≤ ‖y - z‖), 1 / ‖y - y'‖ ≤ f y' := by
    intro y' hy'
    obtain ⟨hy'Y, hfar⟩ := Finset.mem_filter.mp hy'
    set d := ‖y - y'‖ with hddef
    have h4r : 0 < 4 * r := by positivity
    have hd0 : 0 < d := lt_of_lt_of_le h4r hfar
    have hx1 : 1 ≤ d / (4 * r) := by rw [le_div_iff₀ h4r]; linarith
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx1 (by norm_num : (1 : ℝ) < 2)
    rw [le_div_iff₀ h4r] at hn1
    rw [div_lt_iff₀ h4r] at hn2
    have hnK : n < K := by
      have : (2 : ℝ) ^ n < 2 ^ K := by
        have h8 := hY8 y' hy'Y
        have : 2 ^ n * (4 * r) < 2 ^ K * (4 * r) := by linarith
        exact lt_of_mul_lt_mul_right this h4r.le
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
    have hmem : y' ∈ Metric.closedBall y (2 ^ (n + 1) * (4 * r)) := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hn2.le
    have hterm : 1 / d ≤ 1 / (2 ^ n * (4 * r)) :=
      one_div_le_one_div_of_le (by positivity) hn1
    calc 1 / d ≤ 1 / (2 ^ n * (4 * r)) := hterm
      _ = (if y' ∈ Metric.closedBall y (2 ^ (n + 1) * (4 * r)) then
            1 / (2 ^ n * (4 * r)) else 0) := by rw [ite_eq_left_iff.mpr (fun h => absurd hmem h)]
      _ ≤ f y' := by
          apply Finset.single_le_sum (f := fun k => if y' ∈ Metric.closedBall y
            (2 ^ (k + 1) * (4 * r)) then 1 / (2 ^ k * (4 * r)) else 0) _ (Finset.mem_range.mpr hnK)
          intro k _; split_ifs <;> positivity
  calc ∑ y' ∈ Y.filter (fun z => 4 * r ≤ ‖y - z‖), 1 / ‖y - y'‖
      ≤ ∑ y' ∈ Y.filter (fun z => 4 * r ≤ ‖y - z‖), f y' := Finset.sum_le_sum hpt
    _ ≤ ∑ y' ∈ Y, f y' :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hf0 i)
    _ = ∑ k ∈ range K, ∑ y' ∈ Y, (if y' ∈ Metric.closedBall y (2 ^ (k + 1) * (4 * r)) then
          1 / (2 ^ k * (4 * r)) else 0) := by rw [hfdef]; exact Finset.sum_comm
    _ = ∑ k ∈ range K, (1 / (2 ^ k * (4 * r))) *
          ((Y.filter (fun z => z ∈ Metric.closedBall y (2 ^ (k + 1) * (4 * r)))).card : ℝ) := by
        apply Finset.sum_congr rfl; intro k _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k ∈ range K, (1 / (2 ^ k * (4 * r))) * (C * (2 ^ (k + 1) * (4 * r)) * Y.card) := by
        apply Finset.sum_le_sum; intro k _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply hFr
        have : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
        nlinarith
    _ = ∑ k ∈ range K, 2 * C * Y.card := by
        apply Finset.sum_congr rfl; intro k _
        field_simp; ring
    _ = 2 * C * K * Y.card := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.sum_sq_card_filter, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/RichStrip.lean:18-31, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Finset
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma sum_sq_card_filter (Y : Finset E2) (J : Finset (E2 × E2)) (S : E2 × E2 → E2 → Prop)
    [∀ j y, Decidable (S j y)] :
    ∑ j ∈ J, ((Y.filter (S j)).card : ℝ) ^ 2 =
      ∑ y ∈ Y, ∑ y' ∈ Y, ((J.filter (fun j => S j y ∧ S j y')).card : ℝ) := by
  have h1 : ∀ j, ((Y.filter (S j)).card : ℝ) = ∑ y ∈ Y, if S j y then (1 : ℝ) else 0 := by
    intro j; rw [Finset.sum_boole]
  simp_rw [h1, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y' _
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl; intro j _
  by_cases h : S j y <;> by_cases h' : S j y' <;> simp [h, h']

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.rich_strip_count_finset, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/RichStrip.lean:126-218, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Finset
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The L² count of rich strips (finset form). -/
theorem rich_strip_count_finset {r C l : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C) (hl : 0 ≤ l)
    (Y : Finset E2) (hYne : Y.Nonempty) (hY4 : ∀ y ∈ Y, ‖y‖ ≤ 4)
    (hFr : ∀ (x : E2) (ρ : ℝ), r ≤ ρ →
      ((Y.filter (fun z => z ∈ Metric.closedBall x ρ)).card : ℝ) ≤ C * ρ * Y.card)
    (J : Finset (E2 × E2)) (hJ : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hsep : (J : Set (E2 × E2)).Pairwise (StripSep r))
    (hrich : ∀ j ∈ J, l * Y.card ≤
      ((Y.filter (fun y => |inner ℝ (y - j.1) j.2| < r)).card : ℝ)) :
    l ^ 2 * J.card ≤ 16000 * C * (1 + Real.log (1 / r)) := by
  obtain ⟨K, hK, hKlog⟩ := exists_shell_count hr hr1
  set S : E2 × E2 → E2 → Prop := fun j y => |inner ℝ (y - j.1) j.2| < r with hSdef
  have hid := sum_sq_card_filter Y J S
  have hlow : (J.card : ℝ) * (l * Y.card) ^ 2 ≤ ∑ j ∈ J, ((Y.filter (S j)).card : ℝ) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum; intro j hj
    have := hrich j hj
    have h0 : 0 ≤ l * Y.card := by positivity
    exact pow_le_pow_left₀ h0 this 2
  have hY8 : ∀ y ∈ Y, ∀ y' ∈ Y, ‖y - y'‖ ≤ 8 := fun y hy y' hy' =>
    norm_le_eight_of_norm_le_four (hY4 y hy) (hY4 y' hy')
  have hrow : ∀ y ∈ Y, ∑ y' ∈ Y, ((J.filter (fun j => S j y ∧ S j y')).card : ℝ) ≤
      (6336 + 3456 * K) * C * Y.card := by
    intro y hy
    rw [← Finset.sum_filter_add_sum_filter_not Y (fun z => 4 * r ≤ ‖y - z‖)]
    have hnear : ∑ y' ∈ Y.filter (fun z => ¬ 4 * r ≤ ‖y - z‖),
        ((J.filter (fun j => S j y ∧ S j y')).card : ℝ) ≤ 6336 * C * Y.card := by
      have hone := card_strips_through_point hr J hJ hsep (hY4 y hy)
      have h48 : (48 : ℝ) ≤ 48 / r := by rw [le_div_iff₀ hr]; nlinarith
      calc ∑ y' ∈ Y.filter (fun z => ¬ 4 * r ≤ ‖y - z‖),
            ((J.filter (fun j => S j y ∧ S j y')).card : ℝ)
          ≤ ∑ y' ∈ Y.filter (fun z => ¬ 4 * r ≤ ‖y - z‖), (1584 / r) := by
            apply Finset.sum_le_sum; intro y' _
            have hsub : J.filter (fun j => S j y ∧ S j y') ⊆
                J.filter (fun j => |inner ℝ (y - j.1) j.2| < r) :=
              Finset.monotone_filter_right _ (fun j _ h => h.1)
            have h1 := (Nat.cast_le (α := ℝ).mpr (Finset.card_mono hsub)).trans hone
            have : (1536 / r + 48 : ℝ) ≤ 1584 / r := by
              have : (1584 : ℝ) / r = 1536 / r + 48 / r := by ring
              linarith
            linarith
        _ = ((Y.filter (fun z => ¬ 4 * r ≤ ‖y - z‖)).card : ℝ) * (1584 / r) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C * (4 * r) * Y.card) * (1584 / r) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hsub : Y.filter (fun z => ¬ 4 * r ≤ ‖y - z‖) ⊆
                Y.filter (fun z => z ∈ Metric.closedBall y (4 * r)) := by
              apply Finset.monotone_filter_right; intro z _ hz
              rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
              exact (not_le.mp hz).le
            exact (Nat.cast_le.mpr (Finset.card_mono hsub)).trans (hFr y (4 * r) (by linarith))
        _ = 6336 * C * Y.card := by field_simp; ring
    have hfar : ∑ y' ∈ Y.filter (fun z => 4 * r ≤ ‖y - z‖),
        ((J.filter (fun j => S j y ∧ S j y')).card : ℝ) ≤ 3456 * K * C * Y.card := by
      have hshell := shell_sum hr hC Y y (hY8 y hy) hFr K hK
      calc ∑ y' ∈ Y.filter (fun z => 4 * r ≤ ‖y - z‖),
            ((J.filter (fun j => S j y ∧ S j y')).card : ℝ)
          ≤ ∑ y' ∈ Y.filter (fun z => 4 * r ≤ ‖y - z‖), 1728 * (1 / ‖y - y'‖) := by
            apply Finset.sum_le_sum; intro y' hy'
            obtain ⟨hy'Y, hfar⟩ := Finset.mem_filter.mp hy'
            have htwo := card_strips_through_two_points hr J hJ hsep (hY4 y hy) hfar
            have hd8 := hY8 y hy y' hy'Y
            have hd0 : 0 < ‖y - y'‖ := by linarith
            have h24 : (24 : ℝ) ≤ 192 / ‖y - y'‖ := by rw [le_div_iff₀ hd0]; nlinarith
            calc ((J.filter (fun j => S j y ∧ S j y')).card : ℝ) ≤ 1536 / ‖y - y'‖ + 24 := htwo
              _ ≤ 1536 / ‖y - y'‖ + 192 / ‖y - y'‖ := by linarith
              _ = 1728 * (1 / ‖y - y'‖) := by ring
        _ = 1728 * ∑ y' ∈ Y.filter (fun z => 4 * r ≤ ‖y - z‖), 1 / ‖y - y'‖ := by
            rw [Finset.mul_sum]
        _ ≤ 1728 * (2 * C * K * Y.card) := by
            apply mul_le_mul_of_nonneg_left hshell (by norm_num)
        _ = 3456 * K * C * Y.card := by ring
    linarith
  have htot : ∑ y ∈ Y, ∑ y' ∈ Y, ((J.filter (fun j => S j y ∧ S j y')).card : ℝ) ≤
      Y.card * ((6336 + 3456 * K) * C * Y.card) := by
    calc _ ≤ ∑ y ∈ Y, (6336 + 3456 * K) * C * Y.card := Finset.sum_le_sum hrow
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hYne.card_pos
  have key : (J.card : ℝ) * (l * Y.card) ^ 2 ≤ Y.card * ((6336 + 3456 * K) * C * Y.card) :=
    hlow.trans (hid ▸ htot)
  have key2 : (J.card : ℝ) * l ^ 2 ≤ (6336 + 3456 * K) * C := by
    have h2 : ((J.card : ℝ) * l ^ 2) * (Y.card : ℝ) ^ 2 ≤ ((6336 + 3456 * K) * C) * (Y.card : ℝ) ^ 2 := by
      calc ((J.card : ℝ) * l ^ 2) * (Y.card : ℝ) ^ 2 = (J.card : ℝ) * (l * Y.card) ^ 2 := by ring
        _ ≤ Y.card * ((6336 + 3456 * K) * C * Y.card) := key
        _ = ((6336 + 3456 * K) * C) * (Y.card : ℝ) ^ 2 := by ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hlr : 0 ≤ Real.log (1 / r) := Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)
  have hK3 : (6336 + 3456 * (K : ℝ)) * C ≤ (6336 + 3456 * (2 + 3 / 2 * Real.log (1 / r))) * C := by
    apply mul_le_mul_of_nonneg_right _ hC; linarith
  calc l ^ 2 * J.card = (J.card : ℝ) * l ^ 2 := by ring
    _ ≤ (6336 + 3456 * K) * C := key2
    _ ≤ (6336 + 3456 * (2 + 3 / 2 * Real.log (1 / r))) * C := hK3
    _ ≤ 16000 * C * (1 + Real.log (1 / r)) := by nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.wide_rich_strip_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/WideStripSecondMoment.lean:12-37, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Rich-count proof adapted from workspace o157/x0675 High/WideIncidence.lean.
--     Ported from internal o141, session x0563's WideIncidence.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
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

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.wide_strip_second_moment, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/WideStripSecondMoment.lean:39-74, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Rich-count proof adapted from workspace o157/x0675 High/WideIncidence.lean.
--     Ported from internal o141, session x0563's WideIncidence.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A second moment for separated tube labels whose incidence strips are
wider than the separation scale. This accommodates maximal coarse-tube
assignments without changing their classes or choosing a coordinate grid. -/
theorem wide_strip_second_moment {r w C : ℝ} (hr : 0 < r) (hrw : r ≤ w)
    (hw2 : w ≤ 1 / 2) (hC : 0 ≤ C)
    (Y : Finset E2) (hYne : Y.Nonempty) (hY4 : ∀ y ∈ Y, ‖y‖ ≤ 4)
    (hFr : ∀ x ρ, r ≤ ρ →
      ((Y.filter (fun z => z ∈ Metric.closedBall x ρ)).card : ℝ) ≤ C * ρ * Y.card)
    (J : Finset (E2 × E2)) (hJ : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hsep : (J : Set (E2 × E2)).Pairwise (StripSep r))
    (K : ℕ) (hK : (Y.card : ℝ) ≤ (2 : ℝ) ^ K)
    (d : E2 × E2 → ℕ)
    (hd : ∀ j ∈ J, d j ≤
      (Y.filter (fun y => |inner ℝ (y - j.1) j.2| < w)).card) :
    (∑ j ∈ J, (d j : ℝ) ^ 2) ≤
      64000 * (64 * w / r + 2) * (36 * w / r + 2) *
        C * (1 + Real.log (1 / w)) * (2 * K + 1) * (Y.card : ℝ) ^ 2 := by
  classical
  have hY : (0 : ℝ) < Y.card := Nat.cast_pos.mpr hYne.card_pos
  let B : ℝ := 32000 * (64 * w / r + 2) * (36 * w / r + 2) *
    C * (1 + Real.log (1 / w))
  have hh := second_moment_of_weak_quadratic J d K (B * (Y.card : ℝ) ^ 2)
    (fun j hj => (Nat.cast_le.mpr ((hd j hj).trans (Finset.card_filter_le _ _))).trans hK)
    (by
      intro a ha S hSJ hrich
      have hcount := wide_rich_strip_count hr hrw hw2 hC (div_nonneg ha.le hY.le)
        Y hYne hY4 hFr S (fun j hj => hJ j (hSJ hj)) (hsep.mono hSJ)
        (fun j hj => by
          have hc : a ≤ ((Y.filter (fun y => |inner ℝ (y - j.1) j.2| < w)).card : ℝ) :=
            (hrich j hj).trans (Nat.cast_le.mpr (hd j (hSJ hj)))
          simpa only [div_mul_cancel₀ _ hY.ne'] using hc)
      have hmul := mul_le_mul_of_nonneg_right hcount (sq_nonneg (Y.card : ℝ))
      have hid : (a / (Y.card : ℝ)) ^ 2 * (S.card : ℝ) * (Y.card : ℝ) ^ 2 =
          a ^ 2 * S.card := by field_simp
      rwa [hid] at hmul)
  convert hh using 1 <;> dsimp only [B] <;> ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.tube_cells_second_moment, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/TubeSecondMoment.lean:43-89, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Count occupied cells using one injectively assigned representative per
cell. The tubes may be any separated family, including a maximal family. -/
theorem tube_cells_second_moment {ι : Type*} [DecidableEq ι]
    (D J : Finset (E2 × E2)) (cls tube : E2 × E2 → E2 × E2)
    (P : Finset E2) (cell : E2 → ι) (point : ι → E2)
    (hP : P.Nonempty) (hinj : Set.InjOn point (↑(P.image cell) : Set ι))
    {r w C : ℝ} (hr : 0 < r) (hrw : r ≤ w) (hw2 : w ≤ 1 / 2) (hC : 0 ≤ C)
    (hpoint : ∀ c ∈ P.image cell, ‖point c‖ ≤ 4)
    (hFr : ∀ x ρ, r ≤ ρ →
      ((((P.image cell).image point).filter (fun y => y ∈ Metric.closedBall x ρ)).card : ℝ) ≤
        C * ρ * (P.image cell).card)
    (hT : ∀ t ∈ J.image tube, ‖t.1‖ ≤ 4 ∧ ‖t.2‖ = 1)
    (hsep : (J.image tube : Set (E2 × E2)).Pairwise
      (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.StripSep r))
    (hinc : ∀ t ∈ J.image tube, ∀ c ∈ tubeCells D cls P cell J tube t,
      |inner ℝ (point c - t.1) t.2| < w)
    (K : ℕ) (hK : ((P.image cell).card : ℝ) ≤ (2 : ℝ) ^ K) :
    (∑ t ∈ J.image tube, ((tubeCells D cls P cell J tube t).card : ℝ) ^ 2) ≤
      64000 * (64 * w / r + 2) * (36 * w / r + 2) *
        C * (1 + Real.log (1 / w)) * (2 * K + 1) * ((P.image cell).card : ℝ) ^ 2 := by
  classical
  let Y := (P.image cell).image point
  have hcard : Y.card = (P.image cell).card := Finset.card_image_of_injOn hinj
  have hsub : ∀ t, tubeCells D cls P cell J tube t ⊆ P.image cell := by
    intro t c hc
    obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp hc
    exact cellsHit_subset D cls P cell j hcj
  have hdeg : ∀ t ∈ J.image tube, (tubeCells D cls P cell J tube t).card ≤
      (Y.filter (fun y => |inner ℝ (y - t.1) t.2| < w)).card := by
    intro t ht
    have hmap : (tubeCells D cls P cell J tube t).image point ⊆
        Y.filter (fun y => |inner ℝ (y - t.1) t.2| < w) := by
      intro y hy
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem point (hsub t hc), hinc t ht c hc⟩
    have hh := Finset.card_le_card hmap
    rwa [Finset.card_image_of_injOn (hinj.mono (hsub t))] at hh
  have hh := wide_strip_second_moment hr hrw hw2 hC Y ((hP.image cell).image point)
    (by
      intro y hy
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
      exact hpoint c hc)
    (by simpa only [hcard] using hFr)
    (J.image tube) hT hsep K (by simpa only [hcard] using hK)
    (fun t => (tubeCells D cls P cell J tube t).card) hdeg
  simpa only [hcard] using hh

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_clustered_cover_volume_gain.Parent.fixed_constant_power_bound, obligation o095, Submission/Obl/wz_clustered_cover_volume_gain/Parent/FactorRetention.lean:11-21, lib da2150fe199f.
section
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_clustered_cover_volume_gain.Parent
open Finset MeasureTheory
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A fixed positive constant is absorbed by any prescribed negative power at small scales. -/
theorem fixed_constant_power_bound {C ν : ℝ} (hC : 0 < C) (hν : 0 < ν) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d → C ≤ δ ^ (-ν) := by
  refine ⟨C ^ (-(1 : ℝ) / ν), Real.rpow_pos_of_pos hC _, ?_⟩
  intro δ hδ hδd
  have he : (C ^ (-(1 : ℝ) / ν)) ^ (-ν) = C := by
    rw [← Real.rpow_mul hC.le]
    have hexp : (-(1 : ℝ) / ν) * (-ν) = 1 := by field_simp
    rw [hexp, Real.rpow_one]
  rw [← he]
  exact Real.rpow_le_rpow_of_nonpos hδ hδd (by linarith)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_clustered_cover_volume_gain.Parent
end


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_clustered_cover_volume_gain.Parent.logarithmic_count_power, obligation o095, Submission/Obl/wz_clustered_cover_volume_gain/Parent/DyadicPower.lean:9-48, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_clustered_cover_volume_gain.Parent
open MeasureTheory Set
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The number of dyadic count classes costs an arbitrarily small power when
the family size is polynomially bounded in the reciprocal scale. -/
theorem logarithmic_count_power {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
      ∀ n : ℕ, (n : ℝ) ≤ δ ^ (-D) → (Nat.log 2 n + 1 : ℝ) ≤ δ ^ (-ν) := by
  let q := ν / (2 * D)
  have hq : 0 < q := by dsimp [q]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := 1 / (q * Real.log 2) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨d, hd, hconst⟩ := fixed_constant_power_bound (ν := ν / 2) hC (by positivity)
  refine ⟨min 1 d, lt_min zero_lt_one hd, ?_⟩
  intro δ hδ hδd n hn
  have hδ1 : δ ≤ 1 := hδd.trans (min_le_left _ _)
  by_cases hn0 : n = 0
  · subst n
    simpa using Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (neg_nonpos.mpr hν.le)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hnq : 1 ≤ (n : ℝ) ^ q := Real.one_le_rpow hn1 hq.le
  have hlog := Real.natLog_le_logb n 2
  have hlogpow := Real.log_le_rpow_div hnpos.le hq
  have hnat : (Nat.log 2 n + 1 : ℝ) ≤ C * (n : ℝ) ^ q := by
    calc
      _ ≤ Real.log n / Real.log 2 + 1 := by
        simpa only [Real.logb, Nat.cast_ofNat] using add_le_add hlog (le_refl (1 : ℝ))
      _ ≤ ((n : ℝ) ^ q / q) / Real.log 2 + (n : ℝ) ^ q :=
        add_le_add (div_le_div_of_nonneg_right hlogpow hlog2.le) hnq
      _ = _ := by dsimp [C]; field_simp
  have hpow : (n : ℝ) ^ q ≤ δ ^ (-(ν / 2)) := by
    have hh := Real.rpow_le_rpow hnpos.le hn hq.le
    rw [← Real.rpow_mul hδ.le] at hh
    have he : -D * q = -(ν / 2) := by dsimp [q]; field_simp
    simpa only [he] using hh
  refine hnat.trans ?_
  calc
    C * (n : ℝ) ^ q ≤ δ ^ (-(ν / 2)) * δ ^ (-(ν / 2)) :=
      mul_le_mul (hconst δ hδ (hδd.trans (min_le_right _ _))) hpow
        (Real.rpow_nonneg hnpos.le _) (Real.rpow_nonneg hδ.le _)
    _ = _ := by rw [← Real.rpow_add hδ]; congr 1; ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_clustered_cover_volume_gain.Parent


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_clustered_cover_volume_gain.constant_power_bound, obligation o095, Submission/Obl/wz_clustered_cover_volume_gain/SmallPowers.lean:5-11, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_clustered_cover_volume_gain
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma constant_power_bound {C ν : ℝ} (hC : 0 < C) (hν : 0 < ν) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d → C ≤ δ ^ (-ν) := by
  refine ⟨C ^ (-ν⁻¹), Real.rpow_pos_of_pos hC _, ?_⟩
  intro δ hδ hδd
  have hh := Real.rpow_le_rpow_of_nonpos hδ hδd (neg_nonpos.mpr hν.le)
  rw [← Real.rpow_mul hC.le, show -ν⁻¹ * -ν = 1 by field_simp, Real.rpow_one] at hh
  exact hh

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_clustered_cover_volume_gain


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_clustered_cover_volume_gain.logarithm_power_bound, obligation o095, Submission/Obl/wz_clustered_cover_volume_gain/SmallPowers.lean:58-82, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_clustered_cover_volume_gain
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The elementary logarithmic aspect-ratio loss is also subpower. -/
theorem logarithm_power_bound {M ν : ℝ} (hM : 1 ≤ M) (hν : 0 < ν) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ≤ d →
      1 + Real.log (M / δ) ≤ δ ^ (-ν) := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let C := 1 + M ^ (ν / 2) / (ν / 2)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨d, hd, hbound⟩ := constant_power_bound hC (half_pos hν)
  refine ⟨d, hd, ?_⟩
  intro δ hδ hδ1 hδd
  have hl := Real.log_le_rpow_div (div_pos hM0 hδ).le (half_pos hν)
  rw [Real.div_rpow hM0.le hδ.le] at hl
  have hone : 1 ≤ δ ^ (-(ν / 2)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hpoly : 1 + Real.log (M / δ) ≤ C * δ ^ (-(ν / 2)) := by
    dsimp [C]
    rw [Real.rpow_neg hδ.le]
    rw [Real.rpow_neg hδ.le] at hone
    nlinarith [show M ^ (ν / 2) / δ ^ (ν / 2) / (ν / 2) =
      M ^ (ν / 2) / (ν / 2) * (δ ^ (ν / 2))⁻¹ by ring]
  calc
    _ ≤ C * δ ^ (-(ν / 2)) := hpoly
    _ ≤ δ ^ (-(ν / 2)) * δ ^ (-(ν / 2)) :=
      mul_le_mul_of_nonneg_right (hbound δ hδ hδd) (Real.rpow_nonneg hδ.le _)
    _ = _ := by rw [← Real.rpow_add hδ]; congr 1; ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_clustered_cover_volume_gain


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.tube_second_moment_power_coefficient, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/TubePower.lean:13-69, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The two logarithmic losses and the fixed width/separation ratio cost
an arbitrarily small power of the original fine scale, uniformly over all
coarser tube widths and polynomially many cells. -/
theorem tube_second_moment_power_coefficient {A D ν : ℝ}
    (hA : 1 ≤ A) (hD : 0 < D) (hν : 0 < ν) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ r w : ℝ, 0 < δ → δ ≤ δ₀ →
      0 < r → δ ≤ w → w ≤ 1 / 2 → w ≤ A * r →
      ∀ N : ℕ, (N : ℝ) ≤ δ ^ (-D) →
        (N : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 N + 1) ∧
        64000 * (64 * w / r + 2) * (36 * w / r + 2) *
          (1 + Real.log (1 / w)) * (2 * ((Nat.log 2 N + 1 : ℕ) : ℝ) + 1) ≤
            δ ^ (-ν) := by
  let C₀ : ℝ := 3 * 64000 * (64 * A + 2) * (36 * A + 2)
  obtain ⟨d₁, hd₁, hd₁1, hc⟩ :=
    Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound C₀
      (show 0 < ν / 3 by positivity)
  obtain ⟨d₂, hd₂, hl⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_clustered_cover_volume_gain.logarithm_power_bound
    (M := 1) (by norm_num) (show 0 < ν / 3 by positivity)
  obtain ⟨d₃, hd₃, hn⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_clustered_cover_volume_gain.Parent.logarithmic_count_power
      hD (show 0 < ν / 3 by positivity)
  refine ⟨min d₁ (min d₂ d₃), lt_min hd₁ (lt_min hd₂ hd₃),
    (min_le_left _ _).trans hd₁1, ?_⟩
  intro δ r w hδ hsmall hr hδw hw2 hwr N hN
  have hδd₁ := hsmall.trans (min_le_left _ _)
  have hδd₂ := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδd₃ := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ 1 := hδd₁.trans hd₁1
  have hw : 0 < w := hδ.trans_le hδw
  have hratio : w / r ≤ A := (div_le_iff₀ hr).mpr hwr
  have h64 : 64 * w / r + 2 ≤ 64 * A + 2 := by rw [mul_div_assoc]; linarith
  have h36 : 36 * w / r + 2 ≤ 36 * A + 2 := by rw [mul_div_assoc]; linarith
  let L := δ ^ (-(ν / 3))
  have hL : 1 ≤ L := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hlog : 1 + Real.log (1 / w) ≤ L := by
    calc
      _ ≤ 1 + Real.log (1 / δ) := by
        gcongr
      _ ≤ L := hl δ hδ hδ1 hδd₂
  have hK : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ L := by
    simpa only [Nat.cast_add, Nat.cast_one] using hn δ hδ hδd₃ N hN
  have hK' : 2 * ((Nat.log 2 N + 1 : ℕ) : ℝ) + 1 ≤ 3 * L := by linarith
  have hlog0 : 0 ≤ 1 + Real.log (1 / w) := by
    have hh : 1 ≤ 1 / w := (le_div_iff₀ hw).mpr (by linarith)
    linarith [Real.log_nonneg hh]
  refine ⟨?_, ?_⟩
  · exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).le
  · calc
      _ ≤ 64000 * (64 * A + 2) * (36 * A + 2) * L * (3 * L) := by
        gcongr
      _ = C₀ * L * L := by dsimp [C₀]; ring
      _ ≤ L * L * L := by gcongr; exact hc δ hδ hδd₁
      _ = δ ^ (-ν) := by
        dsimp [L]
        rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
        congr 1
        ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.balanced_image_filter_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/BalancedQuotients.lean:90-103, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Normalized counting bounds pass from a balanced family to its quotient. -/
theorem balanced_image_filter_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (hS : S.Nonempty) (q : α → β) {K A : ℝ} (hK : 0 ≤ K)
    (hbal : Balanced S q K) (P : β → Prop) [DecidablePred P]
    (hcount : ((S.filter (fun a => P (q a))).card : ℝ) ≤ A * S.card) :
    (((S.image q).filter P).card : ℝ) ≤ K * A * (S.image q).card := by
  have hSp : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hh := (balanced_image_filter_counts S q hbal P).1
  apply (mul_le_mul_iff_right₀ hSp).mp
  calc
    _ ≤ K * (S.image q).card * (S.filter (fun a => P (q a))).card := hh
    _ ≤ K * (S.image q).card * (A * S.card) :=
      mul_le_mul_of_nonneg_left hcount (mul_nonneg hK (Nat.cast_nonneg _))
    _ = _ := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.balanced_quantized_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/BalancedQuotients.lean:105-130, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Spatial nonconcentration survives balanced quantization, with its radius
increased by the quantization error. -/
theorem balanced_quantized_count {α β E : Type*} [DecidableEq α] [DecidableEq β]
    [PseudoMetricSpace E] (S : Finset α) (hS : S.Nonempty) (q : α → β)
    (x : α → E) (y : β → E) {K C r e σ : ℝ} (hK : 0 ≤ K)
    (hbal : Balanced S q K) (he : 0 ≤ e)
    (hclose : ∀ a ∈ S, dist (x a) (y (q a)) ≤ e)
    (hcount : ∀ z ρ, r ≤ ρ →
      ((S.filter (fun a => dist (x a) z ≤ ρ)).card : ℝ) ≤ C * ρ ^ σ * S.card) :
    ∀ z ρ, r ≤ ρ →
      (((S.image q).filter (fun b => dist (y b) z ≤ ρ)).card : ℝ) ≤
        K * (C * (ρ + e) ^ σ) * (S.image q).card := by
  classical
  intro z ρ hρ
  apply balanced_image_filter_bound S hS q hK hbal
  calc
    _ ≤ ((S.filter (fun a => dist (x a) z ≤ ρ + e)).card : ℝ) := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro a ha
      obtain ⟨ha, hya⟩ := Finset.mem_filter.mp ha
      apply Finset.mem_filter.mpr
      refine ⟨ha, ?_⟩
      have ht := dist_triangle (x a) (y (q a)) z
      linarith [hclose a ha]
    _ ≤ _ := hcount z (ρ + e) (by linarith)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.balanced_cell_representatives, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/CellRepresentatives.lean:11-76, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Balanced cells have actual, distinct point representatives with a
normalized linear Frostman bound. Their maximal pin mass is also explicit. -/
theorem balanced_cell_representatives {E ι : Type*} [PseudoMetricSpace E]
    [DecidableEq E] [DecidableEq ι]
    (P : Finset E) (hP : P.Nonempty) (cell : E → ι)
    {r Δ C K : ℝ} (hΔ : 0 < Δ) (hrΔ : r ≤ Δ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hbal : Balanced P cell K)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, cell p = cell q → dist p q ≤ 2 * Δ)
    (hcount : ∀ x ρ, r ≤ ρ →
      ((P.filter (fun p => dist p x ≤ ρ)).card : ℝ) ≤ C * ρ * P.card) :
    ∃ point : ι → E,
      (∀ c ∈ P.image cell, point c ∈ P ∧ cell (point c) = c) ∧
      Set.InjOn point (↑(P.image cell) : Set ι) ∧
      (∀ p ∈ P, dist p (point (cell p)) ≤ 2 * Δ) ∧
      (∀ x ρ, Δ ≤ ρ →
        ((((P.image cell).image point).filter (fun y => dist y x ≤ ρ)).card : ℝ) ≤
          (3 * K * C) * ρ * (P.image cell).card) ∧
      ∀ c ∈ P.image cell,
        ((P.filter (fun p => cell p = c)).card : ℝ) ≤
          K * P.card / (P.image cell).card := by
  classical
  obtain ⟨p₀, hp₀⟩ := hP
  have hPne : P.Nonempty := ⟨p₀, hp₀⟩
  have hwit : ∀ c ∈ P.image cell, ∃ p ∈ P, cell p = c := by
    intro c hc
    exact Finset.mem_image.mp hc
  let point (c : ι) : E := if hc : c ∈ P.image cell then (hwit c hc).choose else p₀
  have hpoint : ∀ c ∈ P.image cell, point c ∈ P ∧ cell (point c) = c := by
    intro c hc
    simpa only [point, dite_eq_left hc] using (hwit c hc).choose_spec
  have hinj : Set.InjOn point (↑(P.image cell) : Set ι) := by
    intro c hc d hd heq
    exact (hpoint c hc).2.symm.trans ((congrArg cell heq).trans (hpoint d hd).2)
  have hclose : ∀ p ∈ P, dist p (point (cell p)) ≤ 2 * Δ := by
    intro p hp
    have hh := hpoint (cell p) (Finset.mem_image_of_mem cell hp)
    exact hdiam p hp _ hh.1 hh.2.symm
  refine ⟨point, hpoint, hinj, hclose, ?_, ?_⟩
  · intro x ρ hρ
    have heq : ((P.image cell).image point).filter (fun y => dist y x ≤ ρ) =
        ((P.image cell).filter (fun c => dist (point c) x ≤ ρ)).image point := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨c, hc, rfl⟩, hdist⟩
        exact ⟨c, ⟨hc, hdist⟩, rfl⟩
      · rintro ⟨c, ⟨hc, hdist⟩, rfl⟩
        exact ⟨⟨c, hc, rfl⟩, hdist⟩
    rw [heq, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    have hh := balanced_quantized_count P hPne cell id point hK hbal
      (show 0 ≤ 2 * Δ by positivity) hclose (σ := 1)
      (by simpa only [Real.rpow_one, id_eq] using hcount) x ρ (hrΔ.trans hρ)
    simp only [Real.rpow_one] at hh
    calc
      _ ≤ K * (C * (ρ + 2 * Δ)) * (P.image cell).card := hh
      _ ≤ K * (C * (3 * ρ)) * (P.image cell).card := by
        gcongr
        linarith
      _ = _ := by ring
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    have hpos : (0 : ℝ) < (P.image cell).card := Nat.cast_pos.mpr (hPne.image cell).card_pos
    rw [le_div_iff₀ hpos]
    have hh := (balanced_fiber_card_bounds P cell hbal hp).1
    rw [mul_comm]
    convert hh using 1 <;> congr

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.balanced_tube_cells_second_moment_power, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/BalancedTubePower.lean:13-78, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Balanced original pins supply the coarse-cell second moment directly.
Representatives, their Frostman bound and the logarithmic cutoff are all
constructed here, uniformly over the coarse scale. -/
theorem balanced_tube_cells_second_moment_power {A d ν : ℝ}
    (hA : 1 ≤ A) (hd : 0 < d) (hν : 0 < ν) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ Δ w C K : ℝ, 0 < δ → δ ≤ δ₀ → δ ≤ Δ → Δ ≤ w →
        w ≤ 1 / 2 → w ≤ A * Δ → 0 ≤ C → 0 ≤ K →
      ∀ {ι : Type*} [DecidableEq ι],
      ∀ (D J : Finset (E2 × E2)) (cls tube : E2 × E2 → E2 × E2)
        (P : Finset E2) (cell : E2 → ι),
        P.Nonempty → (P.card : ℝ) ≤ δ ^ (-d) →
        (∀ p ∈ P, ‖p‖ ≤ 4) → Balanced P cell K →
        (∀ p ∈ P, ∀ q ∈ P, cell p = cell q → dist p q ≤ 2 * Δ) →
        (∀ x ρ, δ ≤ ρ →
          ((P.filter (fun p => dist p x ≤ ρ)).card : ℝ) ≤ C * ρ * P.card) →
        (∀ t ∈ J.image tube, ‖t.1‖ ≤ 4 ∧ ‖t.2‖ = 1) →
        (J.image tube : Set (E2 × E2)).Pairwise
          (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.StripSep Δ) →
        (∀ j ∈ J, ∀ p ∈ pinsOf D cls j ∩ P,
          |inner ℝ (p - (tube j).1) (tube j).2| < w - 2 * Δ) →
        (∑ t ∈ J.image tube, ((tubeCells D cls P cell J tube t).card : ℝ) ^ 2) ≤
          (3 * K * C) * δ ^ (-ν) * ((P.image cell).card : ℝ) ^ 2 := by
  obtain ⟨δ₀, hδ₀, hδ₀1, hcoeff⟩ := tube_second_moment_power_coefficient hA hd hν
  refine ⟨δ₀, hδ₀, hδ₀1, ?_⟩
  intro δ Δ w C K hδ hsmall hδΔ hΔw hw2 hwA hC hK ι _
    D J cls tube P cell hP hPcard hP4 hbal hdiam hcount hT hsep hinc
  have hΔ : 0 < Δ := hδ.trans_le hδΔ
  obtain ⟨point, hpoint, hinj, hclose, hFr, _⟩ :=
    Multiscale.balanced_cell_representatives P hP cell hΔ hδΔ hC hK hbal hdiam hcount
  have hcellcard : ((P.image cell).card : ℝ) ≤ δ ^ (-d) :=
    (Nat.cast_le.mpr (Finset.card_image_le)).trans hPcard
  obtain ⟨hL, hcoef⟩ := hcoeff δ Δ w hδ hsmall hΔ (hδΔ.trans hΔw) hw2 hwA
    (P.image cell).card hcellcard
  have hcellinc : ∀ t ∈ J.image tube, ∀ c ∈ tubeCells D cls P cell J tube t,
      |inner ℝ (point c - t.1) t.2| < w := by
    intro t ht c hc
    obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨hjJ, hjt⟩ := Finset.mem_filter.mp hj
    obtain ⟨p, hp, hpc⟩ := Finset.mem_image.mp hcj
    have hdist := hclose p (Finset.mem_inter.mp hp).2
    rw [hpc] at hdist
    have hgeom := hinc j hjJ p hp
    rw [hjt] at hgeom
    have herr : |inner ℝ (point c - p) t.2| ≤ 2 * Δ := by
      calc
        _ ≤ ‖point c - p‖ * ‖t.2‖ := abs_real_inner_le_norm _ _
        _ = dist p (point c) := by rw [(hT t ht).2, mul_one, ← dist_eq_norm, dist_comm]
        _ ≤ 2 * Δ := hdist
    have heq : point c - t.1 = (point c - p) + (p - t.1) := by abel
    rw [heq, inner_add_left]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hh := tube_cells_second_moment D J cls tube P cell point hP hinj hΔ hΔw hw2
    (show 0 ≤ 3 * K * C by positivity)
    (fun c hc => hP4 _ (hpoint c hc).1)
    (by simpa only [Metric.mem_closedBall] using hFr) hT hsep hcellinc
    (Nat.log 2 (P.image cell).card + 1) hL
  calc
    _ ≤ 64000 * (64 * w / Δ + 2) * (36 * w / Δ + 2) *
        (3 * K * C) * (1 + Real.log (1 / w)) *
          (2 * ((Nat.log 2 (P.image cell).card + 1 : ℕ) : ℝ) + 1) *
            ((P.image cell).card : ℝ) ^ 2 := hh
    _ = (3 * K * C) * (64000 * (64 * w / Δ + 2) * (36 * w / Δ + 2) *
        (1 + Real.log (1 / w)) * (2 * ((Nat.log 2 (P.image cell).card + 1 : ℕ) : ℝ) + 1)) *
          ((P.image cell).card : ℝ) ^ 2 := by ring
    _ ≤ _ := by gcongr

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.normalized_point_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyGeometry.lean:31-51, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The absolute Katz--Tao bound and the pin-mass lower bound normalize to
a linear Frostman bound, uniformly on the retained original pins. -/
theorem HighConfig.normalized_point_count
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    (x : E2) {ρ : ℝ} (hρ : r ≤ ρ) :
    (((S.image Prod.fst).filter (fun p => dist p x ≤ ρ)).card : ℝ) ≤
      r ^ (-2 * ε) * ρ * (S.image Prod.fst).card := by
  have hr := H.fail.r_pos
  have hρ0 : 0 ≤ ρ := hr.le.trans hρ
  have heq : r ^ (-2 * ε) * r ^ (ε - 1) = r ^ (-ε) / r := by
    calc
      _ = r ^ (-ε - 1) := by rw [← Real.rpow_add hr]; congr 1; ring
      _ = _ := by rw [Real.rpow_sub hr, Real.rpow_one]
  calc
    _ ≤ r ^ (-ε) * (ρ / r) := H.failS.P_kt x ρ hρ
    _ = r ^ (-2 * ε) * ρ * r ^ (ε - 1) := by
      calc
        _ = (r ^ (-ε) / r) * ρ := by ring
        _ = _ := by rw [← heq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H.failS.P_card
      (mul_nonneg (Real.rpow_nonneg hr.le _) hρ0)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.FailData.P_card_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/FailData.lean:135-146, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit c7aca52cd124.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The number of points is at most `4 r ^ (-η) / r`. -/
theorem FailData.P_card_le {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) (hr4 : r ≤ 4) :
    (P.card : ℝ) ≤ r ^ (-η) * (4 / r) := by
  classical
  have hk := h.P_kt 0 4 hr4
  have hfil : P.filter (fun p => dist p 0 ≤ 4) = P := by
    apply Finset.filter_true_of_mem
    intro p hp
    rw [dist_zero_right]
    exact h.P_norm p hp
  rwa [hfil] at hk

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.pin_card_le_cube, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyGeometry.lean:53-71, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Polynomial cardinality bound needed only to absorb the dyadic
second-moment logarithm. -/
theorem HighConfig.pin_card_le_cube
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr4 : r ≤ 1 / 4) (hε : ε ≤ 1) :
    ((S.image Prod.fst).card : ℝ) ≤ r ^ (-3 : ℝ) := by
  have hr := H.fail.r_pos
  have hr1 : r ≤ 1 := by linarith
  have hpow : r ^ (-ε) ≤ r⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have h4 : 4 ≤ r⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hr]; linarith
  calc
    _ ≤ r ^ (-ε) * (4 / r) := H.failS.P_card_le (by linarith)
    _ ≤ r⁻¹ * (r⁻¹ / r) := by gcongr
    _ = r ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = -1 + -1 + -1 by norm_num,
        Real.rpow_add hr, Real.rpow_add hr, Real.rpow_neg_one]
      ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.palScale_le_inv_base, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/PaletteArithmetic.lean:53-56, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section Palette
variable {r : ℝ} {n : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem palScale_le_inv_base (hr : 0 < r) (hr1 : r < 1) (hn : 0 < n)
    {i : ℕ} (hi : 0 < i) : palScale r n i ≤ (palBase r n)⁻¹ := by
  have hh := palScale_antitone hr hr1 hn hi
  simpa only [palScale, Nat.cast_one, Real.rpow_neg_one] using hh

end Palette
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

end WZAdaptation
