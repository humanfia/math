-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part27.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.WindowTwoEnded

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
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.exists_palette_index, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLineFrostman.lean:299-343, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **A palette index at every scale.** For `palScale a ≤ W ≤ 1` some `i ≤ a` has
`W ≤ palScale i ≤ palBase · W`. -/
theorem exists_palette_index {r : ℝ} {n : ℕ} (hr : 0 < r) (hr1 : r < 1) (hn : 0 < n)
    {a : ℕ} {W : ℝ} (hW : palScale r n a ≤ W) (hW1 : W ≤ 1) :
    ∃ i : ℕ, i ≤ a ∧ W ≤ palScale r n i ∧ palScale r n i ≤ palBase r n * W := by
  have hB := palBase_gt_one hr hr1 hn
  have hBpos : 0 < palBase r n := by linarith
  have hWpos : 0 < W := lt_of_lt_of_le (Real.rpow_pos_of_pos hBpos _) hW
  set x := Real.logb (palBase r n) (1 / W) with hx
  have hx0 : 0 ≤ x := by
    apply Real.logb_nonneg hB
    rw [le_div_iff₀ hWpos]; linarith
  have hxa : x ≤ a := by
    rw [hx, Real.logb_le_iff_le_rpow hB (by positivity)]
    have : palScale r n a = palBase r n ^ (-(a : ℝ)) := rfl
    rw [this] at hW
    rw [div_le_iff₀ hWpos]
    calc (1 : ℝ) = palBase r n ^ (a : ℝ) * palBase r n ^ (-(a : ℝ)) := by
          rw [← Real.rpow_add hBpos]; simp
      _ ≤ palBase r n ^ (a : ℝ) * W := by
          apply mul_le_mul_of_nonneg_left hW (Real.rpow_nonneg hBpos.le _)
  refine ⟨⌊x⌋₊, ?_, ?_, ?_⟩
  · have := Nat.floor_le_floor (R := ℝ) hxa
    rwa [Nat.floor_natCast] at this
  · -- `palScale ⌊x⌋ = B^(-⌊x⌋) ≥ B^(-x) = W`
    unfold palScale
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    calc W = palBase r n ^ (-x) := by
          rw [hx, Real.rpow_neg hBpos.le, Real.rpow_logb hBpos (by linarith) (by positivity)]
          field_simp
      _ ≤ palBase r n ^ (-(⌊x⌋₊ : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hB.le (by linarith)
  · unfold palScale
    have hfl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hW' : W = palBase r n ^ (-x) := by
      rw [hx, Real.rpow_neg hBpos.le, Real.rpow_logb hBpos (by linarith) (by positivity)]
      field_simp
    calc palBase r n ^ (-(⌊x⌋₊ : ℝ)) = palBase r n ^ ((1 : ℝ) + -(⌊x⌋₊ + 1 : ℝ)) := by
          congr 1; ring
      _ = palBase r n * palBase r n ^ (-(⌊x⌋₊ + 1 : ℝ)) := by
          rw [Real.rpow_add hBpos, Real.rpow_one]
      _ ≤ palBase r n * palBase r n ^ (-x) := by
          apply mul_le_mul_of_nonneg_left _ hBpos.le
          exact Real.rpow_le_rpow_of_exponent_le hB.le (by linarith)
      _ = palBase r n * W := by rw [hW']

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.lineHeight_tubeLine, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/TubeTransfer.lean:35-40, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem lineHeight_tubeLine (v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) {cT aT lam : ℝ} (hlam : lam ≠ 0) (j : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane)
    (x : ℝ) :
    lineHeight (tubeLine v cT aT lam j) x = (height (lineChart v j) x - (aT + cT * x)) / lam := by
  simp only [lineHeight, tubeLine, height]
  field_simp
  ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cotNormal_tubeAxis_self, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeChart.lean:38-42, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cotNormal_tubeAxis_self (T : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) :
    cotNormal (tubeAxis T) T.2 = 0 := by
  have h0 : inner ℝ T.2 (tubeAxis T) = 0 := by
    rw [tubeAxis, inner_neg_right, perp_inner, neg_zero]
  rw [cotNormal, h0, neg_zero, zero_div]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.cotNormal_dist_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/CoarseChart.lean:9-48, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, TubeCoordinates/CoarseChart.lean; accepted imports updated.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The transverse cotangent chart is Lipschitz on unit normals. -/
lemma cotNormal_dist_bound {v e e' : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hv : ‖v‖ = 1) (he' : ‖e'‖ = 1)
    (hw : 1 / 2 ≤ |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|)
    (hw' : 1 / 2 ≤ |inner ℝ e' (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|) :
    |cotNormal v e - cotNormal v e'| ≤ 8 * dist e e' := by
  let a := inner ℝ e v
  let a' := inner ℝ e' v
  let b := inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)
  let b' := inner ℝ e' (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)
  have hb : b ≠ 0 := by intro h; simp only [b] at h; rw [h, abs_zero] at hw; norm_num at hw
  have hb' : b' ≠ 0 := by intro h; simp only [b'] at h; rw [h, abs_zero] at hw'; norm_num at hw'
  have ha' : |a'| ≤ 1 := by
    simpa [a', he', hv] using abs_real_inner_le_norm e' v
  have hbb' : |b'| ≤ 1 := by
    simpa [b', he', hv, perp_norm] using abs_real_inner_le_norm e' (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)
  have hab : |a' - a| ≤ dist e e' := by
    have hh := abs_real_inner_le_norm (e' - e) v
    simpa only [inner_sub_left, hv, mul_one, ← dist_eq_norm, dist_comm] using hh
  have hbb : |b - b'| ≤ dist e e' := by
    have hh := abs_real_inner_le_norm (e - e') (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)
    simpa only [inner_sub_left, perp_norm, hv, mul_one, ← dist_eq_norm] using hh
  have hdet : (cotNormal v e - cotNormal v e') * (b * b') = a' * b - a * b' := by
    change (-a / b - -a' / b') * (b * b') = _
    field_simp
    ring
  have hnum : |a' * b - a * b'| ≤ 2 * dist e e' := by
    calc
      _ = |a' * (b - b') + (a' - a) * b'| := by congr 1; ring
      _ ≤ |a' * (b - b')| + |(a' - a) * b'| := abs_add_le _ _
      _ = |a'| * |b - b'| + |a' - a| * |b'| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * dist e e' + dist e e' * 1 := by gcongr
      _ = _ := by ring
  have hden : (1 / 4 : ℝ) ≤ |b| * |b'| := by
    have hh := mul_le_mul hw hw' (by norm_num : (0 : ℝ) ≤ 1 / 2) (abs_nonneg _)
    norm_num at hh
    exact hh
  have hh := congrArg abs hdet
  rw [abs_mul, abs_mul] at hh
  have hd := mul_le_mul_of_nonneg_left hden (abs_nonneg (cotNormal v e - cotNormal v e'))
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.chart_incidence, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/NormalChart.lean:40-54, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from workspace o157, branch x0572 (commit 9dec67f), TubeCoordinates/NormalChart.lean;
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma chart_incidence {v p q e : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} {r c : ℝ} (hv : ‖v‖ = 1) (hc : 0 < c)
    (he : c ≤ |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|) (hinc : |inner ℝ (q - p) e| ≤ r) :
    |(pointChart v q).2 - height (lineChart v (p, e)) (pointChart v q).1| ≤ r / c := by
  have hne : inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v) ≠ 0 := by
    intro h
    rw [h, abs_zero] at he
    linarith
  rw [inner_eq_chart_error hv p q e hne, abs_mul] at hinc
  apply (le_div_iff₀ hc).mpr
  calc
    |(pointChart v q).2 - height (lineChart v (p, e)) (pointChart v q).1| * c ≤
        |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)| *
          |(pointChart v q).2 - height (lineChart v (p, e)) (pointChart v q).1| := by
      nlinarith [abs_nonneg ((pointChart v q).2 - height (lineChart v (p, e)) (pointChart v q).1)]
    _ ≤ r := hinc

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.lineChart_dist_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/CoarseChart.lean:50-85, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, TubeCoordinates/CoarseChart.lean; accepted imports updated.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Nearby normals and nearby offsets give nearby affine line parameters. -/
lemma lineChart_dist_bound {v p p' e e' : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hv : ‖v‖ = 1)
    (he' : ‖e'‖ = 1) (hp' : ‖p'‖ ≤ 4)
    (hw : 1 / 2 ≤ |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|)
    (hw' : 1 / 2 ≤ |inner ℝ e' (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|) :
    dist (lineChart v (p, e)) (lineChart v (p', e')) ≤
      2 * |inner ℝ (p - p') e| + 32 * dist e e' := by
  have hcot := cotNormal_dist_bound hv he' hw hw'
  have hx : |(pointChart v p').1| ≤ 4 := by
    have hh := abs_real_inner_le_norm p' v
    simp only [hv, mul_one] at hh
    exact hh.trans hp'
  have hi := chart_incidence (p := p) (q := p') hv (by norm_num : (0 : ℝ) < 1 / 2) hw
    (le_refl |inner ℝ (p' - p) e|)
  have heq : |inner ℝ (p' - p) e| = |inner ℝ (p - p') e| := by
    simp only [inner_sub_left]
    exact abs_sub_comm _ _
  rw [heq] at hi
  have hi' : |(pointChart v p').2 - height (lineChart v (p, e)) (pointChart v p').1| ≤
      2 * |inner ℝ (p - p') e| := by convert hi using 1 <;> ring
  have hb : |(lineChart v (p, e)).2 - (lineChart v (p', e')).2| ≤
      2 * |inner ℝ (p - p') e| + 32 * dist e e' := by
    calc
      _ = |-((pointChart v p').2 - height (lineChart v (p, e)) (pointChart v p').1) -
          (cotNormal v e - cotNormal v e') * (pointChart v p').1| := by
        congr 1
        simp only [lineChart, height]
        ring
      _ ≤ |-((pointChart v p').2 - height (lineChart v (p, e)) (pointChart v p').1)| +
          |(cotNormal v e - cotNormal v e') * (pointChart v p').1| := abs_sub _ _
      _ ≤ 2 * |inner ℝ (p - p') e| + (8 * dist e e') * 4 := by
        rw [abs_neg, abs_mul]
        exact add_le_add hi' (mul_le_mul hcot hx (abs_nonneg _) (by positivity))
      _ = _ := by ring
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨hcot.trans (by linarith [abs_nonneg (inner ℝ (p - p') e), dist_nonneg (x := e) (y := e')]), hb⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.lineChart_neg_normal, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/NormalChart.lean:20-22, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from workspace o157, branch x0572 (commit 9dec67f), TubeCoordinates/NormalChart.lean;
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma lineChart_neg_normal (v p e : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) :
    lineChart v (p, -e) = lineChart v (p, e) := by
  simp only [lineChart, cotNormal_neg]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.near_tube_chart, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeChart.lean:63-121, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Chart of a line near the tube.** -/
theorem near_tube_chart {T j : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} {A θ lam : ℝ} (hT : ‖T.2‖ = 1)
    (hT4 : ‖T.1‖ ≤ 4) (hj : ‖j.2‖ = 1) (hθ : θ ≤ 1 / 2) (hlam : 0 < lam)
    (hoff : |inner ℝ (j.1 - T.1) j.2| ≤ A)
    (hang : dist j.2 T.2 ≤ θ ∨ dist j.2 (-T.2) ≤ θ) :
    1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp (tubeAxis T))| ∧
      |(lineChart (tubeAxis T) j).1| ≤ 8 * θ ∧
      ∀ y : ℝ, |y| ≤ 4 →
        |lineHeight (tubeLine (tubeAxis T) (lineChart (tubeAxis T) T).1
          (lineChart (tubeAxis T) T).2 lam j) y| ≤ (2 * A + 64 * θ) / lam := by
  set v := tubeAxis T with hv
  have hv1 : ‖v‖ = 1 := tubeAxis_norm hT
  have hw := transverse_of_close hT hθ hang
  have hwT : 1 / 2 ≤ |inner ℝ T.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)| :=
    transverse_of_close hT (le_refl (1 / 2 : ℝ)) (Or.inl (by rw [dist_self]; norm_num))
  -- flip the normal of `j` if it is close to `-T.2`
  obtain ⟨e, he, hej, hdist, hoffe, hwe⟩ : ∃ e : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane, ‖e‖ = 1 ∧
      lineChart v (j.1, e) = lineChart v j ∧ dist e T.2 ≤ θ ∧
      |inner ℝ (j.1 - T.1) e| ≤ A ∧ 1 / 2 ≤ |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)| := by
    rcases hang with h1 | h1
    · exact ⟨j.2, hj, rfl, h1, hoff, hw⟩
    · refine ⟨-j.2, by rw [norm_neg, hj], ?_, ?_, ?_, ?_⟩
      · rw [lineChart_neg_normal]
      · have : dist (-j.2) T.2 = dist j.2 (-T.2) := by
          rw [dist_eq_norm, dist_eq_norm, ← norm_neg]; congr 1; abel
        rw [this]; exact h1
      · rw [inner_neg_right, abs_neg]; exact hoff
      · rw [inner_neg_left, abs_neg]; exact hw
  have hcT : (lineChart v T).1 = 0 := by
    simp only [lineChart]
    exact cotNormal_tubeAxis_self T
  -- the slope
  have hslope : |(lineChart v j).1| ≤ 8 * θ := by
    have h1 := cotNormal_dist_bound hv1 hT hwe hwT
    rw [← hej]
    simp only [lineChart] at hcT ⊢
    rw [hcT, sub_zero] at h1
    exact h1.trans (by linarith)
  refine ⟨hw, hslope, ?_⟩
  intro y hy
  have hT' : T = (T.1, T.2) := rfl
  have hd := lineChart_dist_bound (p := j.1) (e := e) (p' := T.1) (e' := T.2) hv1 hT hT4 hwe hwT
  rw [hej, ← hT'] at hd
  have hb : dist (lineChart v j) (lineChart v T) ≤ 2 * A + 32 * θ := by linarith
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hb
  rw [lineHeight_tubeLine v hlam.ne', abs_div, abs_of_pos hlam]
  apply div_le_div_of_nonneg_right _ hlam.le
  simp only [height]
  rw [hcT]
  have hc : |(lineChart v j).1 * y| ≤ 8 * θ * 4 := by
    rw [abs_mul]
    exact mul_le_mul hslope hy (abs_nonneg _) (by linarith [abs_nonneg ((lineChart v j).1)])
  have hsplit : (lineChart v j).1 * y + (lineChart v j).2 - ((lineChart v T).2 + 0 * y) =
      (lineChart v j).1 * y + ((lineChart v j).2 - (lineChart v T).2) := by ring
  rw [hsplit]
  calc |(lineChart v j).1 * y + ((lineChart v j).2 - (lineChart v T).2)| ≤
      |(lineChart v j).1 * y| + |(lineChart v j).2 - (lineChart v T).2| := abs_add_le _ _
    _ ≤ 8 * θ * 4 + (2 * A + 32 * θ) := add_le_add hc hb.2
    _ = 2 * A + 64 * θ := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.pinConst_anti, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLineFrostman.lean:345-363, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `pinConst` decreases in the width. -/
theorem pinConst_anti {r w CY : ℝ} {KY : ℕ} (hr : 0 < r) (hrw : r ≤ w) (hw2 : 26 * w ≤ 1)
    (hCY : 0 ≤ CY) : pinConst w CY KY ≤ pinConst r CY KY := by
  unfold pinConst
  have hw : 0 < w := lt_of_lt_of_le hr hrw
  have e1 : 64 * (26 * w) / w = 64 * 26 := by field_simp
  have e2 : 36 * (26 * w) / w = 36 * 26 := by field_simp
  have e3 : 64 * (26 * r) / r = 64 * 26 := by field_simp
  have e4 : 36 * (26 * r) / r = 36 * 26 := by field_simp
  rw [e1, e2, e3, e4]
  have hlog : Real.log (1 / (26 * w)) ≤ Real.log (1 / (26 * r)) := by
    apply Real.log_le_log (by positivity)
    apply one_div_le_one_div_of_le (by positivity); linarith
  have hlog0 : 0 ≤ Real.log (1 / (26 * w)) := by
    apply Real.log_nonneg; rw [le_div_iff₀ (by positivity)]; linarith
  have hK : (0 : ℝ) ≤ ((KY : ℝ) + 1) ^ 2 := by positivity
  have hC : (0 : ℝ) ≤ 128000 * (64 * 26 + 2) * (36 * 26 + 2) * CY := by positivity
  have := mul_le_mul_of_nonneg_left (add_le_add_left hlog 1) hC
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.winConst_mono_pin, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLineFrostman.lean:389-401, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem winConst_mono_pin {r s ε K c w w' CY L : ℝ} {KY : ℕ} (hr : 0 < r) (hK : 0 ≤ K)
    (hc : 0 < c) (hL : 0 ≤ L) (hpin : pinConst w CY KY ≤ pinConst w' CY KY) :
    winConst r s ε K c w CY KY L ≤ winConst r s ε K c w' CY KY L := by
  unfold winConst
  have hq := quadConst_nonneg (s := s) (ε := ε) hr hK hc
  have hR : 0 < (r ^ (ε - s)) ^ 2 := by have := Real.rpow_pos_of_pos hr (ε - s); positivity
  have haTC : 0 < arcTubeConst := by rw [arcTubeConst]; norm_num
  have hn := nearTubeConst_pos
  apply div_le_div_of_nonneg_right _ hR.le
  apply mul_le_mul_of_nonneg_right _ hL
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left hpin (by positivity)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.window_line_frostman, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLineFrostman.lean:403-543, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Tube-line Frostman of a window tube**, in the frame of `caseA_window_false` /
`caseA_window_two_ends_false` (x0672): axis `tubeAxis T`, central line `lineChart (tubeAxis T) T`,
vertical scale `4 · 16 ρ`, every `ρ' ≥ δ / (100 ρ)` (below both tolerances `243 δ / (128 ρ)` and
`tubeTol (27 δ) (16 ρ) (ρ / 2) ≥ 108 δ / (64 ρ)`). With near-uniform bushes
`|F t - s t| ≤ d n`:
`#{j ∈ windowLines : tubeLine j ∈ ρ'-square} ≤ lineFrConst · ρ' ^ (2 s) · #windowLines`. -/
theorem HighConfig.window_line_frostman (hC : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hn : 0 < n) (hr1 : r < 1)
    {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n)
    (hδρ : 2 * palScale r n a ≤ palScale r n h) (hrρ : 10 * r ≤ palScale r n h)
    (hρsmall : 21440 * palBase r n * palScale r n h ≤ 1 / 2)
    {T : E2 × E2} (hT : T ∈ S.image (fun q => tb h (tb a (cls q))))
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) {c : ℝ} (hrc : r ≤ c)
    (hcfar : r ^ (-κ) * c ^ (1 - s) ≤ 1 / 2) (KY : ℕ)
    (hKY : ((S.image Prod.fst).card : ℝ) ≤ 2 ^ KY) {d : ℝ}
    (hunif : ∀ t : ℕ, t ≤ n → |bushProfile r n S p₀ t - s * t| ≤ d * n) :
    ∀ x y ρ' : ℝ, palScale r n a / (100 * palScale r n h) ≤ ρ' →
      (((windowLines S cls tb a h T).filter (fun j =>
        |(tubeLine (tubeAxis T) (lineChart (tubeAxis T) T).1 (lineChart (tubeAxis T) T).2
          (4 * (16 * palScale r n h)) j).1 - x| ≤ ρ' ∧
        |(tubeLine (tubeAxis T) (lineChart (tubeAxis T) T).1 (lineChart (tubeAxis T) T).2
          (4 * (16 * palScale r n h)) j).2 - y| ≤ ρ')).card : ℝ) ≤
      lineFrConst r s ε c (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY (S.image cls).card d
        (palBase r n) * ρ' ^ (2 * s) * (windowLines S cls tb a h T).card := by
  classical
  intro x y ρ' hρ'
  have hr := hC.fail.r_pos
  have hB := palBase_gt_one hr hr1 hn
  have hpal : ∀ j : ℕ, 0 < palScale r n j := fun j =>
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hr _) _
  set δ := palScale r n a with hδdef
  set ρ := palScale r n h with hρdef
  set B := palBase r n with hBdef
  have hδ : 0 < δ := hpal a
  have hρ : 0 < ρ := hpal h
  have hrδ : r ≤ δ := r_le_palScale hr hr1 hn ha
  have hρ'pos : 0 < ρ' := lt_of_lt_of_le (by positivity) hρ'
  set J := windowLines S cls tb a h T with hJdef
  set Sq := J.filter (fun j =>
    |(tubeLine (tubeAxis T) (lineChart (tubeAxis T) T).1 (lineChart (tubeAxis T) T).2
      (4 * (16 * ρ)) j).1 - x| ≤ ρ' ∧
    |(tubeLine (tubeAxis T) (lineChart (tubeAxis T) T).1 (lineChart (tubeAxis T) T).2
      (4 * (16 * ρ)) j).2 - y| ≤ ρ') with hSqdef
  have hSqJ : (Sq.card : ℝ) ≤ J.card := by exact_mod_cast Finset.card_filter_le _ _
  have hK1 : 1 ≤ lineFrConst r s ε c (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY
      (S.image cls).card d B := le_max_left _ _
  by_cases hbig : 1 ≤ ρ'
  · -- trivial range
    have : 1 ≤ ρ' ^ (2 * s) := Real.one_le_rpow hbig (by linarith)
    calc (Sq.card : ℝ) ≤ J.card := hSqJ
      _ = 1 * 1 * J.card := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul hK1 this zero_le_one (by linarith)
  · push Not at hbig
    -- the facts of `T`
    obtain ⟨qT, hqTS, hqTT⟩ := Finset.mem_image.mp hT
    obtain ⟨htbJ₁a, htbJ₀a, hJ₀4, -, -, -⟩ := hC.tube_facts ha
    obtain ⟨htbJ₁h, htbJ₀h, -, hJ₁nh, -, -⟩ := hC.tube_facts hh
    have hTJ₁ : T ∈ J₁ h := by
      rw [← hqTT]; exact htbJ₁h _ (htbJ₀a _ (hC.label_facts hqTS).2.2.2.1)
    obtain ⟨hT4, hT2⟩ := hJ₁nh T hTJ₁
    have hρ12 : ρ ≤ 1 / 2 := by nlinarith
    -- the transversality of the window lines
    have hgeo := (window_geometry hC ha hh hrδ T).1
    have hJt : ∀ j ∈ J, ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 ∧ 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp (tubeAxis T))| := by
      intro j hj
      obtain ⟨h1, h2, h3, h4⟩ := hgeo j hj
      exact ⟨h1, h2, (near_tube_chart (lam := 4 * (16 * ρ)) hT2 hT4 h1 hρ12 (by positivity)
        h3 h4).1⟩
    -- the palette index at the scale `W = 5 λ ρ' = 320 ρ ρ'`
    set W := 5 * (4 * (16 * ρ)) * ρ' with hW
    have hWδ2 : 2 * δ ≤ W := by
      have h1 : δ / (100 * ρ) * ρ ≤ ρ' * ρ := mul_le_mul_of_nonneg_right hρ' hρ.le
      have h2 : δ / (100 * ρ) * ρ = δ / 100 := by field_simp
      rw [hW]; nlinarith
    have hWδ : δ ≤ W := by linarith
    have hW1 : W ≤ 1 := by
      rw [hW]; nlinarith
    obtain ⟨i, hia, hWi, hiBW⟩ := exists_palette_index hr hr1 hn hWδ hW1
    have hi : i ≤ n := le_trans hia ha
    have hw67 : 67 * palScale r n i ≤ 1 / 2 := by
      have : palScale r n i ≤ B * (320 * ρ) := by
        calc palScale r n i ≤ B * W := hiBW
          _ ≤ B * (320 * ρ) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith)
              rw [hW]; nlinarith
      nlinarith
    have hrw : 2 * r ≤ palScale r n i := by linarith
    have hsq := hC.window_square_le (cT := (lineChart (tubeAxis T) T).1)
      (aT := (lineChart (tubeAxis T) T).2) hs0 hs1 ha hh hi (le_trans hWδ hWi) hw67 hrw hδρ hrρ
      (by nlinarith) (hC.bal_tube2 h hh a ha) hT hp₀ hrc hcfar KY hKY
      (tubeAxis_norm hT2) (by positivity : (0 : ℝ) < 4 * (16 * ρ)) hρ'pos hWi hJt x y
    -- the arc-average ratio
    obtain ⟨q₀, hq₀S, hq₀p⟩ := Finset.mem_image.mp hp₀
    have hne : (bushOf S p₀).Nonempty := ⟨q₀.2, by rw [mem_bushOf, ← hq₀p]; exact hq₀S⟩
    have hratio := arcAvg_ratio_sq_le hr hr1 hn hne hi hh hunif
    have hscale : palScale r n i / ρ ≤ 320 * B * ρ' := by
      rw [div_le_iff₀ hρ]
      calc palScale r n i ≤ B * W := hiBW
        _ = 320 * B * ρ' * ρ := by rw [hW]; ring
    have hpow : (palScale r n i / ρ) ^ (2 * s) ≤ (320 * B) ^ (2 * s) * ρ' ^ (2 * s) := by
      have h320 : (0 : ℝ) ≤ 320 * B := by linarith
      rw [← Real.mul_rpow h320 hρ'pos.le]
      exact Real.rpow_le_rpow (div_nonneg (hpal i).le hρ.le) hscale (by linarith)
    -- the constants
    have hK : 0 ≤ r ^ (-ε) := Real.rpow_nonneg hr.le _
    have hc : 0 < c := lt_of_lt_of_le hr hrc
    have hCY : 0 ≤ r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ) := by
      have := Real.rpow_nonneg hr.le (-ε); positivity
    have hwin := winConst_mono_pin (s := s) (ε := ε) (K := r ^ (-ε)) (c := c) (KY := KY)
      (CY := r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) (L := (S.image cls).card) hr hK hc
      (Nat.cast_nonneg _)
      (pinConst_anti (w := palScale r n i) hr (by linarith) (by linarith) hCY)
    have hwin0 : 0 ≤ winConst r s ε (r ^ (-ε)) c (palScale r n i)
        (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY (S.image cls).card :=
      winConst_nonneg hr hK hc (hpal i) (by linarith) hCY (Nat.cast_nonneg _)
    have hr4 : 0 ≤ r ^ (-(4 * d)) := Real.rpow_nonneg hr.le _
    have hsq0 : (0 : ℝ) ≤ (arcAvg (palScale r n i) S p₀ / arcAvg (palScale r n h) S p₀) ^ 2 :=
      sq_nonneg _
    calc (Sq.card : ℝ)
        ≤ winConst r s ε (r ^ (-ε)) c (palScale r n i)
            (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY (S.image cls).card *
          (arcAvg (palScale r n i) S p₀ / arcAvg (palScale r n h) S p₀) ^ 2 * J.card := hsq
      _ ≤ winConst r s ε (r ^ (-ε)) c r (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY
            (S.image cls).card * ((palScale r n i / ρ) ^ (2 * s) * r ^ (-(4 * d))) * J.card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul hwin hratio hsq0 (le_trans hwin0 hwin)
      _ ≤ winConst r s ε (r ^ (-ε)) c r (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY
            (S.image cls).card * (((320 * B) ^ (2 * s) * ρ' ^ (2 * s)) * r ^ (-(4 * d))) *
              J.card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          apply mul_le_mul_of_nonneg_left _ (le_trans hwin0 hwin)
          exact mul_le_mul_of_nonneg_right hpow hr4
      _ = (winConst r s ε (r ^ (-ε)) c r (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY
            (S.image cls).card * r ^ (-(4 * d)) * (320 * B) ^ (2 * s)) * ρ' ^ (2 * s) *
              J.card := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          apply mul_le_mul_of_nonneg_right (le_max_right _ _)
          exact Real.rpow_nonneg hρ'pos.le _

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.bushOf_nonempty, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TopLevel.lean:73-77, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
section Profiles
variable {r s ε₀ ε : ℝ} {n : ℕ} {S : Finset (E2 × E2)}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem bushOf_nonempty (h : FailData r s ε₀ ε (S.image Prod.fst) S) {p₀ : E2}
    (hp₀ : p₀ ∈ S.image Prod.fst) : (bushOf S p₀).Nonempty := by
  have _ := h
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp₀
  exact ⟨q.2, mem_bushOf.mpr (by simpa using hq)⟩

end Profiles
end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.arcAvg_bounds, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseANumerics.lean:30-118, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **The arc averages of the reference pin.** -/
theorem arcAvg_bounds {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2}
    {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)}
    {tb : ℕ → E2 × E2 → E2 × E2}
    (hC : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb) (hr1 : r < 1) (hn : 0 < n)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) {d : ℝ}
    (hunif : ∀ t : ℕ, t ≤ n → |bushProfile r n S p₀ t - s * t| ≤ d * n) {j : ℕ} (hj : j ≤ n) :
    (palScale r n j / r) ^ s * r ^ (ε + d) ≤ arcAvg (palScale r n j) S p₀ ∧
      arcAvg (palScale r n j) S p₀ ≤ 2 ^ s * (palScale r n j / r) ^ s * r ^ (-(ε + d)) := by
  have hr : 0 < r := hC.fail.r_pos
  have hne := bushOf_nonempty hC.failS hp₀
  have hB := palBase_gt_one hr hr1 hn
  have hBpos : 0 < palBase r n := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- the number of arcs is `B ^ F j`
  have hcount : (((bushOf S p₀).image (arcOf (palScale r n j))).card : ℝ) =
      palBase r n ^ (bushProfile r n S p₀ j) := by
    rw [image_arcOf_eq_cellOf]
    unfold bushProfile cellProfile
    rw [Real.rpow_logb hBpos (by linarith : palBase r n ≠ 1)
      (by exact_mod_cast cellCount_pos hne _)]
    rfl
  have hF := abs_le.mp (hunif j hj)
  set ρj := palScale r n j with hρj
  have hρj0 : 0 < ρj := by rw [hρj, palScale_eq_rpow hr]; positivity
  have hρjr : ρj = r ^ ((j : ℝ) / n) := palScale_eq_rpow hr n j
  -- `B ^ (s j ± d n) = ρj ^ (-s) r ^ (∓ d)`
  have hpow : ∀ u : ℝ, palBase r n ^ (s * j + u * n) = ρj ^ (-s) * r ^ (-u) := by
    intro u
    rw [palBase_rpow_eq hr, hρjr, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1
    field_simp
    ring
  have hup : palBase r n ^ (bushProfile r n S p₀ j) ≤ ρj ^ (-s) * r ^ (-d) := by
    rw [← hpow d]
    exact Real.rpow_le_rpow_of_exponent_le hB.le (by linarith [hF.2])
  have hlo : ρj ^ (-s) * r ^ (-(-d)) ≤ palBase r n ^ (bushProfile r n S p₀ j) := by
    rw [← hpow (-d)]
    exact Real.rpow_le_rpow_of_exponent_le hB.le (by nlinarith [hF.1])
  rw [neg_neg] at hlo
  -- the size of the bush
  have hbush_lo : r ^ (ε - s) ≤ ((bushOf S p₀).card : ℝ) := hC.failS.D_card p₀ hp₀
  obtain ⟨e₀, he₀⟩ := hne
  have he₀1 : ‖e₀‖ = 1 := by
    have := (hC.failS.D_mem (p₀, e₀) (mem_bushOf.mp he₀)).2
    exact this
  have hbush_hi : ((bushOf S p₀).card : ℝ) ≤ r ^ (-ε) * (2 / r) ^ s := by
    have h := hC.failS.D_kt p₀ hp₀ e₀ he₀1 2 (by linarith)
    have hall : (bushOf S p₀).filter (fun e => dist e e₀ ≤ 2) = bushOf S p₀ := by
      apply Finset.filter_true_of_mem
      intro e he
      have he1 : ‖e‖ = 1 := (hC.failS.D_mem (p₀, e) (mem_bushOf.mp he)).2
      calc dist e e₀ ≤ ‖e‖ + ‖e₀‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
        _ = 2 := by rw [he1, he₀1]; norm_num
    rw [hall] at h
    exact h
  have hcount0 : 0 < palBase r n ^ (bushProfile r n S p₀ j) := Real.rpow_pos_of_pos hBpos _
  have hρs : (ρj / r) ^ s = ρj ^ s * r ^ (-s) := by
    rw [Real.div_rpow hρj0.le hr.le, Real.rpow_neg hr.le, div_eq_mul_inv]
  have hρneg : ρj ^ (-s) = (ρj ^ s)⁻¹ := Real.rpow_neg hρj0.le s
  unfold arcAvg
  rw [hcount]
  constructor
  · -- lower bound
    rw [le_div_iff₀ hcount0]
    calc (ρj / r) ^ s * r ^ (ε + d) * palBase r n ^ (bushProfile r n S p₀ j)
        ≤ (ρj / r) ^ s * r ^ (ε + d) * (ρj ^ (-s) * r ^ (-d)) := by
          apply mul_le_mul_of_nonneg_left hup; positivity
      _ = r ^ (ε - s) := by
          rw [hρs, hρneg]
          have h1 : ρj ^ s ≠ 0 := (Real.rpow_pos_of_pos hρj0 s).ne'
          field_simp
          repeat rw [← Real.rpow_add hr]
          congr 1; ring
      _ ≤ _ := hbush_lo
  · -- upper bound
    rw [div_le_iff₀ hcount0]
    calc ((bushOf S p₀).card : ℝ) ≤ r ^ (-ε) * (2 / r) ^ s := hbush_hi
      _ = 2 ^ s * (ρj / r) ^ s * r ^ (-(ε + d)) * (ρj ^ (-s) * r ^ d) := by
          rw [hρs, hρneg, Real.div_rpow (by norm_num) hr.le]
          have h1 : ρj ^ s ≠ 0 := (Real.rpow_pos_of_pos hρj0 s).ne'
          have h2 : r ^ s ≠ 0 := (Real.rpow_pos_of_pos hr s).ne'
          field_simp
          rw [Real.rpow_neg hr.le s]
          field_simp
          repeat rw [← Real.rpow_add hr]
          congr 1; ring
      _ ≤ 2 ^ s * (ρj / r) ^ s * r ^ (-(ε + d)) * palBase r n ^ (bushProfile r n S p₀ j) := by
          apply mul_le_mul_of_nonneg_left hlo; positivity

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.abs_roundZero_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/ColumnCodes.lean:55-73, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem abs_roundZero_le {w : ℝ} (hw : 0 < w) (t : ℝ) : |roundZero w t| ≤ |t| := by
  unfold roundZero
  split_ifs with ht
  · have h1 := Int.floor_le (t / w)
    have e1 : w * ⌊t / w⌋ ≤ t := by
      have := mul_le_mul_of_nonneg_left h1 hw.le
      rwa [mul_div_cancel₀ t hw.ne'] at this
    have h0 : (0 : ℝ) ≤ ⌊t / w⌋ := by exact_mod_cast Int.floor_nonneg.mpr (div_nonneg ht hw.le)
    have e0 : 0 ≤ w * ⌊t / w⌋ := mul_nonneg hw.le h0
    rw [abs_of_nonneg e0, abs_of_nonneg ht]; exact e1
  · push Not at ht
    have h1 := Int.le_ceil (t / w)
    have e1 : t ≤ w * ⌈t / w⌉ := by
      have := mul_le_mul_of_nonneg_left h1 hw.le
      rwa [mul_div_cancel₀ t hw.ne'] at this
    have h0 : (⌈t / w⌉ : ℝ) ≤ 0 := by
      exact_mod_cast Int.ceil_le.mpr (by push_cast; exact (div_neg_of_neg_of_pos ht hw).le)
    have e0 : w * ⌈t / w⌉ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw.le h0
    rw [abs_of_nonpos e0, abs_of_neg ht]; linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.abs_tubeCol_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/ColumnCodes.lean:85-90, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem abs_tubeCol_le {v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hv : ‖v‖ = 1) {w : ℝ} (hw : 0 < w) {x : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane}
    (hx : ‖x‖ ≤ 4) : |tubeCol v w x| ≤ 4 := by
  refine (abs_roundZero_le hw _).trans ?_
  calc |(pointChart v x).1| = |inner ℝ x v| := rfl
    _ ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
    _ ≤ 4 := by rw [hv, mul_one]; exact hx

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.caseA_window_two_ends_false, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAWindow.lean:190-253, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Case A at one coarse tube from two-ended classes, in the frame of the tube**, with columns
of width `w` (`64 ρ w ≤ 54 δ`, for instance `w = ρ / 2` when `ρ² ≤ δ`). The chart hypotheses of
`tube_two_ends_false` follow from the closeness of the lines to `T`; the tolerance is
`tubeTol (27 δ) (16 ρ) w`. -/
theorem caseA_window_two_ends_false {e b β η δ₀ : ℝ} (hTE : TwoEndsFalse e b β η δ₀)
    {T : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hT2 : ‖T.2‖ = 1) (hT4 : ‖T.1‖ ≤ 4)
    {ρ δ w M d K₀ A : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hρ1 : ρ ≤ 1 / 2) (hw : 0 < w)
    (hscale : 4 * (16 * ρ) * w ≤ 2 * (27 * δ))
    (hM : 0 < M) (hK₀ : 27 ≤ K₀) (hA : 0 ≤ A)
    (htol : tubeTol (27 * δ) (16 * ρ) w ≤ δ₀)
    (hK₀η : K₀ ≤ (tubeTol (27 * δ) (16 * ρ) w) ^ (-η))
    (hAη : A ≤ (tubeTol (27 * δ) (16 * ρ) w) ^ (-η))
    (hdη : (tubeTol (27 * δ) (16 * ρ) w) ^ η ≤ d) (hd1 : d ≤ 1)
    (J : Finset (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane)) (U : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (pin : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Prop)
    (hJne : J.Nonempty) (hUne : U.Nonempty)
    (hF : 8 * (J.card : ℝ) / M ≤ (tubeTol (27 * δ) (16 * ρ) w) ^ (-(1 - e)))
    (hJgeo : ∀ j ∈ J, ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 ∧ |inner ℝ (j.1 - T.1) j.2| ≤ 17 * ρ ∧
      (dist j.2 T.2 ≤ ρ ∨ dist j.2 (-T.2) ≤ ρ))
    (hJsep : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → StripSep δ j j')
    (hpin : ∀ j ∈ J, ∀ x ∈ U, pin j x → |inner ℝ (x - j.1) j.2| ≤ 27 * δ)
    (hU4 : ∀ x ∈ U, ‖x‖ ≤ 4)
    (hdeg : ∀ x ∈ U, M ≤ ((J.filter (fun j => pin j x)).card : ℝ))
    (hdens : d * ((U.image (tubeCol (tubeAxis T) w)).card : ℝ) * J.card ≤
      ((((U.image (tubeCol (tubeAxis T) w)) ×ˢ J).filter
        (fun p : ℝ × (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) => ∃ x ∈ U, pin p.2 x ∧
          tubeCol (tubeAxis T) w x = p.1)).card : ℝ))
    (htwo : ∀ j ∈ J, ∀ z ρ' : ℝ, tubeTol (27 * δ) (16 * ρ) w ≤ ρ' →
      (((U.image (tubeCol (tubeAxis T) w)).filter (fun y =>
        (∃ x ∈ U, pin j x ∧ tubeCol (tubeAxis T) w x = y) ∧ |y - z| ≤ ρ')).card : ℝ) ≤
        A * ρ' ^ β * (((U.image (tubeCol (tubeAxis T) w)).filter
          (fun y => ∃ x ∈ U, pin j x ∧ tubeCol (tubeAxis T) w x = y)).card : ℝ))
    (hlinefr : ∀ c a ρ' : ℝ, tubeTol (27 * δ) (16 * ρ) w ≤ ρ' →
      ((J.filter (fun j =>
        |(tubeLine (tubeAxis T) (lineChart (tubeAxis T) T).1 (lineChart (tubeAxis T) T).2
          (4 * (16 * ρ)) j).1 - c| ≤ ρ' ∧
        |(tubeLine (tubeAxis T) (lineChart (tubeAxis T) T).1 (lineChart (tubeAxis T) T).2
          (4 * (16 * ρ)) j).2 - a| ≤ ρ')).card : ℝ) ≤ K₀ * ρ' ^ (1 + b) * J.card)
    (hquad : 64 * (J.card : ℝ) ≤ K₀ * M ^ 2) : False := by
  set v := tubeAxis T with hv
  have hv1 : ‖v‖ = 1 := tubeAxis_norm hT2
  have hΔs : 0 < 16 * ρ := by positivity
  have hι : 0 < 27 * δ := by positivity
  have hιK : 27 * δ ≤ K₀ * δ := mul_le_mul_of_nonneg_right hK₀ hδ.le
  have hlam : 0 < 4 * (16 * ρ) := by positivity
  have hJ : ∀ j ∈ J, ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 ∧ 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)| ∧
      |(lineChart v j).1| ≤ 16 * ρ := by
    intro j hj
    obtain ⟨h1, h2, h3, h4'⟩ := hJgeo j hj
    obtain ⟨hc1, hc2, -⟩ := near_tube_chart (lam := 4 * (16 * ρ)) hT2 hT4 h1 hρ1 hlam h3 h4'
    exact ⟨h1, h2, hc1, hc2.trans (by linarith)⟩
  have hheight : ∀ j ∈ J, ∀ y ∈ U.image (tubeCol v w),
      |lineHeight (tubeLine v (lineChart v T).1 (lineChart v T).2 (4 * (16 * ρ)) j) y| ≤
        7 / 2 := by
    intro j hj y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h1, -, h3, h4'⟩ := hJgeo j hj
    obtain ⟨-, -, hc3⟩ := near_tube_chart (lam := 4 * (16 * ρ)) hT2 hT4 h1 hρ1 hlam h3 h4'
    have hy4 : |tubeCol v w x| ≤ 4 := abs_tubeCol_le hv1 hw (hU4 x hx)
    refine (hc3 _ hy4).trans ?_
    rw [div_le_iff₀ hlam]
    nlinarith
  exact hTE v (lineChart v T).1 (lineChart v T).2 δ (27 * δ) (16 * ρ) w M d K₀ A hv1 hδ hι hΔs
    hw hM (by linarith) hA hscale hιK htol hK₀η hAη hdη hd1 J U pin hJne hUne hF hJ hJsep hpin
    hU4 hdeg hheight hdens htwo hlinefr hquad

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.code_algebra, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseANumerics.lean:149-195, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Algebra of the code bound.** In the setting of `quad_algebra`, with `H / u ≤ Hu`:
`8 Jc / M ≤ 8 Z Kc³ (98 K)² q Hu / (v² Rm²)`. -/
theorem code_algebra {Jc Z a H Kc K Rm u v q Hu : ℝ} (hZ : 0 ≤ Z) (hKc : 0 < Kc) (hK : 0 < K)
    (hH : 0 < H) (hRm : 0 < Rm) (hu : 0 < u) (hv : 0 < v) (hq : 0 < q)
    (hcount : Jc * ((a / Kc) ^ 2 * (Rm / (2 * (49 * (K * H)))) ^ 2) ≤ Z) (ha : u * v ≤ a)
    (hHu : H / u ≤ Hu) :
    8 * Jc / (H / (Kc * (q * u))) ≤
      8 * Z * Kc ^ 3 * (2 * (49 * K)) ^ 2 * q * Hu / (v ^ 2 * Rm ^ 2) := by
  have ha0 : 0 < a := lt_of_lt_of_le (mul_pos hu hv) ha
  set t := 2 * (49 * (K * H)) with ht
  have ht0 : 0 < t := by positivity
  have h1 : Jc * (a ^ 2 * Rm ^ 2) ≤ Z * (Kc ^ 2 * t ^ 2) := by
    have e : (a / Kc) ^ 2 * (Rm / t) ^ 2 = a ^ 2 * Rm ^ 2 / (Kc ^ 2 * t ^ 2) := by
      field_simp
    rw [e, mul_div_assoc', div_le_iff₀ (by positivity)] at hcount
    exact hcount
  have h2 : (u * v) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
  have hJ' : Jc * ((u * v) ^ 2 * Rm ^ 2) ≤ Z * (Kc ^ 2 * t ^ 2) := by
    rcases le_or_gt Jc 0 with hJ | hJ
    · have : Jc * ((u * v) ^ 2 * Rm ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hJ (by positivity)
      have : 0 ≤ Z * (Kc ^ 2 * t ^ 2) := by positivity
      linarith
    · have h3 : Jc * ((u * v) ^ 2 * Rm ^ 2) ≤ Jc * (a ^ 2 * Rm ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) hJ.le
      linarith
  have hHu0 : H / u ≤ Hu := hHu
  have hL : 8 * Jc / (H / (Kc * (q * u))) = 8 * Jc * (Kc * q * u) / H := by
    field_simp
  rw [hL, div_le_div_iff₀ hH (by positivity)]
  -- `Jc ≤ Z Kc² t² / ((u v)² Rm²)` and `H ≤ Hu u`
  have hHle : H ≤ Hu * u := by rwa [div_le_iff₀ hu] at hHu0
  have hJle : Jc ≤ Z * (Kc ^ 2 * t ^ 2) / ((u * v) ^ 2 * Rm ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; exact hJ'
  rw [ht] at hJle
  have hfin : 8 * Jc * (Kc * q * u) * (v ^ 2 * Rm ^ 2) ≤
      8 * (Z * (Kc ^ 2 * (2 * (49 * (K * H))) ^ 2) / ((u * v) ^ 2 * Rm ^ 2)) * (Kc * q * u) *
        (v ^ 2 * Rm ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have hsimp : 8 * (Z * (Kc ^ 2 * (2 * (49 * (K * H))) ^ 2) / ((u * v) ^ 2 * Rm ^ 2)) *
      (Kc * q * u) * (v ^ 2 * Rm ^ 2) = 8 * Z * Kc ^ 3 * (2 * (49 * K)) ^ 2 * q * H * (H / u) := by
    field_simp
  rw [hsimp] at hfin
  have hHu' : H * (H / u) ≤ H * Hu := mul_le_mul_of_nonneg_left hHu0 hH.le
  nlinarith [mul_le_mul_of_nonneg_left hHu' (by positivity : (0:ℝ) ≤ 8 * Z * Kc ^ 3 * (2 * (49 * K)) ^ 2 * q)]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.caseA_window_contradiction, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAContradiction.lean:48-231, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Case A at a window with a dense tube is contradictory.** -/
theorem caseA_window_contradiction {s η δ₀ : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hTE : TwoEndsFalse ((1 - s) / 2) (2 * s - 1) (1 - s) η δ₀)
    {r ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)}
    {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
    (hC : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb) (hn : 0 < n) (hr1 : r < 1)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n)
    (hrδ : 10 * r ≤ palScale r n a) (hδρ30 : 30 * palScale r n a ≤ palScale r n h)
    (hρδ : palScale r n h ^ 2 ≤ palScale r n a)
    (hρsmall : 21440 * palBase r n * palScale r n h ≤ 1 / 2)
    {d : ℝ} (hunif : ∀ t : ℕ, t ≤ n → |bushProfile r n S p₀ t - s * t| ≤ d * n)
    {c₂ : ℝ} (hrc : r ≤ c₂) (hcfar : r ^ (-κ) * c₂ ^ (1 - s) ≤ 1 / 2) (KY : ℕ)
    (hKY : ((S.image Prod.fst).card : ℝ) ≤ 2 ^ KY)
    {T : E2 × E2} (hT : T ∈ S.image (fun q => tb h (tb a (cls q))))
    {dens : ℝ}
    (hdens : dens * (((windowPins S cls tb a h T).image
        (tubeCol (tubeAxis T) (palScale r n h / 2))).card : ℝ) *
        (windowLines S cls tb a h T).card ≤
      ((((windowPins S cls tb a h T).image (tubeCol (tubeAxis T) (palScale r n h / 2))) ×ˢ
        (windowLines S cls tb a h T)).filter (fun p : ℝ × (E2 × E2) =>
          ∃ x ∈ windowPins S cls tb a h T, windowPin S cls tb a h T p.2 x ∧
            tubeCol (tubeAxis T) (palScale r n h / 2) x = p.1)).card)
    (hdens1 : dens ≤ 1)
    (htol : tubeTol (27 * palScale r n a) (16 * palScale r n h) (palScale r n h / 2) ≤ δ₀)
    (hdη : (tubeTol (27 * palScale r n a) (16 * palScale r n h) (palScale r n h / 2)) ^ η ≤ dens)
    (hK₀η : max (max 27 (lineFrConst r s ε c₂ (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY
        (S.image cls).card d (palBase r n)))
        (winK0J r s ε d (winZ r s ε c₂ (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY
          (S.image cls).card (palScale r n h))) ≤
      (tubeTol (27 * palScale r n a) (16 * palScale r n h) (palScale r n h / 2)) ^ (-η))
    (hAη : twoEndedConst r κ ε ≤
      (tubeTol (27 * palScale r n a) (16 * palScale r n h) (palScale r n h / 2)) ^ (-η))
    (hcode : winC2 r s ε d (winZ r s ε c₂ (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY
          (S.image cls).card (palScale r n h)) * (palScale r n h / palScale r n a) ^ s ≤
      (tubeTol (27 * palScale r n a) (16 * palScale r n h) (palScale r n h / 2)) ^
        (-(1 - (1 - s) / 2))) : False := by
  set δ := palScale r n a with hδ
  set ρ := palScale r n h with hρ
  set K := r ^ (-ε) with hK
  have hr0 : 0 < r := hC.fail.r_pos
  have hK0 : 0 < K := Real.rpow_pos_of_pos hr0 _
  have hδ0 : 0 < δ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hB1 : 1 ≤ palBase r n := (palBase_gt_one hr0 hr1 hn).le
  have hρ142 : 142 * ρ ≤ 1 / 2 := by
    have h1 : 1 * ρ ≤ palBase r n * ρ := mul_le_mul_of_nonneg_right hB1 hρ0.le
    linarith
  have hρ12 : ρ ≤ 1 / 2 := by linarith
  have hδρ2 : 2 * δ ≤ ρ := by linarith
  have hrδ1 : r ≤ δ := by linarith
  -- the tube `T`
  obtain ⟨qT, hqT, hqTT⟩ := Finset.mem_image.mp hT
  have hDn : ∀ q ∈ D, ‖q.1‖ ≤ 4 ∧ ‖q.2‖ = 1 := fun q hq =>
    ⟨hC.fail.P_norm _ (hC.fail.D_mem q hq).1, (hC.fail.D_mem q hq).2⟩
  have hclsJ : cls qT ∈ J₀ := hC.cls_mem qT (hC.sub hqT)
  have hlJ : tb a (cls qT) ∈ J₀ := hC.tubes_sub a (hC.tube_mem a ha _ hclsJ)
  have hTJ : T ∈ J₀ := by rw [← hqTT]; exact hC.tubes_sub h (hC.tube_mem h hh _ hlJ)
  obtain ⟨hT4, hT2⟩ := hDn T (hC.lines_sub hTJ)
  have hqTW : qT ∈ windowLabels S cls tb a h T := mem_windowLabels.mpr ⟨hqT, hqTT⟩
  have hJne : (windowLines S cls tb a h T).Nonempty := ⟨_, Finset.mem_image_of_mem _ hqTW⟩
  have hUne : (windowPins S cls tb a h T).Nonempty := ⟨_, Finset.mem_image_of_mem _ hqTW⟩
  -- geometry
  obtain ⟨hgeo, hsep, hpinw, hU4⟩ := window_geometry hC ha hh hrδ1 T
  -- arc averages
  set avgH := arcAvg ρ S p₀ with havgH
  set avgA := arcAvg δ S p₀ with havgA
  obtain ⟨havgH_lo, havgH_hi⟩ := arcAvg_bounds hC hr1 hn hp₀ hunif hh
  obtain ⟨havgA_lo, -⟩ := arcAvg_bounds hC hr1 hn hp₀ hunif ha
  have havgH0 : 0 < avgH := lt_of_lt_of_le (by positivity) havgH_lo
  -- pin degree
  have harc : ∀ p ∈ S.image Prod.fst, ∀ e ∈ bushOf S p,
      avgH ≤ K * ((arcNormals ρ S p e).card : ℝ) := by
    intro p _ e he
    exact (hC.arc_avg_bounds hh hp₀ (p, e) (mem_bushOf.mp he)).2
  set Kc := K ^ 2 * arcTubeConst with hKc
  have hCa : 0 < arcTubeConst := by unfold arcTubeConst; norm_num
  have hKc0 : 0 < Kc := by positivity
  set q := 2 * K * 3 ^ s with hq
  set u := (δ / r) ^ s with hu
  have hq0 : 0 < q := by positivity
  have hu0 : 0 < u := by positivity
  set M := avgH / (Kc * (q * u)) with hM
  have hM0 : 0 < M := by positivity
  have h3δ : (3 * δ / r) ^ s = 3 ^ s * u := by
    rw [hu, show 3 * δ / r = 3 * (δ / r) by ring, Real.mul_rpow (by norm_num) (by positivity)]
  have hdeg : ∀ x ∈ windowPins S cls tb a h T,
      M ≤ (((windowLines S cls tb a h T).filter
        (fun j => windowPin S cls tb a h T j x)).card : ℝ) := by
    intro x hx
    have hpd := window_pin_degree hC ha hh hrδ1 (by linarith) hρ142 hK0
      (hC.bal_pin_tube2 h hh a ha) harc T hx
    have e : M = avgH / (K ^ 2 * arcTubeConst) / (2 * (K * (3 * δ / r) ^ s)) := by
      rw [hM, hKc, hq, h3δ]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  -- the window count
  set CY := r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ) with hCY
  set Z := winZ r s ε c₂ CY KY (S.image cls).card ρ with hZ
  have hcount := window_lines_card_le_avg hC hs0 hs1.le ha hh hrδ hδρ2 hρ142 hT hp₀ hrc hcfar
    KY hKY
  have hZ0 : 0 ≤ Z := by
    rw [hZ]; unfold winZ
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg
      (quadConst_nonneg hr0 hK0.le (by linarith)) (Nat.cast_nonneg _)))
      (mul_nonneg nearTubeConst_pos.le (pinConst_nonneg' hρ0 (by linarith) (by positivity)))
  set v := r ^ (ε + d) with hv
  set Rm := r ^ (ε - s) with hRm
  have hv0 : 0 < v := Real.rpow_pos_of_pos hr0 _
  have hRm0 : 0 < Rm := Real.rpow_pos_of_pos hr0 _
  -- `64 #J ≤ K0J M²`
  have hq64 := quad_algebra (Jc := ((windowLines S cls tb a h T).card : ℝ)) (Z := Z) (a := avgA)
    (H := avgH) (Kc := Kc) (K := K) (Rm := Rm) (u := u) (v := v) (q := q) hZ0 hKc0 hK0 havgH0
    hRm0 hu0 hv0 hq0 hcount havgA_lo
  have hK0J : 64 * Z * Kc ^ 4 * (2 * (49 * K)) ^ 2 * q ^ 2 / (v ^ 2 * Rm ^ 2) =
      winK0J r s ε d Z := by
    unfold winK0J; rw [hKc, hq, hv, hRm]
  rw [hK0J] at hq64
  -- `8 #J / M ≤ winC2 (ρ / δ)^s`
  have hHu : avgH / u ≤ 2 ^ s * r ^ (-(ε + d)) * (ρ / δ) ^ s := by
    rw [div_le_iff₀ hu0]
    have e1 : (ρ / δ) ^ s * (δ / r) ^ s = (ρ / r) ^ s := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp
    have e : 2 ^ s * r ^ (-(ε + d)) * (ρ / δ) ^ s * u = 2 ^ s * (ρ / r) ^ s * r ^ (-(ε + d)) := by
      calc 2 ^ s * r ^ (-(ε + d)) * (ρ / δ) ^ s * u
          = 2 ^ s * r ^ (-(ε + d)) * ((ρ / δ) ^ s * (δ / r) ^ s) := by rw [hu]; ring
        _ = 2 ^ s * (ρ / r) ^ s * r ^ (-(ε + d)) := by rw [e1]; ring
    rw [e]; exact havgH_hi
  have hcode0 := code_algebra (Jc := ((windowLines S cls tb a h T).card : ℝ)) (Z := Z)
    (a := avgA) (H := avgH) (Kc := Kc) (K := K) (Rm := Rm) (u := u) (v := v) (q := q)
    (Hu := 2 ^ s * r ^ (-(ε + d)) * (ρ / δ) ^ s) hZ0 hKc0 hK0 havgH0 hRm0 hu0 hv0 hq0 hcount
    havgA_lo hHu
  have hC2 : 8 * Z * Kc ^ 3 * (2 * (49 * K)) ^ 2 * q * (2 ^ s * r ^ (-(ε + d)) * (ρ / δ) ^ s) /
      (v ^ 2 * Rm ^ 2) = winC2 r s ε d Z * (ρ / δ) ^ s := by
    unfold winC2; rw [hKc, hq, hv, hRm]; ring
  rw [hC2] at hcode0
  -- the constants of the tube contradiction
  set LF := lineFrConst r s ε c₂ CY KY (S.image cls).card d (palBase r n) with hLF
  set K₀ := max (max 27 LF) (winK0J r s ε d Z) with hK₀
  have hK₀27 : 27 ≤ K₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hLFK : LF ≤ K₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hK0JK : winK0J r s ε d Z ≤ K₀ := le_max_right _ _
  have hquad : 64 * ((windowLines S cls tb a h T).card : ℝ) ≤ K₀ * M ^ 2 :=
    hq64.trans (mul_le_mul_of_nonneg_right hK0JK (sq_nonneg _))
  have hF : 8 * ((windowLines S cls tb a h T).card : ℝ) / M ≤
      (tubeTol (27 * δ) (16 * ρ) (ρ / 2)) ^ (-(1 - (1 - s) / 2)) := by
    refine le_trans ?_ hcode
    rw [hM]; exact hcode0
  -- two-ended lines
  have htwo := window_two_ended hC ha hh hs0 hs1.le hrδ1 hρ12 hδρ2 hρδ T hT2
  have hA0 : 0 ≤ twoEndedConst r κ ε := by unfold twoEndedConst; positivity
  -- tube-line Frostman
  have htolδ : δ / (100 * ρ) ≤ tubeTol (27 * δ) (16 * ρ) (ρ / 2) := by
    rw [tubeTol_half hρ0, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 ≤ 8 * ρ ^ 2 * (100 * ρ) := by positivity
    have h2 : δ * (64 * ρ) ≤ 108 * δ * (100 * ρ) := by
      have := mul_pos hδ0 hρ0
      linarith
    linarith
  have hlf := hC.window_line_frostman hs0 hs1.le hn hr1 ha hh hδρ2 (by linarith) hρsmall hT hp₀
    hrc hcfar KY hKY hunif
  have hlinefr : ∀ x y ρ' : ℝ, tubeTol (27 * δ) (16 * ρ) (ρ / 2) ≤ ρ' →
      (((windowLines S cls tb a h T).filter (fun j =>
        |(tubeLine (tubeAxis T) (lineChart (tubeAxis T) T).1 (lineChart (tubeAxis T) T).2
          (4 * (16 * ρ)) j).1 - x| ≤ ρ' ∧
        |(tubeLine (tubeAxis T) (lineChart (tubeAxis T) T).1 (lineChart (tubeAxis T) T).2
          (4 * (16 * ρ)) j).2 - y| ≤ ρ')).card : ℝ) ≤
        K₀ * ρ' ^ (1 + (2 * s - 1)) * (windowLines S cls tb a h T).card := by
    intro x y ρ' hρ'
    have h1 := hlf x y ρ' (htolδ.trans hρ')
    have he : (1 + (2 * s - 1)) = 2 * s := by ring
    rw [he]
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_right hLFK
    have hρ'0 : 0 ≤ ρ' := (le_trans (by positivity) htolδ).trans hρ'
    exact Real.rpow_nonneg hρ'0 _
  -- the contradiction in the tube
  have hscale : 4 * (16 * ρ) * (ρ / 2) ≤ 2 * (27 * δ) := by
    have e : 4 * (16 * ρ) * (ρ / 2) = 32 * ρ ^ 2 := by ring
    rw [e]; linarith
  exact caseA_window_two_ends_false hTE hT2 hT4 hρ0 hδ0 hρ12 (by positivity) hscale hM0 hK₀27 hA0
    htol hK₀η hAη hdη hdens1 (windowLines S cls tb a h T) (windowPins S cls tb a h T)
    (windowPin S cls tb a h T) hJne hUne hF hgeo hsep hpinw hU4 hdeg hdens htwo hlinefr hquad

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.card_filter_product_eq_sum, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/HeavyColumns.lean:29-39, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open scoped BigOperators
section Heavy
variable {β' : Type*}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Counting a relation on a product row by row. -/
theorem card_filter_product_eq_sum (I : Finset ℝ) (J : Finset β') (R : ℝ → β' → Prop) :
    ((((I ×ˢ J).filter (fun p => R p.1 p.2))).card : ℝ) =
      ∑ y ∈ I, ((J.filter (fun j => R y j)).card : ℝ) := by
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.card_filter]
  push_cast
  rfl

end Heavy
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.heavyCols, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/HeavyColumns.lean:41-44, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open scoped BigOperators
section Heavy
variable {β' : Type*}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The heavy columns. -/
noncomputable def heavyCols (I : Finset ℝ) (J : Finset β') (R : ℝ → β' → Prop) (d : ℝ) :
    Finset ℝ :=
  I.filter (fun y => d / 2 * (J.card : ℝ) ≤ ((J.filter (fun j => R y j)).card : ℝ))

end Heavy
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.many_heavy, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/BridgeThin.lean:86-115, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Columns meeting a large share of a family: if `∑_{x ∈ S} f x ≥ c #S M` with `f ≤ M` and
`M > 0`, then at least `(c/2) #S` columns have `f x ≥ (c/2) M`. -/
theorem many_heavy {α : Type*} (S : Finset α) (f : α → ℝ) {c M : ℝ} (hM : 0 < M)
    (hf : ∀ x ∈ S, f x ≤ M) (hsum : c * S.card * M ≤ ∑ x ∈ S, f x) :
    c / 2 * S.card ≤ ((S.filter (fun x => c / 2 * M ≤ f x)).card : ℝ) := by
  classical
  by_cases hc : c ≤ 0
  · have : c / 2 * (S.card : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Nat.cast_nonneg _)
    exact this.trans (Nat.cast_nonneg _)
  push Not at hc
  set H := S.filter (fun x => c / 2 * M ≤ f x) with hH
  set N := S.filter (fun x => ¬ (c / 2 * M ≤ f x)) with hN
  have hsplit : ∑ x ∈ S, f x = ∑ x ∈ H, f x + ∑ x ∈ N, f x :=
    (Finset.sum_filter_add_sum_filter_not S _ f).symm
  have h1 : ∑ x ∈ H, f x ≤ H.card * M := by
    calc ∑ x ∈ H, f x ≤ ∑ _x ∈ H, M :=
          Finset.sum_le_sum (fun x hx => hf x (Finset.mem_filter.mp hx).1)
      _ = H.card * M := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcM : 0 ≤ c / 2 * M := by positivity
  have h2 : ∑ x ∈ N, f x ≤ S.card * (c / 2 * M) := by
    calc ∑ x ∈ N, f x ≤ ∑ _x ∈ N, c / 2 * M :=
          Finset.sum_le_sum (fun x hx => le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2))
      _ = N.card * (c / 2 * M) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S.card * (c / 2 * M) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hcM
  have h3 : c / 2 * S.card * M ≤ H.card * M := by
    have : c * S.card * M ≤ H.card * M + S.card * (c / 2 * M) := by linarith
    linarith
  exact le_of_mul_le_mul_right h3 hM

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.card_heavy_ge, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/HeavyColumns.lean:46-54, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open scoped BigOperators
section Heavy
variable {β' : Type*}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem card_heavy_ge (I : Finset ℝ) (J : Finset β') (R : ℝ → β' → Prop) {d : ℝ}
    (hJ : J.Nonempty)
    (hdens : d * (I.card : ℝ) * J.card ≤ ((((I ×ˢ J).filter (fun p => R p.1 p.2))).card : ℝ)) :
    d / 2 * (I.card : ℝ) ≤ ((heavyCols I J R d).card : ℝ) := by
  have hJpos : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have hsum := card_filter_product_eq_sum I J R
  have h := many_heavy I (fun y => ((J.filter (fun j => R y j)).card : ℝ)) (c := d) hJpos
    (fun y _ => by exact_mod_cast Finset.card_filter_le _ _) (by rw [← hsum]; exact hdens)
  simpa [heavyCols] using h

end Heavy
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData

end WZAdaptation
