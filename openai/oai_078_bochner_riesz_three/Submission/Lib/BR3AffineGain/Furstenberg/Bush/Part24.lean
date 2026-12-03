-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part24.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part23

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
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.winZ_le_power, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAPowers.lean:12-53, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The class count entering the quadratic and degree estimates has an
explicit small-power loss. -/
theorem HighConfig.winZ_le_power
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    {ℓ ν w : ℝ} {KY : ℕ} (hr1 : r ≤ 1) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hw : 0 < w) (hw26 : 26 * w ≤ 1)
    (hpin : pinConst w (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY ≤
      r ^ (-2 * ε - ν)) :
    winZ r s ε (r ^ ℓ) (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY
      (S.image cls).card w ≤
      (5200 * nearTubeConst) * r ^ (-(10 * ε + 2 * s + ε₀ + ℓ * s + ν)) := by
  classical
  have hr := H.fail.r_pos
  have hsub : S.image cls ⊆ J₀ := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    exact H.cls_mem q (H.sub hq)
  have hlines : ((S.image cls).card : ℝ) ≤ r ^ (-(2 * s) - ε₀) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (H.fail.few_lines J₀ H.lines_sub H.lines_sep).le
  have hquad : quadConst r s ε (r ^ (-ε)) (r ^ ℓ) ≤
      5200 * r ^ (-3 * ε - 3 * ε - ℓ * s) :=
    tubeConst_le_power hr hr1 hs1 hε
  have hCn := nearTubeConst_pos
  have hquad0 := quadConst_nonneg (s := s) (ε := ε) hr
    (Real.rpow_nonneg hr.le (-ε)) (Real.rpow_pos_of_pos hr ℓ)
  have hpin0 : 0 ≤ pinConst w (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY :=
    pinConst_nonneg' hw hw26 (by positivity)
  unfold winZ
  calc
    _ ≤ (r ^ (-ε)) ^ 2 *
        ((5200 * r ^ (-3 * ε - 3 * ε - ℓ * s)) * r ^ (-(2 * s) - ε₀)) *
        (nearTubeConst * r ^ (-2 * ε - ν)) := by gcongr
    _ = (5200 * nearTubeConst) * ((r ^ (-ε)) ^ (2 : ℕ) *
        r ^ (-3 * ε - 3 * ε - ℓ * s) * r ^ (-(2 * s) - ε₀) * r ^ (-2 * ε - ν)) := by ring
    _ = _ := by
      congr 1
      rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add hr,
        ← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1
      norm_num
      ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.caseACodeConst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseABudget.lean:11-12, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

noncomputable def caseACodeConst : ℝ :=
  96 * (5200 * nearTubeConst) * arcTubeConst ^ (3 : ℕ) * 98 ^ (2 : ℕ)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.caseAQuadraticConst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseABudget.lean:8-9, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

noncomputable def caseAQuadraticConst : ℝ :=
  64 * (5200 * nearTubeConst) * arcTubeConst ^ (4 : ℕ) * 98 ^ (2 : ℕ) * 36

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.caseAPowerConst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseABudget.lean:14-15, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

noncomputable def caseAPowerConst (s : ℝ) : ℝ :=
  27 + windowPowerConst s + caseAQuadraticConst + caseACodeConst * 2 ^ s + 31422600

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.caseAPowerConst_bounds, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseABudget.lean:17-27, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem caseAPowerConst_bounds (s : ℝ) :
    27 ≤ caseAPowerConst s ∧ windowPowerConst s ≤ caseAPowerConst s ∧
      caseAQuadraticConst ≤ caseAPowerConst s ∧
      caseACodeConst * 2 ^ s ≤ caseAPowerConst s ∧ 31422600 ≤ caseAPowerConst s := by
  have hCn := nearTubeConst_pos
  have hAC : 0 < arcTubeConst := by unfold arcTubeConst; norm_num
  have hline : 0 ≤ windowPowerConst s := by unfold windowPowerConst windowGeomConst; positivity
  have hquad : 0 ≤ caseAQuadraticConst := by unfold caseAQuadraticConst; positivity
  have hcode : 0 ≤ caseACodeConst * 2 ^ s := by unfold caseACodeConst; positivity
  unfold caseAPowerConst
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.twoEndedConst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowTwoEnded.lean:173-174, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The constant of `window_two_ended`. -/
def twoEndedConst (r κ ε : ℝ) : ℝ := 11 * (3 * r ^ (-κ) * 72 * (r ^ (-ε)) ^ 2 * 13225)

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.winC2, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAContradiction.lean:43-46, lib da2150fe199f.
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

/-- The constant of `8 #J / M ≤ winC2 (ρ / δ)^s`. -/
def winC2 (r s ε d Z : ℝ) : ℝ :=
  8 * Z * ((r ^ (-ε)) ^ 2 * arcTubeConst) ^ 3 * (2 * (49 * r ^ (-ε))) ^ 2 *
    (2 * r ^ (-ε) * 3 ^ s) * (2 ^ s * r ^ (-(ε + d))) / ((r ^ (ε + d)) ^ 2 * (r ^ (ε - s)) ^ 2)

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.winC2_le_power, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAPowers.lean:84-115, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Power bookkeeping for the projection-cover exponent of the selected tube. -/
theorem winC2_le_power {r s ε d u Z C : ℝ}
    (hr : 0 < r) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (hZ : Z ≤ C * r ^ (-(10 * ε + 2 * s + u))) :
    winC2 r s ε d Z ≤
      (96 * C * arcTubeConst ^ (3 : ℕ) * 98 ^ (2 : ℕ)) *
        r ^ (-(24 * ε + u + 3 * d)) := by
  have hAC : 0 < arcTubeConst := by unfold arcTubeConst; norm_num
  have h3 : (3 : ℝ) ^ s ≤ 3 := by
    calc (3 : ℝ) ^ s ≤ 3 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
      _ = 3 := Real.rpow_one _
  have h2 : (2 : ℝ) ^ s ≤ 2 := by
    calc (2 : ℝ) ^ s ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
      _ = 2 := Real.rpow_one _
  unfold winC2
  calc
    _ ≤ 8 * (C * r ^ (-(10 * ε + 2 * s + u))) *
        ((r ^ (-ε)) ^ 2 * arcTubeConst) ^ 3 * (2 * (49 * r ^ (-ε))) ^ 2 *
        (2 * r ^ (-ε) * 3) * (2 * r ^ (-(ε + d))) /
          ((r ^ (ε + d)) ^ 2 * (r ^ (ε - s)) ^ 2) := by gcongr
    _ = (96 * C * arcTubeConst ^ (3 : ℕ) * 98 ^ (2 : ℕ)) *
        ((r ^ (-ε)) ^ (9 : ℕ) * r ^ (-(10 * ε + 2 * s + u)) * r ^ (-(ε + d)) /
          ((r ^ (ε + d)) ^ (2 : ℕ) * (r ^ (ε - s)) ^ (2 : ℕ))) := by ring
    _ = _ := by
      congr 1
      repeat rw [← Real.rpow_mul_natCast hr.le]
      rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_sub hr]
      congr 1
      norm_num
      ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.winK0J, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAContradiction.lean:38-41, lib da2150fe199f.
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

/-- The constant of `64 #J ≤ K0J M²`. -/
def winK0J (r s ε d Z : ℝ) : ℝ :=
  64 * Z * ((r ^ (-ε)) ^ 2 * arcTubeConst) ^ 4 * (2 * (49 * r ^ (-ε))) ^ 2 *
    (2 * r ^ (-ε) * 3 ^ s) ^ 2 / ((r ^ (ε + d)) ^ 2 * (r ^ (ε - s)) ^ 2)

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.winK0J_le_power, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAPowers.lean:55-82, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Power bookkeeping for the quadratic constant of the selected tube. -/
theorem winK0J_le_power {r s ε d u Z C : ℝ}
    (hr : 0 < r) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (hZ : Z ≤ C * r ^ (-(10 * ε + 2 * s + u))) :
    winK0J r s ε d Z ≤
      (64 * C * arcTubeConst ^ (4 : ℕ) * 98 ^ (2 : ℕ) * 36) *
        r ^ (-(26 * ε + u + 2 * d)) := by
  have hAC : 0 < arcTubeConst := by unfold arcTubeConst; norm_num
  have h3 : (3 : ℝ) ^ s ≤ 3 := by
    calc (3 : ℝ) ^ s ≤ 3 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
      _ = 3 := Real.rpow_one _
  unfold winK0J
  calc
    _ ≤ 64 * (C * r ^ (-(10 * ε + 2 * s + u))) *
        ((r ^ (-ε)) ^ 2 * arcTubeConst) ^ 4 * (2 * (49 * r ^ (-ε))) ^ 2 *
        (2 * r ^ (-ε) * 3) ^ 2 / ((r ^ (ε + d)) ^ 2 * (r ^ (ε - s)) ^ 2) := by
          gcongr
    _ = (64 * C * arcTubeConst ^ (4 : ℕ) * 98 ^ (2 : ℕ) * 36) *
        ((r ^ (-ε)) ^ (12 : ℕ) * r ^ (-(10 * ε + 2 * s + u)) /
          ((r ^ (ε + d)) ^ (2 : ℕ) * (r ^ (ε - s)) ^ (2 : ℕ))) := by ring
    _ = _ := by
      congr 1
      repeat rw [← Real.rpow_mul_natCast hr.le]
      rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_sub hr]
      congr 1
      norm_num
      ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.caseA_constants_le_power, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseABudget.lean:54-115, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- All three coefficient bounds at a window fit a single linear error
budget. The same dyadic range is used for the tube and the fine scale. -/
theorem HighConfig.caseA_constants_le_power
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    {ℓ ν d w : ℝ} {KY : ℕ}
    (hr1 : r ≤ 1) (hr26 : 26 * r ≤ 1) (hn : 0 < n)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε) (hε₀ : 0 ≤ ε₀) (hκ : 0 ≤ κ)
    (hℓ : 0 ≤ ℓ) (hν : 0 ≤ ν) (hd : 0 ≤ d)
    (hw : 0 < w) (hw26 : 26 * w ≤ 1)
    (hpinr : pinConst r (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY ≤ r ^ (-2 * ε - ν))
    (hpinw : pinConst w (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY ≤ r ^ (-2 * ε - ν)) :
    let U := 30 * ε + ε₀ + ℓ * s + ν + 4 * d + 2 * s / n + κ
    let Q := caseAPowerConst s * r ^ (-U)
    let Z := winZ r s ε (r ^ ℓ) (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY (S.image cls).card w
    max (max 27 (lineFrConst r s ε (r ^ ℓ) (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY
      (S.image cls).card d (palBase r n))) (winK0J r s ε d Z) ≤ Q ∧
    twoEndedConst r κ ε ≤ Q ∧ winC2 r s ε d Z * 2 ^ s ≤ Q := by
  dsimp only
  let U := 30 * ε + ε₀ + ℓ * s + ν + 4 * d + 2 * s / n + κ
  let Z := winZ r s ε (r ^ ℓ) (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY (S.image cls).card w
  have hr := H.fail.r_pos
  have hCn := nearTubeConst_pos
  have hAC : 0 < arcTubeConst := by unfold arcTubeConst; norm_num
  have hB := caseAPowerConst_bounds s
  have hB0 : 0 ≤ caseAPowerConst s := by linarith only [hB.1]
  have hlen : 0 ≤ 2 * s / (n : ℝ) := by positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have lift {C u : ℝ} (hC : 0 ≤ C) (hCB : C ≤ caseAPowerConst s) (hu : u ≤ U) :
      C * r ^ (-u) ≤ caseAPowerConst s * r ^ (-U) := by
    exact mul_le_mul hCB (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith))
      (Real.rpow_nonneg hr.le _) hB0
  have hZ : Z ≤ (5200 * nearTubeConst) * r ^ (-(10 * ε + 2 * s + (ε₀ + ℓ * s + ν))) := by
    convert H.winZ_le_power (ℓ := ℓ) hr1 hs1 hε hw hw26 hpinw using 1 <;> ring
  have hquad := winK0J_le_power (d := d) hr hs1 (by positivity : 0 ≤ 5200 * nearTubeConst) hZ
  have hcode := winC2_le_power (d := d) hr hs1 (by positivity : 0 ≤ 5200 * nearTubeConst) hZ
  have hline := H.lineFrConst_le_power hr1 hr26 hn hs0 hs1 hε hε₀ hℓ hν hd hpinr
  have h27 : (27 : ℝ) ≤ caseAPowerConst s * r ^ (-U) := by
    simpa using lift (C := 27) (u := 0) (by norm_num) hB.1 hU
  have hline' := hline.trans (lift (by unfold windowPowerConst windowGeomConst; positivity)
    hB.2.1 (by dsimp [U]; linarith only [hε, hκ]))
  have hquad' := hquad.trans (lift (by positivity)
    hB.2.2.1 (by dsimp [U]; linarith only [hε, hd, hlen, hκ]))
  have htwo : twoEndedConst r κ ε = 31422600 * r ^ (-(κ + 2 * ε)) := by
    unfold twoEndedConst
    calc
      _ = 31422600 * (r ^ (-κ) * (r ^ (-ε)) ^ (2 : ℕ)) := by ring
      _ = _ := by
        rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add hr]
        congr 1
        norm_num
        ring
  have htwo' : twoEndedConst r κ ε ≤ caseAPowerConst s * r ^ (-U) := by
    rw [htwo]
    exact lift (by norm_num) hB.2.2.2.2 (by dsimp [U]; nlinarith only [hε, hε₀, hℓ, hs0, hν, hd, hlen])
  have hcode' : winC2 r s ε d Z * 2 ^ s ≤ caseAPowerConst s * r ^ (-U) := by
    calc
      _ ≤ (caseACodeConst * r ^ (-(24 * ε + (ε₀ + ℓ * s + ν) + 3 * d))) * 2 ^ s :=
        mul_le_mul_of_nonneg_right hcode (Real.rpow_nonneg (by norm_num) _)
      _ = (caseACodeConst * 2 ^ s) * r ^ (-(24 * ε + (ε₀ + ℓ * s + ν) + 3 * d)) := by ring
      _ ≤ _ := lift (by unfold caseACodeConst; positivity) hB.2.2.2.1
        (by dsimp [U]; linarith only [hε, hd, hlen, hκ])
  exact ⟨max_le (max_le h27 hline') hquad', htwo', hcode'⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.FailData.normalized_point_coefficient, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowNumerics.lean:163-180, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The normalized point constant in the pin estimate has loss `2ε`. -/
theorem FailData.normalized_point_coefficient {r s ε₀ ε : ℝ}
    {P : Finset E2} {D : Finset (E2 × E2)} (h : FailData r s ε₀ ε P D) :
    r ^ (-ε) / r / (P.card : ℝ) ≤ r ^ (-2 * ε) := by
  have hr := h.r_pos
  have hP : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr h.P_ne
  have hid : r ^ (-2 * ε) * r ^ (ε - 1) = r ^ (-ε) / r := by
    calc
      r ^ (-2 * ε) * r ^ (ε - 1) = r ^ (-ε - 1) := by
        rw [← Real.rpow_add hr]
        congr 1
        ring
      _ = r ^ (-ε) / r ^ (1 : ℝ) := Real.rpow_sub hr _ _
      _ = _ := by rw [Real.rpow_one]
  rw [div_le_iff₀ hP]
  calc r ^ (-ε) / r = r ^ (-2 * ε) * r ^ (ε - 1) := hid.symm
    _ ≤ r ^ (-2 * ε) * (P.card : ℝ) :=
      mul_le_mul_of_nonneg_left h.P_card (Real.rpow_nonneg hr.le _)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.FailData.pin_dyadic_range, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowNumerics.lean:128-161, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A failed configuration admits a dyadic counting range with a logarithmic
length controlled independently of the number of pins. -/
theorem FailData.pin_dyadic_range {r s ε₀ ε : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ ε P D) (hr1 : r ≤ 1) (hε : ε ≤ 1) :
    ∃ KY : ℕ, (P.card : ℝ) ≤ 2 ^ KY ∧
      (KY : ℝ) + 1 ≤ 2 * (Real.logb 2 (1 / r) + 2) := by
  have hr := h.r_pos
  have hP : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr h.P_ne
  have hP1 : (1 : ℝ) ≤ P.card := by exact_mod_cast Finset.card_pos.mpr h.P_ne
  have hpow : r ^ (-ε) ≤ 1 / r := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have hcard : (P.card : ℝ) ≤ 4 * (1 / r) ^ (2 : ℕ) := by
    calc (P.card : ℝ) ≤ r ^ (-ε) * (4 / r) := h.P_card_le (by linarith)
      _ ≤ (1 / r) * (4 / r) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by ring
  have hlog0 : 0 ≤ Real.logb 2 (P.card : ℝ) := Real.logb_nonneg (by norm_num) hP1
  let KY := ⌈Real.logb 2 (P.card : ℝ)⌉₊
  have hupper : (P.card : ℝ) ≤ 2 ^ KY := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.le_ceil (Real.logb 2 (P.card : ℝ)))
    rwa [Real.rpow_logb (by norm_num) (by norm_num) hP, Real.rpow_natCast] at hh
  have hlog : Real.logb 2 (P.card : ℝ) ≤ 2 + 2 * Real.logb 2 (1 / r) := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hP hcard
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [Real.logb_mul (by norm_num) (by positivity), h4, Real.logb_pow] at hh
    simpa using hh
  refine ⟨KY, hupper, ?_⟩
  have hh := Nat.ceil_lt_add_one hlog0
  dsimp [KY]
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.pinRatioConst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowNumerics.lean:8-9, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The explicit geometric coefficient of the pin Cauchy--Schwarz estimate. -/
noncomputable def pinRatioConst : ℝ := 128000 * (64 * 26 + 2) * (36 * 26 + 2)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.pinConst_le_log, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowNumerics.lean:11-51, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The pin estimate costs only three logarithms, in addition to its
normalized point Frostman constant. -/
theorem pinConst_le_log {r w C A : ℝ} {KY : ℕ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hrw : r ≤ w) (hw2 : 26 * w ≤ 1 / 2)
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hKY : (KY : ℝ) + 1 ≤ A * (Real.logb 2 (1 / r) + 2)) :
    pinConst w C KY ≤ pinRatioConst * A ^ 2 * C * (Real.logb 2 (1 / r) + 2) ^ 3 := by
  have hw : 0 < w := hr.trans_le hrw
  have hlogr : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr).mpr hr1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog21 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh ⊢
    exact hh
  have hlogbr : 0 ≤ Real.logb 2 (1 / r) := by
    unfold Real.logb
    exact div_nonneg hlogr hlog2.le
  have hlogr' : Real.log (1 / r) ≤ Real.logb 2 (1 / r) := by
    unfold Real.logb
    rw [le_div_iff₀ hlog2]
    nlinarith
  have harg : 1 / (26 * w) ≤ 1 / r := by
    apply one_div_le_one_div_of_le hr
    linarith
  have hlogw : Real.log (1 / (26 * w)) ≤ Real.logb 2 (1 / r) :=
    (Real.log_le_log (by positivity) harg).trans hlogr'
  have hlogw0 : 0 ≤ Real.log (1 / (26 * w)) := by
    apply Real.log_nonneg
    rw [one_le_div (by positivity)]
    linarith
  have hlog : 1 + Real.log (1 / (26 * w)) ≤ Real.logb 2 (1 / r) + 2 := by linarith
  have hRat : 0 ≤ pinRatioConst := by unfold pinRatioConst; positivity
  have hid : pinConst w C KY = pinRatioConst * C *
      (1 + Real.log (1 / (26 * w))) * ((KY : ℝ) + 1) ^ 2 := by
    unfold pinConst pinRatioConst
    field_simp
  rw [hid]
  calc
    _ ≤ pinRatioConst * C * (Real.logb 2 (1 / r) + 2) *
        (A * (Real.logb 2 (1 / r) + 2)) ^ 2 := by gcongr
    _ = _ := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_move_two_prism_fan_avoidance.small_delta_log, obligation o220, Submission/Obl/wz_move_two_prism_fan_avoidance/Coloring.lean:115-163, lib da2150fe199f.
section
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_move_two_prism_fan_avoidance
open Finset
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem small_delta_log {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d₀ →
      C * (Real.logb 2 (1 / δ) + 2) ≤ δ ^ (-s) := by
  set ε : ℝ := s / 2 with hε_def
  have hε : 0 < ε := by positivity
  set L : ℝ := Real.log 2 with hL_def
  have hL : 0 < L := Real.log_pos (by norm_num)
  set C' : ℝ := C * (1 / (ε * L) + 2) with hC'_def
  have hC' : 0 ≤ C' := by positivity
  set M : ℝ := C' + 1 with hM_def
  have hM : 0 < M := by positivity
  have hMe : 0 < M ^ ε⁻¹ := Real.rpow_pos_of_pos hM _
  refine ⟨min 1 (M ^ ε⁻¹)⁻¹, lt_min one_pos (inv_pos.mpr hMe), min_le_left _ _, ?_⟩
  intro δ hδ hδd
  have hδ1 : δ ≤ 1 := hδd.trans (min_le_left _ _)
  have hδM : δ ≤ (M ^ ε⁻¹)⁻¹ := hδd.trans (min_le_right _ _)
  set t : ℝ := δ⁻¹ with ht_def
  have ht0 : 0 < t := inv_pos.mpr hδ
  have ht1 : 1 ≤ t := (one_le_inv₀ hδ).mpr hδ1
  have htM : M ^ ε⁻¹ ≤ t := (le_inv_comm₀ hδ hMe).mp hδM
  set u : ℝ := t ^ ε with hu_def
  have hu1 : 1 ≤ u := Real.one_le_rpow ht1 hε.le
  have huM : M ≤ u := by
    have := Real.rpow_le_rpow hMe.le htM hε.le
    rwa [Real.rpow_inv_rpow hM.le hε.ne'] at this
  have hlog : Real.log t ≤ u / ε := Real.log_le_rpow_div ht0.le hε
  have hlogb : Real.logb 2 (1 / δ) = Real.log t / L := by
    rw [one_div]
    rfl
  have hrhs : δ ^ (-s) = u * u := by
    rw [Real.rpow_neg_eq_inv_rpow, ← ht_def, hu_def, ← Real.rpow_add ht0]
    congr 1
    rw [hε_def]
    ring
  rw [hlogb, hrhs]
  have h1 : Real.log t / L ≤ u / (ε * L) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hlog hL.le
  have h2 : Real.log t / L + 2 ≤ u * (1 / (ε * L) + 2) := by
    have : u * (1 / (ε * L) + 2) = u / (ε * L) + 2 * u := by ring
    rw [this]
    linarith
  have h3 : C * (Real.log t / L + 2) ≤ C' * u := by
    calc C * (Real.log t / L + 2) ≤ C * (u * (1 / (ε * L) + 2)) :=
          mul_le_mul_of_nonneg_left h2 hC
      _ = C' * u := by rw [hC'_def]; ring
  have h4 : C' * u ≤ u * u :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_move_two_prism_fan_avoidance
end


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.pinConst_small_power, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowNumerics.lean:53-93, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Uniform absorption of all logarithms in the pin estimate. -/
theorem pinConst_small_power {ν A : ℝ} (hν : 0 < ν) (hA : 1 ≤ A) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ r w u C : ℝ, ∀ KY : ℕ,
      0 < r → r ≤ r₀ → r ≤ w → 26 * w ≤ 1 / 2 → 0 ≤ C → C ≤ r ^ (-u) →
      (KY : ℝ) + 1 ≤ A * (Real.logb 2 (1 / r) + 2) →
      pinConst w C KY ≤ r ^ (-u - ν) := by
  let H : ℝ := pinRatioConst * A ^ 2
  have hH : 1 ≤ H := by
    have hRat : 1 ≤ pinRatioConst := by unfold pinRatioConst; norm_num
    have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
    exact one_le_mul_of_one_le_of_one_le hRat hA2
  obtain ⟨r₀, hr₀, hr₀1, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_move_two_prism_fan_avoidance.small_delta_log
      (s := ν / 3) (C := H) (by positivity) (by linarith)
  refine ⟨r₀, hr₀, hr₀1, ?_⟩
  intro r w u C KY hr hrr hrw hw hC hCu hKY
  have hr1 := hrr.trans hr₀1
  set L : ℝ := Real.logb 2 (1 / r) + 2
  have hL : 0 ≤ L := by
    have hh : 0 ≤ Real.logb 2 (1 / r) := by
      unfold Real.logb
      exact div_nonneg (Real.log_nonneg ((one_le_div hr).mpr hr1))
        (Real.log_pos (by norm_num)).le
    dsimp [L]
    linarith
  have hHL : H * L ≤ r ^ (-(ν / 3)) := hsmall r hr hrr
  have hH3 : H ≤ H ^ 3 := by nlinarith [sq_nonneg (H - 1)]
  have hpow : H * L ^ 3 ≤ r ^ (-ν) := by
    calc H * L ^ 3 ≤ H ^ 3 * L ^ 3 := mul_le_mul_of_nonneg_right hH3 (pow_nonneg hL _)
      _ = (H * L) ^ 3 := (mul_pow _ _ _).symm
      _ ≤ (r ^ (-(ν / 3))) ^ (3 : ℕ) := by gcongr
      _ = r ^ (-ν) := by
        rw [← Real.rpow_mul_natCast hr.le]
        congr 1
        norm_num
  have hbase := pinConst_le_log hr hr1 hrw hw hC (by linarith) hKY
  calc pinConst w C KY ≤ H * C * L ^ 3 := hbase
    _ ≤ H * r ^ (-u) * L ^ 3 := by gcongr
    _ = r ^ (-u) * (H * L ^ 3) := by ring
    _ ≤ r ^ (-u) * r ^ (-ν) := by gcongr
    _ = r ^ (-u - ν) := by rw [← Real.rpow_add hr]; congr 1

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fail_pinConst_small_power, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowNumerics.lean:182-201, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A single dyadic range controls the pin estimate at every intermediate
tube width, with all geometric and logarithmic constants absorbed. -/
theorem fail_pinConst_small_power {ν : ℝ} (hν : 0 < ν) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ r s ε₀ ε : ℝ,
      ∀ (P : Finset E2) (D : Finset (E2 × E2)),
      FailData r s ε₀ ε P D → r ≤ r₀ → ε ≤ 1 →
      ∃ KY : ℕ, (P.card : ℝ) ≤ 2 ^ KY ∧ ∀ w : ℝ, r ≤ w → 26 * w ≤ 1 / 2 →
        pinConst w (r ^ (-ε) / r / (P.card : ℝ)) KY ≤ r ^ (-2 * ε - ν) := by
  obtain ⟨r₀, hr₀, hr₀1, hsmall⟩ := pinConst_small_power (A := 2) hν (by norm_num)
  refine ⟨r₀, hr₀, hr₀1, ?_⟩
  intro r s ε₀ ε P D h hrr hε
  obtain ⟨KY, hKY, hKYlog⟩ := h.pin_dyadic_range (hrr.trans hr₀1) hε
  refine ⟨KY, hKY, ?_⟩
  intro w hrw hw
  have hCY : 0 ≤ r ^ (-ε) / r / (P.card : ℝ) :=
    div_nonneg (div_nonneg (Real.rpow_nonneg h.r_pos.le _) h.r_pos.le) (Nat.cast_nonneg _)
  have hCpow : r ^ (-ε) / r / (P.card : ℝ) ≤ r ^ (-(2 * ε)) := by
    simpa only [neg_mul] using h.normalized_point_coefficient
  simpa only [neg_mul] using hsmall r w (2 * ε) (r ^ (-ε) / r / (P.card : ℝ)) KY
    h.r_pos hrr hrw hw hCY hCpow hKYlog

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.small_loss_transfer, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLoss.lean:7-41, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A fixed constant and a sufficiently small fine-scale loss fit inside
any prescribed loss at a scale bounded above by a fixed positive power. -/
theorem small_loss_transfer {c ζ A D : ℝ} (hc : 0 < c) (hζ : 0 < ζ)
    (hA : 0 ≤ A) (hD : 0 < D) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ r δ x : ℝ,
      0 < r → r ≤ r₀ → 0 < δ → δ ≤ D * r ^ c → x ≤ c * ζ / 2 →
        A * r ^ (-x) ≤ δ ^ (-ζ) := by
  have hDZ : 0 < D ^ (-ζ) := Real.rpow_pos_of_pos hD _
  obtain ⟨r₁, hr₁, hsmall⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
    (a := c * ζ / 2) (B := D ^ (-ζ) / (A + 1)) (by positivity) (by positivity)
  refine ⟨min r₁ 1, lt_min hr₁ zero_lt_one, min_le_right _ _, ?_⟩
  intro r δ x hr hrr hδ hδr hx
  have hr1 : r ≤ 1 := hrr.trans (min_le_right _ _)
  have hsm := hsmall r hr (hrr.trans (min_le_left _ _))
  have hcoeff : A * r ^ (c * ζ / 2) ≤ D ^ (-ζ) := by
    have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < A + 1)).mp hsm
    have hp := Real.rpow_nonneg hr.le (c * ζ / 2)
    nlinarith
  have hbase : A * r ^ (-x) ≤ D ^ (-ζ) * r ^ (-c * ζ) := by
    calc
      A * r ^ (-x) ≤ A * r ^ (-(c * ζ / 2)) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)) hA
      _ = (A * r ^ (c * ζ / 2)) * r ^ (-c * ζ) := by
        rw [mul_assoc, ← Real.rpow_add hr]
        congr 1
        ring
      _ ≤ D ^ (-ζ) * r ^ (-c * ζ) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hr.le _)
  have heq : D ^ (-ζ) * r ^ (-c * ζ) = (D * r ^ c) ^ (-ζ) := by
    rw [Real.mul_rpow hD.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
    congr 1
    ring
  rw [heq] at hbase
  exact hbase.trans (Real.rpow_le_rpow_of_nonpos hδ hδr (by linarith))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.caseA_parameter_cutoff, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAParameters.lean:7-105, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Choose the regularity and profile errors before the palette length.
All coefficient conditions of Case A then hold at every admissible model
scale, using one common dyadic range for the pins. -/
theorem caseA_parameter_cutoff {s γ η : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ ℓ d₀ ε' : ℝ, ∃ N₀ : ℕ,
      0 < ℓ ∧ ℓ ≤ 1 ∧ 0 < d₀ ∧ 0 < ε' ∧ ε' ≤ 1 ∧ 0 < N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 52 ∧
      ∀ (r ε₀ ε κ d : ℝ) (P : Finset E2) (D S J₀ : Finset (E2 × E2))
        (cls : E2 × E2 → E2 × E2) (J₁ : ℕ → Finset (E2 × E2))
        (tb : ℕ → E2 × E2 → E2 × E2),
        HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb → r ≤ r₀ →
        0 ≤ ε₀ → ε₀ ≤ ε' → 0 ≤ ε → ε ≤ ε' → 0 ≤ κ → κ ≤ ε' →
        0 ≤ d → d ≤ d₀ →
        ∀ w δ : ℝ, r ≤ w → 26 * w ≤ 1 / 2 → 0 < δ → δ ≤ 1 → δ ≤ 2 * r ^ γ →
        r ≤ r ^ ℓ ∧ r ^ (-κ) * (r ^ ℓ) ^ (1 - s) ≤ 1 / 2 ∧
        ∃ KY : ℕ, ((S.image Prod.fst).card : ℝ) ≤ 2 ^ KY ∧
          max (max 27 (lineFrConst r s ε (r ^ ℓ)
            (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY (S.image cls).card d (palBase r n)))
            (winK0J r s ε d (winZ r s ε (r ^ ℓ)
              (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY (S.image cls).card w)) ≤ δ ^ (-η) ∧
          twoEndedConst r κ ε ≤ δ ^ (-η) ∧
          winC2 r s ε d (winZ r s ε (r ^ ℓ)
            (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY (S.image cls).card w) * 2 ^ s ≤
              δ ^ (-((1 - s) / 2)) := by
  let μ := min η ((1 - s) / 2)
  have hμ : 0 < μ := lt_min hη (by positivity)
  let τ := γ * μ / 1000
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let ℓ := min 1 τ
  have hℓ : 0 < ℓ := lt_min zero_lt_one hτ
  have hℓ1 : ℓ ≤ 1 := min_le_left _ _
  have hℓτ : ℓ ≤ τ := min_le_right _ _
  let ε' := min 1 (min τ (ℓ * (1 - s) / 2))
  have hε' : 0 < ε' := lt_min zero_lt_one (lt_min hτ (by positivity))
  have hε'1 : ε' ≤ 1 := min_le_left _ _
  have hε'τ : ε' ≤ τ := (min_le_right _ _).trans (min_le_left _ _)
  have hε'ℓ : ε' ≤ ℓ * (1 - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * s / τ + 1)
  have hN₀pos : 0 < N₀ := by
    have hh : 0 ≤ 2 * s / τ := by positivity
    have hh' : (0 : ℝ) < N₀ := by linarith
    exact_mod_cast hh'
  obtain ⟨rP, hrP, _, hpin⟩ := fail_pinConst_small_power hτ
  have hC : 0 ≤ caseAPowerConst s := by linarith only [(caseAPowerConst_bounds s).1]
  obtain ⟨rT, hrT, _, htransfer⟩ := small_loss_transfer hγ hμ hC (D := 2) (by norm_num)
  obtain ⟨rF, hrF, hfar⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
    (a := ℓ * (1 - s) / 2) (B := 1 / 2) (by positivity) (by norm_num)
  refine ⟨ℓ, τ, ε', N₀, hℓ, hℓ1, hτ, hε', hε'1, hN₀pos, ?_⟩
  intro n hn
  have hnpos : 0 < n := hN₀pos.trans_le hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hlen : 2 * s / (n : ℝ) ≤ τ := by
    have hnn : (N₀ : ℝ) ≤ n := by exact_mod_cast hn
    have hh : 2 * s / τ ≤ (n : ℝ) := by linarith
    have hh' := (div_le_iff₀ hτ).mp hh
    rw [div_le_iff₀ hnR]
    linarith
  refine ⟨min rP (min rT (min rF (1 / 52))),
    lt_min hrP (lt_min hrT (lt_min hrF (by norm_num))),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
  intro r ε₀ ε κ d P D S J₀ cls J₁ tb H hrr hε₀ hε₀' hε hεsmall hκ hκsmall hd hdsmall
    w δ hrw hw26 hδ hδ1 hδr
  have hr := H.fail.r_pos
  have hrP' := hrr.trans (min_le_left _ _)
  have hrT' := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrF' := hrr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr52 : r ≤ 1 / 52 := hrr.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr1 : r < 1 := by linarith
  have hετ := hεsmall.trans hε'τ
  have hε₀τ := hε₀'.trans hε'τ
  have hκτ := hκsmall.trans hε'τ
  have hκℓ := hκsmall.trans hε'ℓ
  have hε1 := hεsmall.trans hε'1
  have hℓs : ℓ * s ≤ τ := by nlinarith only [hℓ.le, hℓτ, hs1.le]
  have hbudget : 30 * ε + ε₀ + ℓ * s + τ + 4 * d + 2 * s / n + κ ≤ γ * μ / 2 := by
    have he : γ * μ = 1000 * τ := by dsimp [τ]; ring
    rw [he]
    linarith only [hετ, hε₀τ, hℓs, hlen, hκτ, hdsmall, hτ]
  have hrℓ : r ≤ r ^ ℓ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr1.le hℓ1
  have hfar' : r ^ (-κ) * (r ^ ℓ) ^ (1 - s) ≤ 1 / 2 := by
    rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    exact (Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith only [hκℓ])).trans
      (hfar r hr hrF')
  obtain ⟨KY, hKY, hPC⟩ := hpin r s ε₀ ε (S.image Prod.fst) S H.failS hrP' hε1
  have hPCr := hPC r le_rfl (by linarith only [hr52])
  have hPCw := hPC w hrw hw26
  have hb := H.caseA_constants_le_power (ℓ := ℓ) (ν := τ) (d := d) hr1.le (by linarith only [hr52])
    hnpos hs0 hs1.le hε hε₀ hκ hℓ.le hτ.le hd (hr.trans_le hrw) (by linarith only [hw26]) hPCr hPCw
  have hfit := htransfer r δ (30 * ε + ε₀ + ℓ * s + τ + 4 * d + 2 * s / n + κ)
    hr hrT' hδ hδr hbudget
  have hηpow : δ ^ (-μ) ≤ δ ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg (min_le_left _ _))
  have hepow : δ ^ (-μ) ≤ δ ^ (-((1 - s) / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg (min_le_right _ _))
  exact ⟨hrℓ, hfar', KY, hKY, hb.1.trans (hfit.trans hηpow),
    hb.2.1.trans (hfit.trans hηpow), hb.2.2.trans (hfit.trans hepow)⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.caseA_trim_window, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAScales.lean:26-51, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Moving the fine end of the window one palette step leaves room for
coarse counting estimates that require the class width to exceed `r`. -/
theorem caseA_trim_window {c L : ℝ} {n h a : ℕ}
    (hc : 0 < c) (hL : 1 ≤ L) (hn : 0 < n) (han : a ≤ n)
    (hnL : 4 * L ≤ (n : ℝ)) (hnc : 4 * L / c ≤ (n : ℝ))
    (hna : (n : ℝ) ≤ L * a) (hah : (a : ℝ) ≤ 2 * h)
    (hgap : (h : ℝ) + c * a ≤ a) :
    h < a - 1 ∧ a - 1 < n ∧ (n : ℝ) ≤ (2 * L) * (a - 1 : ℕ) ∧
      ((a - 1 : ℕ) : ℝ) ≤ 2 * h ∧
      (h : ℝ) + (c / 2) * (a - 1 : ℕ) ≤ (a - 1 : ℕ) := by
  have hL0 : 0 < L := by linarith
  have ha4 : (4 : ℝ) ≤ a := by nlinarith only [hnL, hna, hL0]
  have ha1 : 1 ≤ a := by exact_mod_cast (show (1 : ℝ) ≤ a by linarith)
  have hca : 4 ≤ c * a := by
    have hh := (div_le_iff₀ hc).mp hnc
    nlinarith only [hh, hna, hL0, hc]
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha1, Nat.cast_one]
  have hha : (h : ℝ) < (a - 1 : ℕ) := by rw [hcast]; linarith only [hgap, hca]
  refine ⟨by exact_mod_cast hha, by omega, ?_, ?_, ?_⟩
  · rw [hcast]
    nlinarith only [hna, ha4, hL0]
  · rw [hcast]
    linarith only [hah]
  · rw [hcast]
    nlinarith only [hgap, hca, hc]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.arcAvg, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowCounts.lean:54-56, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The average number of normals of `p₀` per occupied `ρ`-arc. -/
noncomputable def arcAvg (ρ : ℝ) (S : Finset (E2 × E2)) (p₀ : E2) : ℝ :=
  ((bushOf S p₀).card : ℝ) / ((bushOf S p₀).image (arcOf ρ)).card

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.arcNormals, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/AtScale.lean:67-69, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 197726a72f30.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The normals of the bush of `p` in the arc of `e`. -/
noncomputable def arcNormals (ρ : ℝ) (S : Finset (E2 × E2)) (p e : E2) : Finset E2 :=
  (bushOf S p).filter (fun f => arcOf ρ f = arcOf ρ e)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.card_arc_fiber, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/AtScale.lean:128-148, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 197726a72f30.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Labels over `p` with normal in the arc of `e`, counted as normals. -/
theorem card_arc_fiber (ρ : ℝ) (S : Finset (E2 × E2)) (p e : E2) :
    (S.filter (fun a => a.1 = p ∧ arcOf ρ a.2 = arcOf ρ e)).card =
      (arcNormals ρ S p e).card := by
  classical
  have himg : (S.filter (fun a => a.1 = p ∧ arcOf ρ a.2 = arcOf ρ e)).image Prod.snd =
      arcNormals ρ S p e := by
    ext f
    simp only [Finset.mem_image, Finset.mem_filter, arcNormals, mem_bushOf]
    constructor
    · rintro ⟨a, ⟨haS, ha1, ha2⟩, rfl⟩
      refine ⟨?_, ha2⟩
      rw [show a = (p, a.2) from Prod.ext ha1 rfl] at haS
      exact haS
    · rintro ⟨hf, hfa⟩
      exact ⟨(p, f), ⟨hf, rfl, hfa⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injOn]
  intro a ha b hb hab
  have ha1 := (Finset.mem_filter.mp ha).2.1
  have hb1 := (Finset.mem_filter.mp hb).2.1
  exact Prod.ext (ha1.trans hb1.symm) hab

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.exists_arc_le_avg, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowCounts.lean:58-96, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Some arc of `p₀` holds at most the average, some at least the average. -/
theorem exists_arc_le_avg (ρ : ℝ) {S : Finset (E2 × E2)} {p₀ : E2}
    (hne : (bushOf S p₀).Nonempty) :
    (∃ e ∈ bushOf S p₀, ((arcNormals ρ S p₀ e).card : ℝ) ≤ arcAvg ρ S p₀) ∧
      (∃ e ∈ bushOf S p₀, arcAvg ρ S p₀ ≤ ((arcNormals ρ S p₀ e).card : ℝ)) := by
  classical
  set B := bushOf S p₀ with hB
  set A := B.image (arcOf ρ) with hA
  have hApos : (0 : ℝ) < A.card := by
    obtain ⟨e, he⟩ := hne
    exact_mod_cast Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ he⟩
  have hsum : (B.card : ℝ) = ∑ a ∈ A, ((B.filter (fun e => arcOf ρ e = a)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image (arcOf ρ) B
  have hfib : ∀ e ∈ B, (B.filter (fun f => arcOf ρ f = arcOf ρ e)) = arcNormals ρ S p₀ e := by
    intro e _; rfl
  have hAne : A.Nonempty := by
    obtain ⟨e, he⟩ := hne
    exact ⟨_, Finset.mem_image_of_mem _ he⟩
  constructor
  · obtain ⟨a, ha, hmin⟩ := A.exists_min_image (fun a => ((B.filter (fun e => arcOf ρ e = a)).card : ℝ))
      hAne
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨e, he, ?_⟩
    rw [← hfib e he, arcAvg, ← hB, le_div_iff₀ hApos, hsum]
    calc ((B.filter (fun f => arcOf ρ f = arcOf ρ e)).card : ℝ) * A.card
        = ∑ _a ∈ A, ((B.filter (fun f => arcOf ρ f = arcOf ρ e)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ A, ((B.filter (fun f => arcOf ρ f = a)).card : ℝ) :=
          Finset.sum_le_sum (fun a ha => hmin a ha)
  · obtain ⟨a, ha, hmax⟩ := A.exists_max_image (fun a => ((B.filter (fun e => arcOf ρ e = a)).card : ℝ))
      hAne
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨e, he, ?_⟩
    rw [← hfib e he, arcAvg, ← hB, div_le_iff₀ hApos, hsum]
    calc ∑ a ∈ A, ((B.filter (fun f => arcOf ρ f = a)).card : ℝ)
        ≤ ∑ _a ∈ A, ((B.filter (fun f => arcOf ρ f = arcOf ρ e)).card : ℝ) :=
          Finset.sum_le_sum (fun a ha => hmax a ha)
      _ = ((B.filter (fun f => arcOf ρ f = arcOf ρ e)).card : ℝ) * A.card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.arc_avg_bounds, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowCounts.lean:98-132, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Arc counts against the average of a reference pin** (`bal_pin_arc`): every occupied
(pin, `palScale j`-arc) holds between `avg / K` and `K · avg` normals, `K = r^(-ε)`. -/
theorem HighConfig.arc_avg_bounds (hC : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    {j : ℕ} (hj : j ≤ n) {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) :
    ∀ q ∈ S, ((arcNormals (palScale r n j) S q.1 q.2).card : ℝ) ≤
        r ^ (-ε) * arcAvg (palScale r n j) S p₀ ∧
      arcAvg (palScale r n j) S p₀ ≤ r ^ (-ε) * (arcNormals (palScale r n j) S q.1 q.2).card := by
  classical
  intro q hq
  set ρ := palScale r n j with hρ
  have hbal := hC.bal_pin_arc j hj
  obtain ⟨q₀, hq₀S, hq₀p⟩ := Finset.mem_image.mp hp₀
  have hne : (bushOf S p₀).Nonempty := ⟨q₀.2, by rw [mem_bushOf, ← hq₀p]; exact hq₀S⟩
  obtain ⟨⟨e₁, he₁, hle⟩, ⟨e₂, he₂, hge⟩⟩ := exists_arc_le_avg ρ hne
  -- the fiber of a label `(p, e)` of the (pin, arc) map has the size of `arcNormals ρ S p e`
  have hfib : ∀ x ∈ S, ((leafFiber S (fun q => (q.1, arcOf ρ q.2)) x).card : ℝ) =
      (arcNormals ρ S x.1 x.2).card := by
    intro x _
    have := card_arc_fiber ρ S x.1 x.2
    have heq : leafFiber S (fun q => (q.1, arcOf ρ q.2)) x =
        S.filter (fun a => a.1 = x.1 ∧ arcOf ρ a.2 = arcOf ρ x.2) := by
      ext a; simp [leafFiber, Prod.ext_iff]
    rw [heq]; exact_mod_cast this
  have hm₁ : (p₀, e₁) ∈ S := by rw [← mem_bushOf]; exact he₁
  have hm₂ : (p₀, e₂) ∈ S := by rw [← mem_bushOf]; exact he₂
  have h1 := hbal q hq (p₀, e₁) hm₁
  have h2 := hbal (p₀, e₂) hm₂ q hq
  rw [hfib q hq, hfib _ hm₁] at h1
  rw [hfib q hq, hfib _ hm₂] at h2
  have hK : 0 ≤ r ^ (-ε) := Real.rpow_nonneg hC.fail.r_pos.le _
  constructor
  · calc ((arcNormals ρ S q.1 q.2).card : ℝ) ≤ r ^ (-ε) * (arcNormals ρ S p₀ e₁).card := h1
      _ ≤ r ^ (-ε) * arcAvg ρ S p₀ := mul_le_mul_of_nonneg_left hle hK
  · calc arcAvg ρ S p₀ ≤ (arcNormals ρ S p₀ e₂).card := hge
      _ ≤ r ^ (-ε) * (arcNormals ρ S q.1 q.2).card := h2

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.label_facts, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowCounts.lean:26-36, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Norms, memberships and the class geometry of the labels of `S`. -/
theorem HighConfig.label_facts (hC : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    {q : E2 × E2} (hq : q ∈ S) :
    q ∈ D ∧ ‖q.1‖ ≤ 4 ∧ ‖q.2‖ = 1 ∧ cls q ∈ J₀ ∧ ‖(cls q).1‖ ≤ 4 ∧ ‖(cls q).2‖ = 1 ∧
      (|inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
        (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r)) := by
  have hqD := hC.sub hq
  have hcl := hC.cls_mem q hqD
  have hclD := hC.lines_sub hcl
  exact ⟨hqD, hC.fail.P_norm _ (hC.fail.D_mem q hqD).1, (hC.fail.D_mem q hqD).2, hcl,
    hC.fail.P_norm _ (hC.fail.D_mem _ hclD).1, (hC.fail.D_mem _ hclD).2, hC.cls_geo q hqD⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.tube_facts, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowCounts.lean:38-52, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Norms, memberships and geometry of the tubes at a palette index `j ≤ n`. -/
theorem HighConfig.tube_facts (hC : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    {j : ℕ} (hj : j ≤ n) :
    (∀ ℓ ∈ J₀, tb j ℓ ∈ J₁ j) ∧ (∀ ℓ ∈ J₀, tb j ℓ ∈ J₀) ∧ (∀ ℓ ∈ J₀, ‖ℓ.1‖ ≤ 4) ∧
      (∀ k ∈ J₁ j, ‖k.1‖ ≤ 4 ∧ ‖k.2‖ = 1) ∧
      (∀ x ∈ J₁ j, ∀ y ∈ J₁ j, x ≠ y → StripSep (palScale r n j) x y) ∧
      (∀ ℓ ∈ J₀, |inner ℝ (ℓ.1 - (tb j ℓ).1) (tb j ℓ).2| < 9 * palScale r n j ∧
        (dist ℓ.2 (tb j ℓ).2 < palScale r n j ∨ dist ℓ.2 (-(tb j ℓ).2) < palScale r n j)) := by
  have hDn : ∀ q ∈ D, ‖q.1‖ ≤ 4 ∧ ‖q.2‖ = 1 := fun q hq =>
    ⟨hC.fail.P_norm _ (hC.fail.D_mem q hq).1, (hC.fail.D_mem q hq).2⟩
  refine ⟨fun ℓ hℓ => hC.tube_mem j hj ℓ hℓ,
    fun ℓ hℓ => hC.tubes_sub j (hC.tube_mem j hj ℓ hℓ),
    fun ℓ hℓ => (hDn ℓ (hC.lines_sub hℓ)).1,
    fun k hk => hDn k (hC.lines_sub (hC.tubes_sub j hk)),
    hC.tubes_sep j hj, hC.tube_geo j hj⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.weak_quadratic_sum, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/StripIncidence.lean:14-83, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
--     Ported from internal o141/x0563, commit 58c4a1f; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Dyadic selection converts a weak quadratic bound on rich subfamilies into an
incidence bound. The weights may vanish. -/
theorem weak_quadratic_sum {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (w : ι → ℕ) (K : ℕ) (B : ℝ)
    (hw : ∀ i ∈ J, (w i : ℝ) ≤ (2 : ℝ) ^ K)
    (hweak : ∀ a : ℝ, 0 < a → ∀ S : Finset ι, S ⊆ J →
      (∀ i ∈ S, a ≤ w i) → a ^ 2 * S.card ≤ B) :
    (∑ i ∈ J, (w i : ℝ)) ^ 2 ≤ 4 * B * (K + 1) ^ 2 * J.card := by
  classical
  have hB : 0 ≤ B := by
    simpa using hweak 1 (by norm_num) ∅ (Finset.empty_subset _) (by simp)
  let J' := J.filter fun i => 0 < w i
  have hsum : (∑ i : J', (w i : ℝ)) = ∑ i ∈ J, (w i : ℝ) := by
    rw [Finset.sum_coe_sort J' (fun i => (w i : ℝ))]
    dsimp only [J']
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs with h
    · rfl
    · simp only [Nat.not_lt, Nat.le_zero] at h
      simp [h]
  have hnonneg : 0 ≤ ∑ i ∈ J, (w i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  by_cases hzero : (∑ i ∈ J, (w i : ℝ)) = 0
  · rw [hzero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hmass : 0 < ∑ i : J', (w i : ℝ) := by
    rw [hsum]
    exact lt_of_le_of_ne hnonneg (Ne.symm hzero)
  obtain ⟨k, hk, S, hSne, hmassS, hS⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_multiscale_finite_tower.dyadic_weights
      (K := K) (fun i : J' => (w i : ℝ)) (a := 1) (by norm_num)
      (fun i => by exact_mod_cast (Finset.mem_filter.mp i.property).2)
      (fun i => by simpa using hw i (Finset.mem_filter.mp i.property).1) hmass
  let T : Finset ι := S.image Subtype.val
  have hTJ : T ⊆ J := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp j.property).1
  have hcard : T.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hcardJ : (T.card : ℝ) ≤ J.card := Nat.cast_le.mpr (Finset.card_le_card hTJ)
  have hlower : ∀ i ∈ T, (2 : ℝ) ^ k ≤ w i := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    simpa using (hS j hj).1
  have hupper : (∑ i ∈ S, (w i : ℝ)) ≤ 2 * (2 : ℝ) ^ k * T.card := by
    calc
      (∑ i ∈ S, (w i : ℝ)) ≤ ∑ _i ∈ S, (2 : ℝ) ^ (k + 1) :=
        Finset.sum_le_sum fun i hi => by simpa using (hS i hi).2.le
      _ = 2 * (2 : ℝ) ^ k * T.card := by simp [hcard, pow_succ]; ring
  have hK : (0 : ℝ) < K + 1 := by positivity
  have hmassT : (∑ i ∈ J, (w i : ℝ)) ≤ 2 * (K + 1) * (2 : ℝ) ^ k * T.card := by
    rw [hsum] at hmassS
    have := (div_le_iff₀ hK).mp (hmassS.trans hupper)
    nlinarith
  have hweakT := hweak ((2 : ℝ) ^ k) (by positivity) T hTJ hlower
  have hprod : ((2 : ℝ) ^ k) ^ 2 * (T.card : ℝ) ^ 2 ≤ B * J.card := by
    calc
      ((2 : ℝ) ^ k) ^ 2 * (T.card : ℝ) ^ 2 =
          (((2 : ℝ) ^ k) ^ 2 * T.card) * T.card := by ring
      _ ≤ B * T.card := mul_le_mul_of_nonneg_right hweakT (Nat.cast_nonneg _)
      _ ≤ B * J.card := mul_le_mul_of_nonneg_left hcardJ hB
  calc
    (∑ i ∈ J, (w i : ℝ)) ^ 2 ≤
        (2 * (K + 1) * (2 : ℝ) ^ k * T.card) ^ 2 :=
      pow_le_pow_left₀ hnonneg hmassT 2
    _ = 4 * (K + 1) ^ 2 * (((2 : ℝ) ^ k) ^ 2 * (T.card : ℝ) ^ 2) := by ring
    _ ≤ 4 * (K + 1) ^ 2 * (B * J.card) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 4 * B * (K + 1) ^ 2 * J.card := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.frame_rot_norm, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WideStripPacking.lean:62-66, lib da2150fe199f.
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
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

private lemma frame_rot_orthogonal (e : E2) : inner ℝ e (rot e) = 0 := by
  rw [inner_coords]
  simp only [rot_zero, rot_one]
  ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

end WZAdaptation
