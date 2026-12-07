-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part21.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part20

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
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.tb_eq_of_mem_windowLines, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowColumns.lean:46-48, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
section Objects
variable {S : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {tb : ℕ → E2 × E2 → E2 × E2} {a h : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem tb_eq_of_mem_windowLines {T j : E2 × E2} (hj : j ∈ windowLines S cls tb a h T) :
    tb h j = T := by
  rw [windowLines_eq_filter] at hj; exact (Finset.mem_filter.mp hj).2

end Objects
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.mem_windowPins_iff, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowColumns.lean:62-74, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
section Objects
variable {S : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {tb : ℕ → E2 × E2 → E2 × E2} {a h : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem mem_windowPins_iff {T : E2 × E2} {x : E2} :
    x ∈ windowPins S cls tb a h T ↔
      ∃ j ∈ windowLines S cls tb a h T, x ∈ pinsOf S (fun q => tb a (cls q)) j := by
  constructor
  · intro hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨tb a (cls q), Finset.mem_image_of_mem _ hq, mem_pinsOf.mpr ⟨q.2, ?_, rfl⟩⟩
    simpa using (mem_windowLabels.mp hq).1
  · rintro ⟨j, hj, hx⟩
    obtain ⟨e, hxe, hej⟩ := mem_pinsOf.mp hx
    have hjT := tb_eq_of_mem_windowLines hj
    have hej' : tb a (cls (x, e)) = j := hej
    exact Finset.mem_image.mpr ⟨(x, e), mem_windowLabels.mpr ⟨hxe, by rw [hej', hjT]⟩, rfl⟩

end Objects
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.perp_perp, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CotFrame.lean:28-30, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem perp_perp (v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v) = -v := by
  ext i
  fin_cases i <;> simp [Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.perp_tubeAxis, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeChart.lean:33-36, lib da2150fe199f.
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

theorem perp_tubeAxis (T : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp (tubeAxis T) = T.2 := by
  have h : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp (-Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp T.2) = -Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp T.2) := by
    ext i; fin_cases i <;> simp [Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp]
  rw [tubeAxis, h, perp_perp, neg_neg]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.transverse_of_close, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeChart.lean:44-61, lib da2150fe199f.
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

/-- A unit vector within `θ ≤ 1/2` of `T.2` or of `-T.2` is transverse to the axis. -/
theorem transverse_of_close {T : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} {e : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} {θ : ℝ} (hT : ‖T.2‖ = 1)
    (hθ : θ ≤ 1 / 2) (hd : dist e T.2 ≤ θ ∨ dist e (-T.2) ≤ θ) :
    1 / 2 ≤ |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp (tubeAxis T))| := by
  rw [perp_tubeAxis]
  have hself : inner ℝ T.2 T.2 = 1 := by
    rw [real_inner_self_eq_norm_sq, hT]; norm_num
  rcases hd with hd | hd
  · have hh := abs_real_inner_le_norm (e - T.2) T.2
    rw [hT, mul_one, inner_sub_left, hself, ← dist_eq_norm] at hh
    have := (abs_le.mp (hh.trans hd)).1
    rw [abs_of_pos (by linarith)]
    linarith
  · have hh := abs_real_inner_le_norm (e - -T.2) T.2
    rw [hT, mul_one, inner_sub_left, inner_neg_left, hself, ← dist_eq_norm] at hh
    have := (abs_le.mp (hh.trans hd)).2
    rw [abs_of_neg (by linarith)]
    linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.tubeAxis_norm, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeChart.lean:30-31, lib da2150fe199f.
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

theorem tubeAxis_norm {T : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hT : ‖T.2‖ = 1) : ‖tubeAxis T‖ = 1 := by
  rw [tubeAxis, norm_neg, perp_norm, hT]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.windowPin_iff, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowColumns.lean:50-60, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
section Objects
variable {S : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {tb : ℕ → E2 × E2 → E2 × E2} {a h : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem windowPin_iff {T j : E2 × E2} (hj : j ∈ windowLines S cls tb a h T) {x : E2} :
    windowPin S cls tb a h T j x ↔ x ∈ pinsOf S (fun q => tb a (cls q)) j := by
  have hjT := tb_eq_of_mem_windowLines hj
  constructor
  · rintro ⟨q, hq, rfl, hqj⟩
    exact mem_pinsOf.mpr ⟨q.2, by simpa using (mem_windowLabels.mp hq).1, hqj⟩
  · intro hx
    obtain ⟨e, hxe, hej⟩ := mem_pinsOf.mp hx
    refine ⟨(x, e), mem_windowLabels.mpr ⟨hxe, ?_⟩, rfl, hej⟩
    have hej' : tb a (cls (x, e)) = j := hej
    rw [hej', hjT]

end Objects
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.coarse_cls_geom, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseWolff.lean:570-583, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Geometry of the composed class map.** A label within `9 r` / `r` of its line, a line
within `9 ρ` / `ρ` of its coarse tube: the label is within `9 (3 ρ)` / `3 ρ` of the tube
(`r ≤ ρ`). -/
theorem coarse_cls_geom {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ) {q ℓ j : E2 × E2}
    (hq4 : ‖q.1‖ ≤ 4) (hℓ4 : ‖ℓ.1‖ ≤ 4) (hℓ1 : ‖ℓ.2‖ = 1) (hj1 : ‖j.2‖ = 1)
    (hgeo : |inner ℝ (q.1 - ℓ.1) ℓ.2| < 9 * r ∧ (dist q.2 ℓ.2 < r ∨ dist q.2 (-ℓ.2) < r))
    (htb : |inner ℝ (ℓ.1 - j.1) j.2| < 9 * ρ ∧ (dist ℓ.2 j.2 < ρ ∨ dist ℓ.2 (-j.2) < ρ)) :
    |inner ℝ (q.1 - j.1) j.2| < 9 * (3 * ρ) ∧ (dist q.2 j.2 < 3 * ρ ∨ dist q.2 (-j.2) < 3 * ρ) := by
  have hpin := pin_near_tube hq4 hℓ4 hℓ1 hj1 hgeo.1 htb.1 htb.2
  have hn := normal_close_trans hgeo.2 htb.2
  refine ⟨by linarith, ?_⟩
  rcases hn with hn | hn
  · left; linarith
  · right; linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.inner_le_of_close, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeUpper.lean:160-184, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `|⟪v, e⟫| ≤ |⟪v, ± f⟫| + 8 |e ∓ f|` for `‖v‖ ≤ 8`. -/
theorem inner_le_of_close {v e f : E2} {A d : ℝ} (hv : ‖v‖ ≤ 8) (hA : |inner ℝ v f| < A)
    (hd : dist e f < d ∨ dist e (-f) < d) : |inner ℝ v e| < A + 8 * d := by
  rcases hd with h | h
  · have e1 : inner ℝ v e = inner ℝ v f + inner ℝ v (e - f) := by
      rw [← inner_add_right]; congr 1; abel
    have e2 : |inner ℝ v (e - f)| ≤ ‖v‖ * ‖e - f‖ := abs_real_inner_le_norm _ _
    have e3 : ‖v‖ * ‖e - f‖ ≤ 8 * d := by
      have hd' : ‖e - f‖ ≤ d := by rw [← dist_eq_norm]; exact h.le
      nlinarith [norm_nonneg v, norm_nonneg (e - f)]
    rw [e1]
    calc |inner ℝ v f + inner ℝ v (e - f)| ≤ |inner ℝ v f| + |inner ℝ v (e - f)| := abs_add_le _ _
      _ < A + 8 * d := by linarith
  · have e1 : inner ℝ v e = -inner ℝ v f + inner ℝ v (e + f) := by
      rw [inner_add_right]; ring
    have e2 : |inner ℝ v (e + f)| ≤ ‖v‖ * ‖e + f‖ := abs_real_inner_le_norm _ _
    have e3 : ‖v‖ * ‖e + f‖ ≤ 8 * d := by
      have hd' : ‖e + f‖ ≤ d := by
        have : dist e (-f) = ‖e + f‖ := by rw [dist_eq_norm, sub_neg_eq_add]
        rw [← this]; exact h.le
      nlinarith [norm_nonneg v, norm_nonneg (e + f)]
    rw [e1]
    calc |-inner ℝ v f + inner ℝ v (e + f)| ≤ |-inner ℝ v f| + |inner ℝ v (e + f)| := abs_add_le _ _
      _ = |inner ℝ v f| + |inner ℝ v (e + f)| := by rw [abs_neg]
      _ < A + 8 * d := by linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.window_geometry, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAObjects.lean:57-118, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **The geometry of the window objects.** -/
theorem window_geometry {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)}
    {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
    (hC : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb) {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n)
    (hrδ : r ≤ palScale r n a) (T : E2 × E2) :
    (∀ j ∈ windowLines S cls tb a h T, ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 ∧
      |inner ℝ (j.1 - T.1) j.2| ≤ 17 * palScale r n h ∧
      (dist j.2 T.2 ≤ palScale r n h ∨ dist j.2 (-T.2) ≤ palScale r n h)) ∧
    (∀ j ∈ windowLines S cls tb a h T, ∀ j' ∈ windowLines S cls tb a h T, j ≠ j' →
      StripSep (palScale r n a) j j') ∧
    (∀ j ∈ windowLines S cls tb a h T, ∀ x ∈ windowPins S cls tb a h T,
      windowPin S cls tb a h T j x → |inner ℝ (x - j.1) j.2| ≤ 27 * palScale r n a) ∧
    (∀ x ∈ windowPins S cls tb a h T, ‖x‖ ≤ 4) := by
  set δ := palScale r n a with hδ
  set ρ := palScale r n h with hρ
  have hr0 : 0 < r := hC.fail.r_pos
  -- norms of labels of `D`
  have hDn : ∀ q ∈ D, ‖q.1‖ ≤ 4 ∧ ‖q.2‖ = 1 := fun q hq =>
    ⟨hC.fail.P_norm _ (hC.fail.D_mem q hq).1, (hC.fail.D_mem q hq).2⟩
  have hJ₀n : ∀ ℓ ∈ J₀, ‖ℓ.1‖ ≤ 4 ∧ ‖ℓ.2‖ = 1 := fun ℓ hℓ => hDn ℓ (hC.lines_sub hℓ)
  -- the lines of the window are `δ`-tubes in `J₀` whose `ρ`-tube is `T`
  have hline : ∀ j ∈ windowLines S cls tb a h T, j ∈ J₁ a ∧ j ∈ J₀ ∧ tb h j = T := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hqS, hqT⟩ := mem_windowLabels.mp hq
    have hcl : cls q ∈ J₀ := hC.cls_mem q (hC.sub hqS)
    have hj1 : tb a (cls q) ∈ J₁ a := hC.tube_mem a ha (cls q) hcl
    exact ⟨hj1, hC.tubes_sub a hj1, hqT⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨-, hj0, hjT⟩ := hline j hj
    obtain ⟨hj4, hj1⟩ := hJ₀n j hj0
    have hg := hC.tube_geo h hh j hj0
    rw [hjT] at hg
    have hT0 : T ∈ J₀ := by
      rw [← hjT]; exact hC.tubes_sub h (hC.tube_mem h hh j hj0)
    obtain ⟨hT4, -⟩ := hJ₀n T hT0
    have hv8 : ‖j.1 - T.1‖ ≤ 8 := by
      calc ‖j.1 - T.1‖ ≤ ‖j.1‖ + ‖T.1‖ := norm_sub_le _ _
        _ ≤ 8 := by linarith
    have hoff : |inner ℝ (j.1 - T.1) j.2| < 9 * ρ + 8 * ρ := by
      have h1 : |inner ℝ (j.1 - T.1) T.2| < 9 * ρ := hg.1
      exact inner_le_of_close hv8 h1 hg.2
    refine ⟨hj1, hj4, by linarith, ?_⟩
    rcases hg.2 with h2 | h2
    · exact Or.inl h2.le
    · exact Or.inr h2.le
  · intro j hj j' hj' hne
    exact hC.tubes_sep a ha j (hline j hj).1 j' (hline j' hj').1 hne
  · intro j _ x _ hpin
    obtain ⟨q, hq, rfl, rfl⟩ := hpin
    obtain ⟨hqS, -⟩ := mem_windowLabels.mp hq
    have hqD := hC.sub hqS
    have hcl : cls q ∈ J₀ := hC.cls_mem q hqD
    have hj0 : tb a (cls q) ∈ J₀ := hC.tubes_sub a (hC.tube_mem a ha (cls q) hcl)
    have hg := coarse_cls_geom (r := r) (ρ := δ) hr0.le hrδ (q := q) (ℓ := cls q)
      (j := tb a (cls q)) (hDn q hqD).1 (hJ₀n _ hcl).1 (hJ₀n _ hcl).2 (hJ₀n _ hj0).2
      (hC.cls_geo q hqD) (hC.tube_geo a ha (cls q) hcl)
    linarith [hg.1]
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact (hDn q (hC.sub (mem_windowLabels.mp hq).1)).1

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.line_cells_le_cols, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowColumns.lean:145-205, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
section Transfer
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The pins of one window line meet at most `121` times as many `ρ`-cells as columns. -/
theorem line_cells_le_cols (hC : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb) {a h : ℕ}
    (ha : a ≤ n) (hh : h ≤ n) (hrδ : r ≤ palScale r n a) (hρ : palScale r n h ≤ 1 / 2)
    (h108 : 108 * palScale r n a ≤ palScale r n h) {T j : E2 × E2}
    (hj : j ∈ windowLines S cls tb a h T) :
    (((pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst).image
        (cellOf (palScale r n h))).card : ℝ) ≤
      121 * (((pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst).image
        (tubeCol (tubeAxis T) (palScale r n h / 2))).card : ℝ) := by
  classical
  obtain ⟨hgeo, -, hwidth, -⟩ := window_geometry hC ha hh hrδ T
  set ρ := palScale r n h with hρdef
  have hρpos : 0 < ρ := palScale_pos hC.fail.r_pos h
  set Pj := pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst with hPj
  set col := tubeCol (tubeAxis T) (ρ / 2) with hcol
  have hjgeo := hgeo j hj
  -- the tube label is a line of `J₀`
  have hjJ : j ∈ J₀ := by
    rw [windowLines_eq_filter] at hj
    exact hC.window_line_mem ha (Finset.mem_filter.mp hj).1
  have hT2 : ‖T.2‖ = 1 := by
    have := (hC.line_norms (hC.tubes_sub h (hC.tube_mem h hh j hjJ))).1
    rwa [tb_eq_of_mem_windowLines hj] at this
  have hv : ‖tubeAxis T‖ = 1 := tubeAxis_norm hT2
  have htr : 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp (tubeAxis T))| :=
    transverse_of_close hT2 hρ hjgeo.2.2.2
  have hpw : ∀ x ∈ Pj, |inner ℝ (x - j.1) j.2| ≤ 27 * palScale r n a := by
    intro x hx
    have hxj := (Finset.mem_inter.mp hx).1
    exact hwidth j hj x (mem_windowPins_iff.mpr ⟨j, hj, hxj⟩) ((windowPin_iff hj).mpr hxj)
  have hsub : Pj.image (cellOf ρ) ⊆ (Pj.image col).biUnion
      (fun c => (Pj.filter (fun x => col x = c)).image (cellOf ρ)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_biUnion.mpr ⟨col x, Finset.mem_image_of_mem _ hx,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, rfl⟩)⟩
  have hgroup : ∀ c ∈ Pj.image col,
      (((Pj.filter (fun x => col x = c)).image (cellOf ρ)).card : ℝ) ≤ 121 := by
    intro c hc
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hc
    set L := 6 * (ρ / 2) + 4 * (27 * palScale r n a) with hL
    have hL0 : 0 ≤ L := by have := palScale_pos hC.fail.r_pos (n := n) a; positivity
    have hclose : ∀ x ∈ Pj.filter (fun x => col x = col x₀), dist x x₀ ≤ L := by
      intro x hx
      obtain ⟨hxP, hxc⟩ := Finset.mem_filter.mp hx
      exact dist_le_of_same_tubeCol' hv (by positivity) hjgeo.1 htr (hpw x hxP) (hpw x₀ hx₀) hxc
    have h1 := cellOf_image_card_le hρpos hL0 x₀ _ hclose
    have hL4 : L + ρ ≤ 5 * ρ := by rw [hL]; linarith
    have h2 : 2 * (L + ρ) / ρ + 1 ≤ 11 := by
      rw [div_add_one hρpos.ne', div_le_iff₀ hρpos]; linarith
    have h3 : 0 ≤ 2 * (L + ρ) / ρ + 1 := by positivity
    have h4 : (2 * (L + ρ) / ρ + 1) ^ 2 ≤ 121 := by nlinarith
    linarith
  calc ((Pj.image (cellOf ρ)).card : ℝ)
      ≤ (((Pj.image col).biUnion
          (fun c => (Pj.filter (fun x => col x = c)).image (cellOf ρ))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ c ∈ Pj.image col, (((Pj.filter (fun x => col x = c)).image (cellOf ρ)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ Pj.image col, (121 : ℝ) := Finset.sum_le_sum hgroup
    _ = 121 * (Pj.image col).card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Transfer
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.pins_subset_image_fst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowColumns.lean:76-80, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
section Objects
variable {S : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {tb : ℕ → E2 × E2 → E2 × E2} {a h : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem pins_subset_image_fst {j : E2 × E2} :
    pinsOf S (fun q => tb a (cls q)) j ⊆ S.image Prod.fst := by
  intro x hx
  obtain ⟨e, hxe, -⟩ := mem_pinsOf.mp hx
  exact Finset.mem_image.mpr ⟨(x, e), hxe, rfl⟩

end Objects
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.tubeCells_eq_windowPins, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowColumns.lean:82-96, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
section Objects
variable {S : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {tb : ℕ → E2 × E2 → E2 × E2} {a h : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem tubeCells_eq_windowPins (ρ : ℝ) (T : E2 × E2) :
    Columns.tubeCells S (fun q => tb a (cls q)) (S.image Prod.fst) (cellOf ρ)
      (S.image (fun q => tb a (cls q))) (tb h) T =
      (windowPins S cls tb a h T).image (cellOf ρ) := by
  ext c
  simp only [Columns.tubeCells, Columns.cellsHit, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_inter]
  constructor
  · rintro ⟨j, hjJ, x, ⟨hxj, -⟩, rfl⟩
    have hj : j ∈ windowLines S cls tb a h T := by rw [windowLines_eq_filter]; exact hjJ
    exact ⟨x, mem_windowPins_iff.mpr ⟨j, hj, hxj⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, hj, hxj⟩ := mem_windowPins_iff.mp hx
    refine ⟨j, ?_, x, ⟨hxj, Finset.mem_image.mp (pins_subset_image_fst hxj)⟩, rfl⟩
    rw [← windowLines_eq_filter]; exact hj

end Objects
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.roundZero_eq_mul_int, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/GridCounts.lean:21-25, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem roundZero_eq_mul_int (w t : ℝ) : ∃ m : ℤ, roundZero w t = w * m := by
  unfold roundZero
  split_ifs
  · exact ⟨⌊t / w⌋, rfl⟩
  · exact ⟨⌈t / w⌉, rfl⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.roundZero_image_card_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/GridCounts.lean:56-77, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Rounded values of a short interval.** -/
theorem roundZero_image_card_le {w ℓ t₀ : ℝ} (hw : 0 < w) (hℓ : 0 ≤ ℓ) (A : Finset ℝ)
    (hA : ∀ t ∈ A, |t - t₀| ≤ ℓ) :
    ((A.image (roundZero w)).card : ℝ) ≤ 2 * (ℓ + w) / w + 1 := by
  classical
  choose m hm using fun t => roundZero_eq_mul_int w t
  have himg : A.image (roundZero w) = (A.image m).image (fun k : ℤ => w * k) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro t _
    exact hm t
  rw [himg]
  refine ((Nat.cast_le (α := ℝ)).mpr Finset.card_image_le).trans ?_
  apply int_window_card_le hw (by linarith)
  intro k hk
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
  rw [← hm t]
  have h1 := roundZero_close hw t
  have h2 := hA t ht
  calc |roundZero w t - t₀| = |(roundZero w t - t) + (t - t₀)| := by ring_nf
    _ ≤ |roundZero w t - t| + |t - t₀| := abs_add_le _ _
    _ ≤ ℓ + w := by linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.tube_cols_le_cells, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowColumns.lean:100-138, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Any pin set meets at most `11` times as many columns of width `ρ / 2` as `ρ`-cells. -/
theorem tube_cols_le_cells {ρ : ℝ} (hρ : 0 < ρ) {v : E2} (hv : ‖v‖ = 1) (U : Finset E2) :
    ((U.image (tubeCol v (ρ / 2))).card : ℝ) ≤ 11 * (U.image (cellOf ρ)).card := by
  classical
  have hsub : U.image (tubeCol v (ρ / 2)) ⊆ (U.image (cellOf ρ)).biUnion
      (fun c => (U.filter (fun x => cellOf ρ x = c)).image (tubeCol v (ρ / 2))) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_biUnion.mpr ⟨cellOf ρ x, Finset.mem_image_of_mem _ hx,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, rfl⟩)⟩
  have hgroup : ∀ c ∈ U.image (cellOf ρ),
      (((U.filter (fun x => cellOf ρ x = c)).image (tubeCol v (ρ / 2))).card : ℝ) ≤ 11 := by
    intro c hc
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hc
    have himg : (U.filter (fun x => cellOf ρ x = cellOf ρ x₀)).image (tubeCol v (ρ / 2)) =
        ((U.filter (fun x => cellOf ρ x = cellOf ρ x₀)).image (fun x => inner ℝ x v)).image
          (roundZero (ρ / 2)) := by
      rw [Finset.image_image]; rfl
    rw [himg]
    have hA : ∀ t ∈ (U.filter (fun x => cellOf ρ x = cellOf ρ x₀)).image (fun x => inner ℝ x v),
        |t - inner ℝ x₀ v| ≤ 2 * ρ := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      have hd := dist_le_of_cellOf_eq hρ (Finset.mem_filter.mp hx).2
      rw [← inner_sub_left]
      calc |inner ℝ (x - x₀) v| ≤ ‖x - x₀‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ 2 * ρ := by rw [hv, mul_one, ← dist_eq_norm]; exact hd
    have h := roundZero_image_card_le (by positivity : (0 : ℝ) < ρ / 2) (by positivity) _ hA
    have e : 2 * (2 * ρ + ρ / 2) / (ρ / 2) + 1 = 11 := by field_simp; ring
    linarith
  calc ((U.image (tubeCol v (ρ / 2))).card : ℝ)
      ≤ (((U.image (cellOf ρ)).biUnion
          (fun c => (U.filter (fun x => cellOf ρ x = c)).image (tubeCol v (ρ / 2)))).card : ℝ) :=
        by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ c ∈ U.image (cellOf ρ),
          (((U.filter (fun x => cellOf ρ x = c)).image (tubeCol v (ρ / 2))).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ U.image (cellOf ρ), (11 : ℝ) := Finset.sum_le_sum hgroup
    _ = 11 * (U.image (cellOf ρ)).card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.window_column_density_of_cells, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowColumns.lean:207-292, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
section Transfer
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Column density of a window tube from its cell density**, in the form of the `hdens`
hypothesis of `caseA_window_contradiction`. -/
theorem window_column_density_of_cells (hC : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n) (hrδ : r ≤ palScale r n a)
    (hρ : palScale r n h ≤ 1 / 2) (h108 : 108 * palScale r n a ≤ palScale r n h)
    {T : E2 × E2} {dc : ℝ} (hdc : 0 ≤ dc)
    (hcell : dc * ((((S.image (fun q => tb a (cls q))).filter (fun j => tb h j = T)).card : ℝ) *
        (Columns.tubeCells S (fun q => tb a (cls q)) (S.image Prod.fst)
          (cellOf (palScale r n h)) (S.image (fun q => tb a (cls q))) (tb h) T).card) ≤
      ∑ j ∈ (S.image (fun q => tb a (cls q))).filter (fun j => tb h j = T),
        ((Columns.cellsHit S (fun q => tb a (cls q)) (S.image Prod.fst)
          (cellOf (palScale r n h)) j).card : ℝ)) :
    dc / 1331 * (((windowPins S cls tb a h T).image
        (tubeCol (tubeAxis T) (palScale r n h / 2))).card : ℝ) *
        (windowLines S cls tb a h T).card ≤
      ((((windowPins S cls tb a h T).image (tubeCol (tubeAxis T) (palScale r n h / 2))) ×ˢ
        (windowLines S cls tb a h T)).filter (fun p : ℝ × (E2 × E2) =>
          ∃ x ∈ windowPins S cls tb a h T, windowPin S cls tb a h T p.2 x ∧
            tubeCol (tubeAxis T) (palScale r n h / 2) x = p.1)).card := by
  classical
  set ρ := palScale r n h with hρdef
  have hρpos : 0 < ρ := palScale_pos hC.fail.r_pos h
  set col := tubeCol (tubeAxis T) (ρ / 2) with hcol
  set W := windowPins S cls tb a h T with hW
  set L := windowLines S cls tb a h T with hLdef
  have hL : L = (S.image (fun q => tb a (cls q))).filter (fun j => tb h j = T) :=
    windowLines_eq_filter T
  have htc := tubeCells_eq_windowPins (S := S) (cls := cls) (tb := tb) (a := a) (h := h) ρ T
  rw [← hL, htc] at hcell
  -- the right side, line by line
  have hrow : ∀ j ∈ L, ((W.image col).filter (fun c => ∃ x ∈ W,
      windowPin S cls tb a h T j x ∧ col x = c)) =
      (pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst).image col := by
    intro j hj
    ext c
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨-, x, hxW, hxj, rfl⟩
      have hxp := (windowPin_iff hj).mp hxj
      exact ⟨x, ⟨hxp, Finset.mem_image.mp (pins_subset_image_fst hxp)⟩, rfl⟩
    · rintro ⟨x, ⟨hxp, -⟩, rfl⟩
      have hxW : x ∈ W := mem_windowPins_iff.mpr ⟨j, hj, hxp⟩
      exact ⟨⟨x, hxW, rfl⟩, x, hxW, (windowPin_iff hj).mpr hxp, rfl⟩
  have hRHS : ((((W.image col) ×ˢ L).filter (fun p : ℝ × (E2 × E2) =>
      ∃ x ∈ W, windowPin S cls tb a h T p.2 x ∧ col x = p.1)).card : ℝ) =
      ∑ j ∈ L, (((pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst).image col).card : ℝ) := by
    rw [Finset.card_filter, Finset.sum_product_right]
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    rw [← hrow j hj, Finset.card_filter]
    push_cast
    rfl
  rw [hRHS]
  -- each line: cells ≤ 121 columns
  have hlines : ∑ j ∈ L, ((Columns.cellsHit S (fun q => tb a (cls q)) (S.image Prod.fst)
      (cellOf ρ) j).card : ℝ) ≤ 121 * ∑ j ∈ L,
        (((pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst).image col).card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj => line_cells_le_cols hC ha hh hrδ hρ h108 hj)
  -- the tube: columns ≤ 11 cells
  have hT2 : ‖(tubeAxis T)‖ = 1 ∨ L = ∅ := by
    by_cases hLe : L = ∅
    · exact Or.inr hLe
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hLe
      have hjJ : j ∈ J₀ := by
        rw [hL] at hj
        exact hC.window_line_mem ha (Finset.mem_filter.mp hj).1
      have h2 := (hC.line_norms (hC.tubes_sub h (hC.tube_mem h hh j hjJ))).1
      have hjW : j ∈ windowLines S cls tb a h T := hj
      rw [tb_eq_of_mem_windowLines hjW] at h2
      exact Or.inl (tubeAxis_norm h2)
  rcases hT2 with hv | hLe
  · have hcols := tube_cols_le_cells hρpos hv W
    have hLc : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
    calc dc / 1331 * ((W.image col).card : ℝ) * L.card
        ≤ dc / 1331 * (11 * (W.image (cellOf ρ)).card) * L.card := by
          gcongr
      _ = (1 / 121) * (dc * ((L.card : ℝ) * (W.image (cellOf ρ)).card)) := by ring
      _ ≤ (1 / 121) * ∑ j ∈ L, ((Columns.cellsHit S (fun q => tb a (cls q)) (S.image Prod.fst)
            (cellOf ρ) j).card : ℝ) := by gcongr
      _ ≤ (1 / 121) * (121 * ∑ j ∈ L,
            (((pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst).image col).card : ℝ)) := by
          gcongr
      _ = _ := by ring
  · rw [hLe]; simp

end Transfer
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.dense_window_columns, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowColumns.lean:294-336, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
section Transfer
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **A dense window tube in columns**, from the premise counts and the window conditions of
`CaseALeaf`: the `hT`/`hdens` input of `caseA_window_contradiction` with
`dens = B^-(3 dn + 9 e) / 8 / 1331`. -/
theorem HighConfig.dense_window_columns
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    {h a : ℕ} (hha : h ≤ a) (han : a ≤ n) (hRsmall : palScale r n a ≤ 1 / 8)
    {ℓ ν e : ℝ} (hℓ1 : ℓ ≤ 1) (hfar : r ^ (-κ + ℓ * (1 - s)) ≤ 1 / 2) (he : 0 ≤ e)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst)
    (hsecond :
      (∑ t ∈ (S.image (fun q => tb a (cls q))).image (tb h),
        ((Columns.tubeCells S (fun q => tb a (cls q)) (S.image Prod.fst)
          (cellOf (palScale r n h)) (S.image (fun q => tb a (cls q))) (tb h) t).card : ℝ) ^ 2)
        ≤ 3 * r ^ (-(4 * ε + ν)) * (cellCount (S.image Prod.fst) (palScale r n h) : ℝ) ^ 2)
    (hWcoef : 8586240 * r ^ (-4 * ε) ≤ palBase r n ^ e)
    (hEcoef : 3 * r ^ (-(4 * ε + ν)) ≤ palBase r n ^ e)
    (hJcoef : (67080 : ℝ) ^ (2 : ℕ) * 5200 * r ^ (-(12 * ε + ε₀ + ℓ * s)) ≤ palBase r n ^ e)
    (hIcoef : 72 * r ^ (-2 * ε) ≤ palBase r n ^ e)
    (hUcoef : 4829760000000 * (palBase r n) ^ (2 : ℕ) * r ^ (-4 * ε) ≤ palBase r n ^ e)
    (hpalette : ((Finset.Icc h a).card : ℝ) ≤ palBase r n ^ e)
    {dn : ℝ}
    (hright : ∀ i : ℕ, h ≤ i → i ≤ a →
      ptProfile r n S h - s * h ≤ ptProfile r n S i - s * i)
    (hunif : ∀ t : ℕ, t ≤ n → |bushProfile r n S p₀ t - s * t| ≤ dn)
    (hhn : h ≤ n) (hrδ : r ≤ palScale r n a) (hρ : palScale r n h ≤ 1 / 2)
    (h108 : 108 * palScale r n a ≤ palScale r n h) :
    ∃ T ∈ S.image (fun q => tb h (tb a (cls q))),
      palBase r n ^ (-(3 * dn + 9 * e)) / 8 / 1331 *
          (((windowPins S cls tb a h T).image
            (tubeCol (tubeAxis T) (palScale r n h / 2))).card : ℝ) *
          (windowLines S cls tb a h T).card ≤
        ((((windowPins S cls tb a h T).image (tubeCol (tubeAxis T) (palScale r n h / 2))) ×ˢ
          (windowLines S cls tb a h T)).filter (fun p : ℝ × (E2 × E2) =>
            ∃ x ∈ windowPins S cls tb a h T, windowPin S cls tb a h T p.2 x ∧
              tubeCol (tubeAxis T) (palScale r n h / 2) x = p.1)).card := by
  obtain ⟨t, ht, hdense⟩ := H.dense_window_cells hr1 hn hs0 hs1 hε hha han hRsmall hℓ1 hfar he
    hp₀ hsecond hWcoef hEcoef hJcoef hIcoef hUcoef hpalette hright hunif
  have hB0 : 0 < palBase r n := palBase_pos H.fail.r_pos
  refine ⟨t, ?_, window_column_density_of_cells H han hhn hrδ hρ h108
    (by positivity) hdense⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_image_of_mem _ hq

end Transfer
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.exists_palBase_cutoff, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/PaletteArithmetic.lean:58-72, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section Palette
variable {r : ℝ} {n : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- For a fixed finite palette, shrinking the fine scale makes its base
larger than any prescribed constant. -/
theorem exists_palBase_cutoff {A : ℝ} (hA : 1 < A) (hn : 0 < n) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → A ≤ palBase r n := by
  refine ⟨min (1 / 4) (A ^ (-(n : ℝ))), by positivity, min_le_left _ _, ?_⟩
  intro r hr hsmall
  have hpow := Real.rpow_le_rpow_of_nonpos hr
    (hsmall.trans (min_le_right _ _))
    (show -(1 / (n : ℝ)) ≤ 0 by exact neg_nonpos.mpr (by positivity))
  have heq : (A ^ (-(n : ℝ))) ^ (-(1 / (n : ℝ))) = A := by
    rw [← Real.rpow_mul (by linarith : 0 ≤ A)]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [show -(n : ℝ) * -(1 / (n : ℝ)) = 1 by field_simp, Real.rpow_one]
  exact heq ▸ hpow

end Palette
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_multiscale_finite_tower.dyadic_weights, obligation o034, Submission/Obl/wz_multiscale_finite_tower/Dyadic.lean:5-39, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_multiscale_finite_tower
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A finite collection of positive weights contains a factor-two class carrying its average
share of the total mass over the possible dyadic classes. -/
theorem dyadic_weights {ι : Type*} [Fintype ι] {K : ℕ} (w : ι → ℝ) {a : ℝ} (ha : 0 < a)
    (hlow : ∀ i, a ≤ w i) (hupp : ∀ i, w i ≤ (2 : ℝ) ^ K * a)
    (hmass : 0 < ∑ i, w i) :
    ∃ k : ℕ, k ≤ K ∧ ∃ S : Finset ι, S.Nonempty ∧
      (∑ i, w i) / (K + 1) ≤ ∑ i ∈ S, w i ∧
      ∀ i ∈ S, (2 : ℝ) ^ k * a ≤ w i ∧ w i < (2 : ℝ) ^ (k + 1) * a := by
  classical
  have hbin : ∀ i, ∃ j : Fin (K + 1),
      (2 : ℝ) ^ (j : ℕ) * a ≤ w i ∧ w i < (2 : ℝ) ^ ((j : ℕ) + 1) * a := by
    intro i
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near
      (show 1 ≤ w i / a from (le_div_iff₀ ha).mpr (by simpa using hlow i))
      (show (1 : ℝ) < 2 by norm_num)
    have hjK : j ≤ K := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
      (hj.trans ((div_le_iff₀ ha).mpr (hupp i)))
    exact ⟨⟨j, by omega⟩, (le_div_iff₀ ha).mp hj, (div_lt_iff₀ ha).mp hj'⟩
  choose f hf using hbin
  have hK : (0 : ℝ) < K + 1 := by positivity
  have havg : Fintype.card (Fin (K + 1)) • ((∑ i, w i) / (K + 1)) ≤ ∑ i, w i := by
    simp only [Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (mul_div_cancel₀ _ hK.ne')
  obtain ⟨j, hj⟩ := Fintype.exists_le_sum_fiber_of_nsmul_le_sum f havg
  let S := Finset.univ.filter (fun i => f i = j)
  have hS : S.Nonempty := by
    by_contra he
    have he' : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    change (∑ i, w i) / (K + 1) ≤ ∑ i ∈ S, w i at hj
    rw [he', Finset.sum_empty] at hj
    exact (not_le_of_gt (div_pos hmass hK)) hj
  refine ⟨j, by omega, S, hS, hj, ?_⟩
  intro i hi
  have hfi : f i = j := (Finset.mem_filter.mp hi).2
  simpa only [hfi] using hf i

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_multiscale_finite_tower


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.second_moment_of_weak_quadratic, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/StripSecondMoment.lean:11-79, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open scoped BigOperators
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Dyadic selection on squared integer weights upgrades a weak quadratic
bound to a second moment, with a logarithmic loss. -/
theorem second_moment_of_weak_quadratic {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (w : ι → ℕ) (K : ℕ) (B : ℝ)
    (hw : ∀ i ∈ J, (w i : ℝ) ≤ (2 : ℝ) ^ K)
    (hweak : ∀ a : ℝ, 0 < a → ∀ S : Finset ι, S ⊆ J →
      (∀ i ∈ S, a ≤ w i) → a ^ 2 * S.card ≤ B) :
    ∑ i ∈ J, (w i : ℝ) ^ 2 ≤ 2 * (2 * K + 1) * B := by
  classical
  have hB : 0 ≤ B := by
    simpa using hweak 1 (by norm_num) ∅ (Finset.empty_subset _) (by simp)
  let J' := J.filter fun i => 0 < w i
  have hsum : (∑ i : J', (w i : ℝ) ^ 2) = ∑ i ∈ J, (w i : ℝ) ^ 2 := by
    rw [Finset.sum_coe_sort J' (fun i => (w i : ℝ) ^ 2)]
    dsimp only [J']
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs with h
    · rfl
    · simp only [Nat.not_lt, Nat.le_zero] at h
      simp [h]
  have hnonneg : 0 ≤ ∑ i ∈ J, (w i : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (w i : ℝ)
  by_cases hzero : (∑ i ∈ J, (w i : ℝ) ^ 2) = 0
  · rw [hzero]
    positivity
  have hmass : 0 < ∑ i : J', (w i : ℝ) ^ 2 := by
    rw [hsum]
    exact lt_of_le_of_ne hnonneg (Ne.symm hzero)
  obtain ⟨k, hk, S, hSne, hmassS, hS⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_multiscale_finite_tower.dyadic_weights
      (K := 2 * K) (fun i : J' => (w i : ℝ) ^ 2) (a := 1) (by norm_num)
      (fun i => by
        have hi : (1 : ℝ) ≤ w i := by
          exact_mod_cast (Finset.mem_filter.mp i.property).2
        nlinarith)
      (fun i => by
        have hh := pow_le_pow_left₀ (Nat.cast_nonneg (w i))
          (hw i (Finset.mem_filter.mp i.property).1) 2
        simpa only [mul_one, pow_mul, Nat.mul_comm 2 K] using hh) hmass
  let T : Finset ι := S.image Subtype.val
  have hTJ : T ⊆ J := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp j.property).1
  have hcard : T.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hroot : (Real.sqrt ((2 : ℝ) ^ k)) ^ 2 = (2 : ℝ) ^ k :=
    Real.sq_sqrt (by positivity)
  have hlower : ∀ i ∈ T, Real.sqrt ((2 : ℝ) ^ k) ≤ w i := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hh := (hS j hj).1
    have hj0 : (0 : ℝ) ≤ w j := Nat.cast_nonneg _
    nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ k)]
  have hweakT := hweak (Real.sqrt ((2 : ℝ) ^ k))
    (Real.sqrt_pos.mpr (by positivity)) T hTJ hlower
  rw [hroot] at hweakT
  have hupper : (∑ i ∈ S, (w i : ℝ) ^ 2) ≤ 2 * B := by
    calc
      (∑ i ∈ S, (w i : ℝ) ^ 2) ≤ ∑ _i ∈ S, (2 : ℝ) ^ (k + 1) :=
        Finset.sum_le_sum fun i hi => by simpa only [mul_one] using (hS i hi).2.le
      _ = 2 * ((2 : ℝ) ^ k * T.card) := by simp [hcard, pow_succ]; ring
      _ ≤ 2 * B := mul_le_mul_of_nonneg_left hweakT (by norm_num)
  rw [hsum] at hmassS
  have hden : (0 : ℝ) < (2 * K : ℕ) + 1 := by positivity
  have hh := (div_le_iff₀ hden).mp (hmassS.trans hupper)
  push_cast at hh
  nlinarith only [hh]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.frame_rot_norm, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/WideStripPacking.lean:59-63, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0675 High/WideStripPacking.lean; accepted maximality imported.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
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

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.frame_rot_orthogonal, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/WideStripPacking.lean:65-68, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0675 High/WideStripPacking.lean; accepted maximality imported.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

private lemma frame_rot_orthogonal (e : E2) : inner ℝ e (rot e) = 0 := by
  rw [inner_coords]
  simp only [rot_zero, rot_one]
  ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.close_orthogonal_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/WideStripPacking.lean:70-78, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0675 High/WideStripPacking.lean; accepted maximality imported.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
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

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.unoriented_angle_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/WideStripPacking.lean:80-85, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0675 High/WideStripPacking.lean; accepted maximality imported.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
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

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.close_offset_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/WideStripPacking.lean:87-99, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0675 High/WideStripPacking.lean; accepted maximality imported.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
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

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.unoriented_offset_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/WideStripPacking.lean:101-106, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0675 High/WideStripPacking.lean; accepted maximality imported.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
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

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.norm_le_eight_of_norm_le_four, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/Geometry.lean:68-70, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma norm_le_eight_of_norm_le_four {x y : E2} (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) : ‖x - y‖ ≤ 8 := by
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ 8 := by linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.strip_neighbor_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/WideStripPacking.lean:108-156, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0675 High/WideStripPacking.lean; accepted maximality imported.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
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

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.strip_coarse_subfamily, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/WideStripPacking.lean:158-186, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0675 High/WideStripPacking.lean; accepted maximality imported.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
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
  obtain ⟨F, hFJ, hFsep, hmax⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.exists_maximal_pairwise J (StripSep w)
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

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.ax0, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/StripCount.lean:14-15, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The first coordinate axis. -/
noncomputable def ax0 : E2 := !₂[1, 0]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.ax1, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/StripCount.lean:16-17, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The second coordinate axis. -/
noncomputable def ax1 : E2 := !₂[0, 1]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs

end WZAdaptation
