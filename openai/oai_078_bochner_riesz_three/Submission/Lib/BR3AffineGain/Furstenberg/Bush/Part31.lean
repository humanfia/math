-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part31.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part30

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
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.column_height_card_of_error, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/ColumnCount.lean:15-68, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from workspace o157, branch x0572 (commit 9dec67f), TubeCoordinates/ColumnCount.lean;
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_square_frostman_graph_projection
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- If every point in one coarse column is incident to many nearly parallel
fine lines, that column has few distinct transverse grid heights. -/
theorem column_height_card_of_error (P L : Finset (ℝ × ℝ)) {r Δ c M : ℝ}
    (hr : 0 < r) (hΔ : 0 < Δ)
    (herror : ∀ p ∈ P, ∀ l ∈ L, |p.2 - height l p.1| ≤ r →
      |p.2 / Δ - height (rescale Δ l) c| ≤ 2 * (r / Δ))
    (hdegree : ∀ p ∈ P,
      M ≤ ((L.filter (fun l => |p.2 - height l p.1| ≤ r)).card : ℝ)) :
    M * ((P.image (fun p => rounded (r / Δ) (p.2 / Δ))).card : ℝ) ≤ 8 * (L.card : ℝ) := by
  classical
  let h := r / Δ
  have hh : 0 < h := div_pos hr hΔ
  let A := P.image (fun p => rounded h (p.2 / Δ))
  let R (a : ℝ) (l : ℝ × ℝ) : Prop :=
    ∃ p ∈ P, rounded h (p.2 / Δ) = a ∧ |p.2 - height l p.1| ≤ r
  have hrow (a : ℝ) (ha : a ∈ A) : M ≤ ((L.filter (R a)).card : ℝ) := by
    obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp ha
    apply (hdegree p hp).trans
    exact_mod_cast Finset.card_le_card (show L.filter (fun l => |p.2 - height l p.1| ≤ r) ⊆
      L.filter (R a) from fun l hl => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hl).1, p, hp, hpa, (Finset.mem_filter.mp hl).2⟩)
  have hcol (l : ℝ × ℝ) (hl : l ∈ L) : ((A.filter (fun a => R a l)).card : ℝ) ≤ 8 := by
    have hsep : ∀ a ∈ A.filter (fun a => R a l), ∀ b ∈ A.filter (fun a => R a l),
        a ≠ b → h ≤ dist a b := by
      intro a ha b hb hab
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
      exact rounded_separated hh hab
    have hball (a : ℝ) (ha : a ∈ A.filter (fun a => R a l)) :
        dist a (height (rescale Δ l) c) ≤ 3 * h := by
      obtain ⟨p, hp, rfl, hinc⟩ := (Finset.mem_filter.mp ha).2
      have hn := herror p hp l hl hinc
      have he := rounded_error hh (p.2 / Δ)
      have he' : dist (rounded h (p.2 / Δ)) (p.2 / Δ) ≤ h := by
        rw [dist_comm, Real.dist_eq, abs_of_nonneg he.1]
        exact he.2.le
      have hn' : dist (p.2 / Δ) (height (rescale Δ l) c) ≤ 2 * h := by
        simpa only [Real.dist_eq] using hn
      exact (dist_triangle _ _ _).trans (by linarith)
    have hc := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.real_separated_ball_card hh (by positivity : 0 ≤ 3 * h)
      (A.filter (fun a => R a l)) hsep hball
    apply (mul_le_mul_iff_left₀ hh).mp
    convert hc using 1 <;> ring
  have hdouble : (∑ a ∈ A, ((L.filter (R a)).card : ℝ)) =
      ∑ l ∈ L, ((A.filter (fun a => R a l)).card : ℝ) := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  calc
    M * (A.card : ℝ) = ∑ _a ∈ A, M := by simp [mul_comm]
    _ ≤ ∑ a ∈ A, ((L.filter (R a)).card : ℝ) := Finset.sum_le_sum hrow
    _ = ∑ l ∈ L, ((A.filter (fun a => R a l)).card : ℝ) := hdouble
    _ ≤ ∑ _l ∈ L, (8 : ℝ) := Finset.sum_le_sum hcol
    _ = 8 * (L.card : ℝ) := by simp [mul_comm]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.height_at_column, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/Basic.lean:66-81, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from workspace o157, branch x0572 (commit 9dec67f), TubeCoordinates/Basic.lean;
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Replacing the horizontal position of an incident point by its column center
costs the product of the slope bound and the column width. -/
lemma height_at_column {l : ℝ × ℝ} {x y c r Δ A : ℝ}
    (hinc : |y - height l x| ≤ r) (hcolumn : |x - c| ≤ Δ)
    (hslope : |l.1| ≤ A) :
    |y - height l c| ≤ r + A * Δ := by
  have hΔ : 0 ≤ Δ := (abs_nonneg _).trans hcolumn
  calc
    |y - height l c| = |(y - height l x) + l.1 * (x - c)| := by
      congr 1
      unfold height
      ring
    _ ≤ |y - height l x| + |l.1 * (x - c)| := abs_add_le _ _
    _ = |y - height l x| + |l.1| * |x - c| := by rw [abs_mul]
    _ ≤ r + A * Δ := add_le_add hinc
      (mul_le_mul hslope hcolumn (abs_nonneg _) ((abs_nonneg _).trans hslope))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.height_rescale, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/Basic.lean:86-89, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from workspace o157, branch x0572 (commit 9dec67f), TubeCoordinates/Basic.lean;
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma height_rescale (Δ : ℝ) (l : ℝ × ℝ) (x : ℝ) :
    height (rescale Δ l) x = height l x / Δ := by
  unfold height rescale
  ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.rescaled_column_incidence_of_width, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/Basic.lean:100-109, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from workspace o157, branch x0572 (commit 9dec67f), TubeCoordinates/Basic.lean;
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The column width may be chosen independently of the transverse scale.
The product of width and slope bound controls the freezing error. -/
lemma rescaled_column_incidence_of_width {l : ℝ × ℝ} {x y c r Δ w : ℝ}
    (hΔ : 0 < Δ) (hscale : Δ * w ≤ r) (hinc : |y - height l x| ≤ r)
    (hcolumn : |x - c| ≤ w) (hslope : |l.1| ≤ Δ) :
    |y / Δ - height (rescale Δ l) c| ≤ 2 * (r / Δ) := by
  rw [height_rescale, ← sub_div, abs_div, abs_of_pos hΔ]
  have hb : |y - height l c| ≤ 2 * r :=
    (height_at_column hinc hcolumn hslope).trans (by linarith)
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hb hΔ.le

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.column_height_card_at_width, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/ColumnCount.lean:70-80, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from workspace o157, branch x0572 (commit 9dec67f), TubeCoordinates/ColumnCount.lean;
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_square_frostman_graph_projection
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Cardinality bound with independently chosen column width. -/
theorem column_height_card_at_width (P L : Finset (ℝ × ℝ)) {r Δ w c M : ℝ}
    (hr : 0 < r) (hΔ : 0 < Δ) (hscale : Δ * w ≤ r)
    (hcolumn : ∀ p ∈ P, |p.1 - c| ≤ w)
    (hslope : ∀ l ∈ L, |l.1| ≤ Δ)
    (hdegree : ∀ p ∈ P,
      M ≤ ((L.filter (fun l => |p.2 - height l p.1| ≤ r)).card : ℝ)) :
    M * ((P.image (fun p => rounded (r / Δ) (p.2 / Δ))).card : ℝ) ≤ 8 * (L.card : ℝ) := by
  refine column_height_card_of_error P L (c := c) hr hΔ ?_ hdegree
  intro p hp l hl hi
  exact rescaled_column_incidence_of_width hΔ hscale hi (hcolumn p hp) (hslope l hl)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.column_codes_card, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/ColumnCodes.lean:101-185, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Codes per column.** -/
theorem column_codes_card {v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hv : ‖v‖ = 1) {cT aT ι Δs w M : ℝ} (hι : 0 < ι)
    (hΔs : 0 < Δs) (hw : 0 < w) (hM : 0 < M) (hscale : 4 * Δs * w ≤ 2 * ι)
    (J : Finset (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane)) (U : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (pin : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Prop)
    (hJ : ∀ j ∈ J, 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)| ∧ |(lineChart v j).1| ≤ Δs)
    (hpin : ∀ j ∈ J, ∀ x ∈ U, pin j x → |inner ℝ (x - j.1) j.2| ≤ ι)
    (hdeg : ∀ x ∈ U, M ≤ ((J.filter (fun j => pin j x)).card : ℝ))
    (hinjL : Set.InjOn (lineChart v) ↑J) (y : ℝ) :
    M * (((U.filter (fun x => tubeCol v w x = y)).image
      (tubeCode v cT aT (4 * Δs) (ι / (2 * Δs)) w)).card : ℝ) ≤ 8 * J.card := by
  set V := U.filter (fun x => tubeCol v w x = y) with hV
  set P := V.image (pointChart v) with hP
  set L := J.image (lineChart v) with hL
  have hLcard : L.card = J.card := Finset.card_image_of_injOn hinjL
  have h4Δ : 0 < 4 * Δs := by positivity
  have hcount := column_height_card_at_width P L (r := 2 * ι) (Δ := 4 * Δs) (w := w) (c := y)
    (M := M) (by positivity) h4Δ hscale
    (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      have hxcol := (Finset.mem_filter.mp hx).2
      have := tubeCol_close v hw x
      rw [hxcol] at this
      rw [abs_sub_comm]; exact this)
    (by
      intro l hl
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
      have := (hJ j hj).2
      linarith [abs_nonneg ((lineChart v j).1)])
    (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      have hxU := (Finset.mem_filter.mp hx).1
      have hsub : (J.filter (fun j => pin j x)).image (lineChart v) ⊆
          L.filter (fun l => |(pointChart v x).2 - height l (pointChart v x).1| ≤ 2 * ι) := by
        intro l hl
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨hjJ, hpj⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hjJ, ?_⟩
        have hinc := chart_incidence (p := j.1) (e := j.2) (q := x) hv
          (by norm_num : (0 : ℝ) < 1 / 2) (hJ j hjJ).1 (hpin j hjJ x hxU hpj)
        have hpair : (j.1, j.2) = j := rfl
        rw [hpair] at hinc
        have e : ι / (1 / 2) = 2 * ι := by ring
        rwa [e] at hinc
      have hinj2 : Set.InjOn (lineChart v) ↑(J.filter (fun j => pin j x)) :=
        hinjL.mono (fun j hj => (Finset.mem_filter.mp hj).1)
      calc M ≤ ((J.filter (fun j => pin j x)).card : ℝ) := hdeg x hxU
        _ = (((J.filter (fun j => pin j x)).image (lineChart v)).card : ℝ) := by
            rw [Finset.card_image_of_injOn hinj2]
        _ ≤ _ := by exact_mod_cast Finset.card_le_card hsub)
  -- the codes of the column are a translate of its rounded heights
  have hcodes : V.image (tubeCode v cT aT (4 * Δs) (ι / (2 * Δs)) w) =
      (P.image (fun p => rounded (2 * ι / (4 * Δs)) (p.2 / (4 * Δs)))).image
        (fun z => z - (aT + cT * y) / (4 * Δs)) := by
    ext c
    simp only [Finset.mem_image, hP]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxcol := (Finset.mem_filter.mp hx).2
      refine ⟨rounded (2 * ι / (4 * Δs)) ((pointChart v x).2 / (4 * Δs)),
        ⟨pointChart v x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      unfold tubeCode
      rw [hxcol]
      have e : ι / (2 * Δs) = 2 * ι / (4 * Δs) := by field_simp; ring
      rw [e]
    · rintro ⟨z, ⟨p, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      have hxcol := (Finset.mem_filter.mp hx).2
      refine ⟨x, hx, ?_⟩
      unfold tubeCode
      rw [hxcol]
      have e : ι / (2 * Δs) = 2 * ι / (4 * Δs) := by field_simp; ring
      rw [e]
  rw [hcodes]
  have hle : (((P.image (fun p => rounded (2 * ι / (4 * Δs)) (p.2 / (4 * Δs)))).image
      (fun z => z - (aT + cT * y) / (4 * Δs))).card : ℝ) ≤
      ((P.image (fun p => rounded (2 * ι / (4 * Δs)) (p.2 / (4 * Δs)))).card : ℝ) := by
    exact_mod_cast Finset.card_image_le
  have e2 : 2 * ι / (4 * Δs) = 2 * ι / (4 * Δs) := rfl
  calc M * (((P.image (fun p => rounded (2 * ι / (4 * Δs)) (p.2 / (4 * Δs)))).image
        (fun z => z - (aT + cT * y) / (4 * Δs))).card : ℝ)
      ≤ M * ((P.image (fun p => rounded (2 * ι / (4 * Δs)) (p.2 / (4 * Δs)))).card : ℝ) :=
        mul_le_mul_of_nonneg_left hle hM.le
    _ ≤ 8 * L.card := hcount
    _ = 8 * J.card := by rw [hLcard]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.tubeCode_close, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/ColumnCodes.lean:92-99, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem tubeCode_close (v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) {cT aT lam μ w : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (x : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) :
    |tubeCode v cT aT lam μ w x - ((pointChart v x).2 - (aT + cT * tubeCol v w x)) / lam| ≤ μ := by
  have h := rounded_error hμ ((pointChart v x).2 / lam)
  have e : tubeCode v cT aT lam μ w x - ((pointChart v x).2 - (aT + cT * tubeCol v w x)) / lam =
      rounded μ ((pointChart v x).2 / lam) - (pointChart v x).2 / lam := by
    unfold tubeCode; field_simp; ring
  rw [e, abs_le]; constructor <;> linarith [h.1, h.2]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.coarse_tube_rounded_false, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/ColumnCodes.lean:200-274, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Case A for one coarse tube, with rounded columns and codes.**  Only pin degrees `M` are
needed for the code count: each column carries at most `F = 8 #J / M` codes, and
`F² ≤ K₀ #J` becomes `64 #J ≤ K₀ M²`. -/
theorem coarse_tube_rounded_false {e b β : ℝ} (he : 0 < e) (hb : 0 < b) (hβ : 0 < β) :
    ∃ ζ δ₀ : ℝ, 0 < ζ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
    ∀ (v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (cT aT r ι Δs w M q d K₀ : ℝ), ‖v‖ = 1 → 0 < r → 0 < ι → 0 < Δs → 0 < w →
      0 < M → 0 < q → q ≤ 1 → 0 < d → d ≤ 1 → 1 ≤ K₀ → 4 * Δs * w ≤ 2 * ι →
      tubeTol ι Δs w ≤ δ₀ →
      ∀ (J : Finset (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane)) (U : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (pin : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Prop),
      J.Nonempty → U.Nonempty →
      (8 * (J.card : ℝ) / M ≤ (tubeTol ι Δs w) ^ (-(1 - e))) →
      (4 * tubeKD K₀ q b β d
          (⌈(18 * tubeTol ι Δs w / (q * (r / (10 * (4 * Δs)))) + 2) ^ 2⌉₊ : ℝ) *
          (2 * (1 + 8 / q) ^ 2) ^ β) * 2 ^ (1 + b) ≤ (tubeTol ι Δs w) ^ (-ζ) →
      4 ≤ (tubeTol ι Δs w) ^ (-(ζ / 2)) →
      (∀ j ∈ J, ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 ∧ 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)| ∧
        |(lineChart v j).1| ≤ Δs) →
      (∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → StripSep r j j') →
      (∀ j ∈ J, ∀ x ∈ U, pin j x → |inner ℝ (x - j.1) j.2| ≤ ι) →
      (∀ x ∈ U, ‖x‖ ≤ 4) →
      (∀ x ∈ U, M ≤ ((J.filter (fun j => pin j x)).card : ℝ)) →
      (∀ j ∈ J, ∀ y ∈ U.image (tubeCol v w),
        |lineHeight (tubeLine v cT aT (4 * Δs) j) y| ≤ 7 / 2) →
      d * ((U.image (tubeCol v w)).card : ℝ) * J.card ≤
        ((((U.image (tubeCol v w)) ×ˢ J).filter
          (fun p : ℝ × (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) => ∃ x ∈ U, pin p.2 x ∧ tubeCol v w x = p.1)).card : ℝ) →
      (∀ y ∈ U.image (tubeCol v w), (((U.image (tubeCol v w)).filter
        (fun y' => |y - y'| < q)).card : ℝ) ≤ d ^ 2 / 16 * (U.image (tubeCol v w)).card) →
      (∀ z ρ : ℝ, tubeTol ι Δs w ≤ ρ →
        (((U.image (tubeCol v w)).filter (fun y => |y - z| ≤ ρ)).card : ℝ) ≤
          K₀ * ρ ^ β * (U.image (tubeCol v w)).card) →
      (∀ c a ρ : ℝ, tubeTol ι Δs w ≤ ρ →
        ((J.filter (fun j => |(tubeLine v cT aT (4 * Δs) j).1 - c| ≤ ρ ∧
          |(tubeLine v cT aT (4 * Δs) j).2 - a| ≤ ρ)).card : ℝ) ≤ K₀ * ρ ^ (1 + b) * J.card) →
      64 * (J.card : ℝ) ≤ K₀ * M ^ 2 → False := by
  obtain ⟨ζ, δ₀, hζ, hδ₀, hδ₀2, hfalse⟩ := coarse_tube_false he hb hβ
  refine ⟨ζ, δ₀, hζ, hδ₀, hδ₀2, ?_⟩
  intro v cT aT r ι Δs w M q d K₀ hv hr hι hΔs hw hM hq hq1 hd hd1 hK₀ hscale hδδ₀ J U pin
    hJne hUne hFe hloss h4 hJ hJsep hpin hU4 hdeg hheight hdens hspread hIfr hLfr hquad
  have hlam : 0 < 4 * Δs := by positivity
  have hμ : 0 < ι / (2 * Δs) := by positivity
  have hδpos : 0 < tubeTol ι Δs w := by unfold tubeTol; positivity
  have htol : (2 * ι + Δs * w) / (4 * Δs) + ι / (2 * Δs) = tubeTol ι Δs w := rfl
  -- injectivity of the chart on `J`
  have hinjL : Set.InjOn (lineChart v) ↑J := by
    intro j hj j' hj' heq
    by_contra hne
    obtain ⟨he1, -, hn1, -⟩ := hJ j hj
    obtain ⟨he2, hp2, hn2, -⟩ := hJ j' hj'
    have h := lineChart_separated hv he1 he2 hp2 hn1 hn2 (hJsep j hj j' hj' hne)
    rw [heq, dist_self] at h
    linarith
  -- the code bound
  set F := 8 * (J.card : ℝ) / M with hFdef
  have hJpos : (0 : ℝ) < J.card := by exact_mod_cast hJne.card_pos
  have hF1 : 1 ≤ F := by
    obtain ⟨x, hx⟩ := hUne
    have hMJ : M ≤ J.card := (hdeg x hx).trans (by exact_mod_cast Finset.card_filter_le _ _)
    rw [hFdef, le_div_iff₀ hM]; linarith
  have hYc : ∀ y ∈ U.image (tubeCol v w), ((((U.filter (fun x => tubeCol v w x = y)).image
      (tubeCode v cT aT (4 * Δs) (ι / (2 * Δs)) w)).card : ℝ)) ≤ F := by
    intro y _
    have h := column_codes_card hv (cT := cT) (aT := aT) hι hΔs hw hM hscale J U pin
      (fun j hj => ⟨(hJ j hj).2.2.1, (hJ j hj).2.2.2⟩) hpin hdeg hinjL y
    rw [hFdef, le_div_iff₀ hM]
    linarith
  have hquadF : F ^ 2 ≤ K₀ * J.card := by
    rw [hFdef, div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  rw [← htol] at hδδ₀ hFe hloss h4 hIfr hLfr
  exact hfalse v cT aT (4 * Δs) r ι w Δs (ι / (2 * Δs)) q d F K₀ hv hlam hr hι.le hw.le hμ.le hq
    hq1 hd hd1 hK₀ hF1 (by rw [htol]; exact hδpos) hδδ₀ hFe hloss h4 J U pin (tubeCol v w)
    (tubeCode v cT aT (4 * Δs) (ι / (2 * Δs)) w) hJne hUne hJ hJsep hpin
    (fun x hx => ⟨tubeCol_close v hw x, abs_tubeCol_le hv hw (hU4 x hx)⟩)
    (fun x _ => tubeCode_close v hlam hμ x) hheight hYc hdens hspread hIfr hLfr hquadF

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.heavy_density, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/HeavyColumns.lean:115-123, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open scoped BigOperators
section Heavy
variable {β' : Type*}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem heavy_density (I : Finset ℝ) (J : Finset β') (R : ℝ → β' → Prop) {d : ℝ} (hd : 0 < d) :
    d / 2 * ((heavyCols I J R d).card : ℝ) * J.card ≤
      (((((heavyCols I J R d) ×ˢ J).filter (fun p => R p.1 p.2))).card : ℝ) := by
  rw [card_filter_product_eq_sum]
  calc d / 2 * ((heavyCols I J R d).card : ℝ) * J.card
      = ∑ _y ∈ heavyCols I J R d, d / 2 * (J.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ y ∈ heavyCols I J R d, ((J.filter (fun j => R y j)).card : ℝ) :=
        Finset.sum_le_sum (fun y hy => (Finset.mem_filter.mp hy).2)

end Heavy
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.heavy_window_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/HeavyColumns.lean:56-93, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open scoped BigOperators
section Heavy
variable {β' : Type*}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem heavy_window_le (I : Finset ℝ) (J : Finset β') (R : ℝ → β' → Prop) {d A β κ ρ₀ : ℝ}
    (hd : 0 < d) (hJ : J.Nonempty)
    (hclass : ∀ j ∈ J, ∀ z ρ : ℝ, ρ₀ ≤ ρ →
      ((I.filter (fun y => R y j ∧ |y - z| ≤ ρ)).card : ℝ) ≤ A * ρ ^ β * κ)
    (z ρ : ℝ) (hρ : ρ₀ ≤ ρ) :
    (((heavyCols I J R d).filter (fun y => |y - z| ≤ ρ)).card : ℝ) ≤ 2 / d * (A * ρ ^ β * κ) := by
  set Hz := (heavyCols I J R d).filter (fun y => |y - z| ≤ ρ) with hHz
  have hJpos : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  -- double count pairs (heavy column in the window, class meeting it)
  have hlow : (Hz.card : ℝ) * (d / 2 * J.card) ≤
      ∑ y ∈ Hz, ((J.filter (fun j => R y j)).card : ℝ) := by
    calc (Hz.card : ℝ) * (d / 2 * J.card) = ∑ _y ∈ Hz, d / 2 * (J.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun y hy => by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
          exact this)
  have hswap : ∑ y ∈ Hz, ((J.filter (fun j => R y j)).card : ℝ) =
      ∑ j ∈ J, ((Hz.filter (fun y => R y j)).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  have hup : ∑ j ∈ J, ((Hz.filter (fun y => R y j)).card : ℝ) ≤ J.card * (A * ρ ^ β * κ) := by
    calc ∑ j ∈ J, ((Hz.filter (fun y => R y j)).card : ℝ)
        ≤ ∑ _j ∈ J, A * ρ ^ β * κ := Finset.sum_le_sum (fun j hj => by
          refine le_trans ?_ (hclass j hj z ρ hρ)
          apply Nat.cast_le.mpr
          apply Finset.card_le_card
          intro y hy
          obtain ⟨hyH, hRy⟩ := Finset.mem_filter.mp hy
          obtain ⟨hyH', hyz⟩ := Finset.mem_filter.mp hyH
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyH').1, hRy, hyz⟩)
      _ = J.card * (A * ρ ^ β * κ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hchain : (Hz.card : ℝ) * (d / 2 * J.card) ≤ J.card * (A * ρ ^ β * κ) :=
    hlow.trans (hswap ▸ hup)
  have hd2 : 0 < d / 2 * (J.card : ℝ) := by positivity
  rw [show (2 / d * (A * ρ ^ β * κ)) = (J.card * (A * ρ ^ β * κ)) / (d / 2 * J.card) by
    field_simp]
  rw [le_div_iff₀ hd2]
  exact hchain

end Heavy
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.heavy_frostman, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/HeavyColumns.lean:95-113, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open scoped BigOperators
section Heavy
variable {β' : Type*}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem heavy_frostman (I : Finset ℝ) (J : Finset β') (R : ℝ → β' → Prop) {d A β κ ρ₀ : ℝ}
    (hd : 0 < d) (hJ : J.Nonempty) (hA : 0 ≤ A) (hκ0 : 0 ≤ κ) (hκ : κ ≤ I.card)
    (hdens : d * (I.card : ℝ) * J.card ≤ ((((I ×ˢ J).filter (fun p => R p.1 p.2))).card : ℝ))
    (hclass : ∀ j ∈ J, ∀ z ρ : ℝ, ρ₀ ≤ ρ →
      ((I.filter (fun y => R y j ∧ |y - z| ≤ ρ)).card : ℝ) ≤ A * ρ ^ β * κ)
    (z ρ : ℝ) (hρ : ρ₀ ≤ ρ) (hρ0 : 0 ≤ ρ) :
    (((heavyCols I J R d).filter (fun y => |y - z| ≤ ρ)).card : ℝ) ≤
      4 / d ^ 2 * A * ρ ^ β * (heavyCols I J R d).card := by
  have h1 := heavy_window_le I J R hd hJ hclass z ρ hρ
  have h2 := card_heavy_ge I J R hJ hdens
  have hIH : (I.card : ℝ) ≤ 2 / d * (heavyCols I J R d).card := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]; linarith
  have hpow : 0 ≤ ρ ^ β := Real.rpow_nonneg hρ0 _
  calc (((heavyCols I J R d).filter (fun y => |y - z| ≤ ρ)).card : ℝ)
      ≤ 2 / d * (A * ρ ^ β * κ) := h1
    _ ≤ 2 / d * (A * ρ ^ β * (2 / d * (heavyCols I J R d).card)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (hκ.trans hIH) (mul_nonneg hA hpow)
    _ = 4 / d ^ 2 * A * ρ ^ β * (heavyCols I J R d).card := by ring

end Heavy
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.tubeTol_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/TubeTwoEnds.lean:232-237, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem tubeTol_le {ι Δs w : ℝ} (hΔs : 0 < Δs) (hwι : 4 * Δs * w ≤ 2 * ι) :
    tubeTol ι Δs w ≤ 9 / 8 * ι / Δs := by
  unfold tubeTol
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hΔs]
  have := mul_le_mul_of_nonneg_left hwι (le_of_lt (mul_pos hΔs hΔs))
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.tube_two_ends_false, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/TubeTwoEnds.lean:239-386, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Case A in one coarse tube, from two-ended classes.** -/
theorem tube_two_ends_false {e b β : ℝ} (he : 0 < e) (hb : 0 < b) (hβ : 0 < β) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
    ∀ (v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (cT aT r ι Δs w M d K₀ A : ℝ), ‖v‖ = 1 → 0 < r → 0 < ι → 0 < Δs → 0 < w →
      0 < M → 1 ≤ K₀ → 0 ≤ A → 4 * Δs * w ≤ 2 * ι → ι ≤ K₀ * r →
      tubeTol ι Δs w ≤ δ₀ →
      K₀ ≤ (tubeTol ι Δs w) ^ (-η) → A ≤ (tubeTol ι Δs w) ^ (-η) →
      (tubeTol ι Δs w) ^ η ≤ d → d ≤ 1 →
      ∀ (J : Finset (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane)) (U : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (pin : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Prop),
      J.Nonempty → U.Nonempty →
      (8 * (J.card : ℝ) / M ≤ (tubeTol ι Δs w) ^ (-(1 - e))) →
      (∀ j ∈ J, ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 ∧ 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)| ∧
        |(lineChart v j).1| ≤ Δs) →
      (∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → StripSep r j j') →
      (∀ j ∈ J, ∀ x ∈ U, pin j x → |inner ℝ (x - j.1) j.2| ≤ ι) →
      (∀ x ∈ U, ‖x‖ ≤ 4) →
      (∀ x ∈ U, M ≤ ((J.filter (fun j => pin j x)).card : ℝ)) →
      (∀ j ∈ J, ∀ y ∈ U.image (tubeCol v w),
        |lineHeight (tubeLine v cT aT (4 * Δs) j) y| ≤ 7 / 2) →
      d * ((U.image (tubeCol v w)).card : ℝ) * J.card ≤
        ((((U.image (tubeCol v w)) ×ˢ J).filter
          (fun p : ℝ × (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) => ∃ x ∈ U, pin p.2 x ∧ tubeCol v w x = p.1)).card : ℝ) →
      (∀ j ∈ J, ∀ z ρ : ℝ, tubeTol ι Δs w ≤ ρ →
        (((U.image (tubeCol v w)).filter (fun y => (∃ x ∈ U, pin j x ∧ tubeCol v w x = y) ∧
          |y - z| ≤ ρ)).card : ℝ) ≤
          A * ρ ^ β * (((U.image (tubeCol v w)).filter
            (fun y => ∃ x ∈ U, pin j x ∧ tubeCol v w x = y)).card : ℝ)) →
      (∀ c a ρ : ℝ, tubeTol ι Δs w ≤ ρ →
        ((J.filter (fun j => |(tubeLine v cT aT (4 * Δs) j).1 - c| ≤ ρ ∧
          |(tubeLine v cT aT (4 * Δs) j).2 - a| ≤ ρ)).card : ℝ) ≤ K₀ * ρ ^ (1 + b) * J.card) →
      64 * (J.card : ℝ) ≤ K₀ * M ^ 2 → False := by
  obtain ⟨ζ, δ₀', hζ, hδ₀', hδ₀'2, hmain⟩ := coarse_tube_rounded_false he hb hβ
  obtain ⟨η, δ₁, hη, hδ₁, hδ₁2, hθ, hnum⟩ := caseA_numerics hb hβ hζ
  refine ⟨η, min δ₀' δ₁, hη, lt_min hδ₀' hδ₁, (min_le_left _ _).trans hδ₀'2, ?_⟩
  intro v cT aT r ι Δs w M d K₀ A hv hr hι hΔs hw hM hK₀ hA0 hwι hιr hδ hK₀δ hAδ hdδ hd1
    J U pin hJ hU hF hJnorm hsep hpin hU4 hdeg hheight hdens htwo hline hquad
  have hδpos : 0 < tubeTol ι Δs w := tubeTol_pos hι hΔs hw
  obtain ⟨hN, h4, hspread, hδq, hq1⟩ := hnum (tubeTol ι Δs w) K₀ A d ι r Δs hδpos
    (hδ.trans (min_le_right _ _)) hK₀ hK₀δ hA0 hAδ hdδ hr hιr hΔs (tubeTol_le hΔs hwι)
  set δ := tubeTol ι Δs w with hδdef
  set q := δ ^ (6 * η / β) with hqdef
  have hq0 : 0 < q := Real.rpow_pos_of_pos hδpos _
  have hd0 : 0 < d := lt_of_lt_of_le (Real.rpow_pos_of_pos hδpos _) hdδ
  set I := U.image (tubeCol v w) with hI
  set R : ℝ → Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Prop := fun y j => ∃ x ∈ U, pin j x ∧ tubeCol v w x = y with hR
  set H := heavyCols I J R d with hH
  set U' := U.filter (fun x => tubeCol v w x ∈ H) with hU'
  have hHI : H ⊆ I := Finset.filter_subset _ _
  have hU'img : U'.image (tubeCol v w) = H := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp (hHI hy)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxy ▸ hy⟩, hxy⟩
  have hHcard := card_heavy_ge (d := d) I J R hJ (by convert hdens)
  have hIpos : (0 : ℝ) < I.card := by exact_mod_cast (hU.image _).card_pos
  have hHpos : (0 : ℝ) < H.card := by
    have : 0 < d / 2 * (I.card : ℝ) := by positivity
    linarith
  have hHne : H.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast hHpos
  have hU'ne : U'.Nonempty := by
    rw [← hU'img] at hHne
    exact Finset.image_nonempty.mp hHne
  have hfrost : ∀ z ρ : ℝ, δ ≤ ρ →
      ((H.filter (fun y => |y - z| ≤ ρ)).card : ℝ) ≤ 4 / d ^ 2 * A * ρ ^ β * H.card := by
    intro z ρ hρ
    have key := heavy_frostman (β := β) (ρ₀ := δ) (κ := (I.card : ℝ)) I J R hd0 hJ hA0 (Nat.cast_nonneg _)
      le_rfl (by convert hdens) ?_ z ρ hρ (hδpos.le.trans hρ)
    · convert key
    · intro j hj z' ρ' hρ'
      have h := htwo j hj z' ρ' hρ'
      have hρ0 : 0 ≤ ρ' := hδpos.le.trans hρ'
      have h2 : A * ρ' ^ β * (((U.image (tubeCol v w)).filter
            (fun y => ∃ x ∈ U, pin j x ∧ tubeCol v w x = y)).card : ℝ) ≤ A * ρ' ^ β * I.card := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA0 (Real.rpow_nonneg hρ0 _))
        exact_mod_cast Finset.card_filter_le _ _
      have h3 := h.trans h2
      refine le_trans (le_of_eq ?_) h3
      congr 2
      ext y
      simp only [Finset.mem_filter]
      exact Iff.rfl
  set K₀' := K₀ + 4 * A / d ^ 2 with hK₀'
  have hK₀K₀' : K₀ ≤ K₀' := by
    have : 0 ≤ 4 * A / d ^ 2 := by positivity
    linarith
  apply hmain v cT aT r ι Δs w M q (d / 2) K₀' hv hr hι hΔs hw hM hq0 hq1 (by positivity)
    (by linarith) (hK₀.trans hK₀K₀') hwι (hδ.trans (min_le_left _ _)) J U' pin hJ hU'ne hF hN h4
    hJnorm hsep
  · intro j hj x hx hjx
    exact hpin j hj x (Finset.mem_filter.mp hx).1 hjx
  · intro x hx
    exact hU4 x (Finset.mem_filter.mp hx).1
  · intro x hx
    exact hdeg x (Finset.mem_filter.mp hx).1
  · intro j hj y hy
    rw [hU'img] at hy
    exact hheight j hj y (hHI hy)
  · rw [hU'img]
    have h := heavy_density I J R hd0
    refine h.trans (le_of_eq ?_)
    congr 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, x, hx, hpx, hxy⟩
      exact ⟨⟨hp1, hp2⟩, x, Finset.mem_filter.mpr ⟨hx, hxy ▸ hp1⟩, hpx, hxy⟩
    · rintro ⟨⟨hp1, hp2⟩, x, hx, hpx, hxy⟩
      exact ⟨⟨hp1, hp2⟩, x, (Finset.mem_filter.mp hx).1, hpx, hxy⟩
  · intro y hy
    rw [hU'img] at hy ⊢
    have h1 : ((H.filter (fun y' => |y - y'| < q)).card : ℝ) ≤
        ((H.filter (fun y' => |y' - y| ≤ q)).card : ℝ) := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro y' hy'
      obtain ⟨hy'H, hlt⟩ := Finset.mem_filter.mp hy'
      exact Finset.mem_filter.mpr ⟨hy'H, by rw [abs_sub_comm]; exact hlt.le⟩
    refine h1.trans ((hfrost y q hδq).trans ?_)
    have hc : 4 / d ^ 2 * A * q ^ β ≤ (d / 2) ^ 2 / 16 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
  · intro z ρ hρ
    rw [hU'img]
    refine (hfrost z ρ hρ).trans ?_
    have hρ0 : 0 ≤ ρ := hδpos.le.trans hρ
    have h1 : 4 / d ^ 2 * A ≤ K₀' := by
      rw [hK₀']
      have : 4 / d ^ 2 * A = 4 * A / d ^ 2 := by ring
      linarith
    have hpow : 0 ≤ ρ ^ β := Real.rpow_nonneg hρ0 _
    calc 4 / d ^ 2 * A * ρ ^ β * (H.card : ℝ) = (4 / d ^ 2 * A) * (ρ ^ β * H.card) := by ring
      _ ≤ K₀' * (ρ ^ β * H.card) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = K₀' * ρ ^ β * H.card := by ring
  · intro c a ρ hρ
    refine (hline c a ρ hρ).trans ?_
    have hρ0 : 0 ≤ ρ := hδpos.le.trans hρ
    have : 0 ≤ ρ ^ (1 + b) * (J.card : ℝ) := by positivity
    calc K₀ * ρ ^ (1 + b) * (J.card : ℝ) = K₀ * (ρ ^ (1 + b) * J.card) := by ring
      _ ≤ K₀' * (ρ ^ (1 + b) * J.card) := mul_le_mul_of_nonneg_right hK₀K₀' this
      _ = K₀' * ρ ^ (1 + b) * J.card := by ring
  · have := mul_le_mul_of_nonneg_right hK₀K₀' (sq_nonneg M)
    linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.exists_twoEndsFalse, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAWindow.lean:179-181, lib da2150fe199f.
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

theorem exists_twoEndsFalse {e b β : ℝ} (he : 0 < e) (hb : 0 < b) (hβ : 0 < β) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧ TwoEndsFalse e b β η δ₀ :=
  tube_two_ends_false he hb hβ

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.caseALeaf_of_density, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAFromDensity.lean:39-156, lib da2150fe199f.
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

/-- Dense window columns complete Case A, including the palette endpoint
and every parameter choice required by the top-level leaf. -/
theorem caseALeaf_of_density {s : ℝ} (hslo : 1 / 2 < s) (hs1 : s < 1)
    (hD : DenseWindowLeaf s) : CaseALeaf s := by
  intro c L hc hL
  have hs0 : 0 ≤ s := by linarith
  have hL0 : 0 < L := by linarith
  let c' := c / 2
  let L' := 2 * L
  have hc' : 0 < c' := by dsimp [c']; positivity
  have hL' : 1 ≤ L' := by dsimp [L']; linarith
  let γ := c' / L'
  have hγ : 0 < γ := by dsimp [γ, L']; positivity
  obtain ⟨η, δ₀, hη, hδ₀, hδ₀1, hTE⟩ := exists_twoEndsFalse
    (e := (1 - s) / 2) (b := 2 * s - 1) (β := 1 - s)
    (by positivity) (by linarith) (by linarith)
  obtain ⟨ℓ, d₀, εK, NK, hℓ, hℓ1, hd₀, hεK, hεK1, hNK, hKcut⟩ :=
    caseA_parameter_cutoff hs0 hs1 hγ hη
  let e := γ * η / 4
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨εD, hεD, ND, hDcut⟩ := hD e he
  obtain ⟨NG, hNG, hGcut⟩ := caseA_geometry_cutoff hc' hL' hδ₀
  obtain ⟨NT, hNT⟩ := exists_nat_gt (4 * L + 4 * L / c + 1)
  let d := min d₀ (γ * η / 12)
  let ε' := min εK εD
  have hd : 0 < d := lt_min hd₀ (by positivity)
  have hε' : 0 < ε' := lt_min hεK hεD
  obtain ⟨rS, hrS, hsmall⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
    (a := γ * η / 2) (B := (2 : ℝ) ^ (-η)) (by positivity) (by positivity)
  refine ⟨d, ε', hd, hε', max NK (max ND (max NG NT)), ?_⟩
  intro n hn
  have hnK : NK ≤ n := (le_max_left _ _).trans hn
  have hnD : ND ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnG : NG ≤ n := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hnT : NT ≤ n := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hnpos : 0 < n := hNK.trans_le hnK
  have hnL : 4 * L ≤ (n : ℝ) := by
    have hh : (NT : ℝ) ≤ n := by exact_mod_cast hnT
    have hpos : 0 < 4 * L / c := by positivity
    linarith
  have hnc : 4 * L / c ≤ (n : ℝ) := by
    have hh : (NT : ℝ) ≤ n := by exact_mod_cast hnT
    linarith
  obtain ⟨rK, hrK, hrK52, hnum⟩ := hKcut n hnK
  obtain ⟨rD, hrD, hdense⟩ := hDcut n hnD
  obtain ⟨rG, hrG, hrG52, hgeom⟩ := hGcut n hnG
  refine ⟨min rD (min rK (min rG rS)), lt_min hrD (lt_min hrK (lt_min hrG hrS)), ?_⟩
  intro r ε₀ ε κ P D S J₀ cls J₁ tb hr hrr hε₀ hε₀' hε hεsmall hκ hκsmall H
    p₀ hp₀ h a han hna hah hgap hmin hunif
  have hrD' := hrr.trans (min_le_left _ _)
  have hrK' := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrG' := hrr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrS' := hrr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr1 : r < 1 := lt_of_le_of_lt (hrK'.trans hrK52) (by norm_num)
  have hwin := caseA_trim_window hc hL hnpos han hnL hnc hna hah hgap
  let a' := a - 1
  have hha : h < a' := hwin.1
  have ha'n : a' < n := hwin.2.1
  have hna' : (n : ℝ) ≤ L' * a' := hwin.2.2.1
  have hah' : (a' : ℝ) ≤ 2 * h := hwin.2.2.2.1
  have hgap' : (h : ℝ) + c' * a' ≤ a' := hwin.2.2.2.2
  have hh0 := (caseA_window_indices hc hL hnpos hna hah hgap).1
  have hhn : h ≤ n := hha.le.trans ha'n.le
  obtain ⟨hrR, hRρ, hsquare, hρsmall, htol, htolγ⟩ :=
    hgeom r hr hrG' h a' ha'n hna' hah' hgap'
  let ρ := palScale r n h
  let R := palScale r n a'
  let δ := tubeTol (27 * R) (16 * ρ) (ρ / 2)
  have hρ : 0 < ρ := palScale_pos (n := n) hr h
  have hR : 0 < R := palScale_pos (n := n) hr a'
  have hδ : 0 < δ := tubeTol_pos (by positivity) (by positivity) (by positivity)
  have hδ1 : δ ≤ 1 := htol.trans (by linarith only [hδ₀1])
  have hB := (palBase_gt_one hr hr1 hnpos).le
  have hBρ : ρ ≤ palBase r n * ρ := le_mul_of_one_le_left hρ.le hB
  have hρ26 : 26 * ρ ≤ 1 / 2 := by nlinarith only [hρsmall, hBρ, hρ]
  have hrρ : r ≤ ρ := r_le_palScale hr hr1 hnpos hhn
  obtain ⟨hrℓ, hfar, KY, hKY, hKK, hAA, hCC⟩ :=
    hnum r ε₀ ε κ d P D S J₀ cls J₁ tb H hrK'
      hε₀.le (hε₀'.trans (min_le_left _ _)) hε.le (hεsmall.trans (min_le_left _ _))
      hκ.le (hκsmall.trans (min_le_left _ _)) hd.le (min_le_left _ _)
      ρ δ hrρ hρ26 hδ hδ1 htolγ
  obtain ⟨T, hT, hTdense⟩ := hdense r ε₀ ε κ P D S J₀ cls J₁ tb hr hrD'
    hε₀ (hε₀'.trans (min_le_right _ _)) hε (hεsmall.trans (min_le_right _ _))
    hκ (hκsmall.trans (min_le_right _ _)) H d hd.le p₀ hp₀ h a' hh0 hha ha'n.le
    (fun i hhi hia => hmin i hhi (hia.trans (Nat.sub_le a 1))) hunif
  have hden1 : r ^ (3 * d + e) ≤ 1 := Real.rpow_le_one hr.le hr1.le (by positivity)
  have hbudget : 3 * d + e ≤ γ * η / 2 := by
    have hh : d ≤ γ * η / 12 := min_le_right _ _
    dsimp [e]
    linarith only [hh]
  have h2fit : (2 : ℝ) ^ η * r ^ (γ * η / 2) ≤ 1 := by
    calc
      _ ≤ (2 : ℝ) ^ η * 2 ^ (-η) :=
        mul_le_mul_of_nonneg_left (hsmall r hr hrS') (Real.rpow_nonneg (by norm_num) _)
      _ = 1 := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
  have hdη : δ ^ η ≤ r ^ (3 * d + e) := by
    calc
      δ ^ η ≤ (2 * r ^ γ) ^ η := Real.rpow_le_rpow hδ.le htolγ hη.le
      _ = (2 : ℝ) ^ η * r ^ (γ * η) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
      _ = ((2 : ℝ) ^ η * r ^ (γ * η / 2)) * r ^ (γ * η / 2) := by
        rw [mul_assoc, ← Real.rpow_add hr]
        congr 1
        ring
      _ ≤ r ^ (γ * η / 2) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h2fit (Real.rpow_nonneg hr.le _)
      _ ≤ r ^ (3 * d + e) := Real.rpow_le_rpow_of_exponent_ge hr hr1.le hbudget
  have htRatio : δ ≤ 2 * (R / ρ) := by
    dsimp [δ]
    rw [tubeTol_half hρ, mul_div_assoc', div_le_div_iff₀ (by positivity) hρ]
    nlinarith only [hsquare, hR, hρ]
  have hcode := caseA_code_transfer hρ hR hδ hs0 htRatio hCC
  have hexp : -((1 - s) / 2 + s) = -(1 - (1 - s) / 2) := by ring
  rw [hexp] at hcode
  exact caseA_window_contradiction hs0 hs1 hTE H hnpos hr1 hp₀ ha'n.le hhn
    hrR hRρ hsquare hρsmall hunif hrℓ hfar KY hKY hT hTdense hden1 htol hdη hKK hAA hcode

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.PremiseLeaf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Leaves.lean:108-119, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Leaf (E), the energy premise: at every resolution `a ≤ n` and cell scale `0 < h ≤ a`
some `y ∈ [h, a]` has `G y + F (a - y) ≤ F a + G h - F h + e n`. -/
def PremiseLeaf (s : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ ε' : ℝ, 0 < ε' ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ r₁ : ℝ, 0 < r₁ ∧
    ∀ (r ε₀ ε κ : ℝ) (P : Finset E2) (D S J₀ : Finset (E2 × E2))
      (cls : E2 × E2 → E2 × E2) (J₁ : ℕ → Finset (E2 × E2)) (tb : ℕ → E2 × E2 → E2 × E2),
      0 < r → r ≤ r₁ → 0 < ε₀ → ε₀ ≤ ε' → 0 < ε → ε ≤ ε' → 0 < κ → κ ≤ ε' →
      HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb →
      ∀ p₀ ∈ S.image Prod.fst, ∀ h a : ℕ, 0 < h → h ≤ a → a ≤ n →
        ∃ y : ℕ, h ≤ y ∧ y ≤ a ∧
          ptProfile r n S y + bushProfile r n S p₀ (a - y) ≤
            bushProfile r n S p₀ a + ptProfile r n S h - bushProfile r n S p₀ h + e * n

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.Balanced.mono, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigTools.lean:71-74, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem Balanced.mono {α β : Type*} [DecidableEq α] {S : Finset α} {f : α → β} {K K' : ℝ}
    (h : Balanced S f K) (hK : K ≤ K') : Balanced S f K' := by
  intro i hi i' hi'
  exact (h i hi i' hi').trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.ConfigLeaf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Leaves.lean:97-106, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Leaf (C): every failed configuration contains a `HighConfig`. Given the line-Frostman
exponent `κ`, the leaf chooses the regularization exponent `ε ≤ κ` and the admissible
`η, ε₀ ≤ η₀`, then (for each palette size `n`) the admissible scales `r ≤ r₁`. -/
def ConfigLeaf (s : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ ε ≤ κ ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ n : ℕ, 0 < n →
    ∃ r₁ : ℝ, 0 < r₁ ∧
      ∀ (r ε₀ η : ℝ) (P : Finset E2) (D : Finset (E2 × E2)), 0 < r → r ≤ r₁ →
        0 < ε₀ → ε₀ ≤ η₀ → 0 < η → η ≤ η₀ → FailData r s ε₀ η P D →
        ∃ (S J₀ : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (J₁ : ℕ → Finset (E2 × E2))
          (tb : ℕ → E2 × E2 → E2 × E2), HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.FailData.mono_eta, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigTools.lean:27-43, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem FailData.mono_eta {r s ε₀ η η' : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) (hηη : η ≤ η') (hr1 : r ≤ 1) : FailData r s ε₀ η' P D := by
  have hr := h.r_pos
  refine ⟨hr, h.P_ne, h.P_norm, h.P_sep, ?_, ?_, h.D_mem, ?_, h.D_sep, ?_, h.few_lines⟩
  · exact (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)).trans h.P_card
  · intro x ρ hρ
    refine (h.P_kt x ρ hρ).trans ?_
    have hρr : 0 ≤ ρ / r := div_nonneg (hr.le.trans hρ) hr.le
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)) hρr
  · intro p hp
    exact (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)).trans (h.D_card p hp)
  · intro p hp u hu ρ hρ
    refine (h.D_kt p hp u hu ρ hρ).trans ?_
    have hρr : 0 ≤ (ρ / r) ^ s := Real.rpow_nonneg (div_nonneg (hr.le.trans hρ) hr.le) _
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)) hρr

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.exists_unit_vector, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/FailData.lean:115-117, lib da2150fe199f.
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

/-- A fixed unit vector. -/
theorem exists_unit_vector : ∃ u : E2, ‖u‖ = 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.FailData.bush_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/FailData.lean:119-133, lib da2150fe199f.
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

/-- Every bush has at most `r ^ (-η) * (2 / r) ^ s` directions. -/
theorem FailData.bush_le {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) (hr2 : r ≤ 2) {p : E2} (hp : p ∈ P) :
    ((bushOf D p).card : ℝ) ≤ r ^ (-η) * (2 / r) ^ s := by
  classical
  obtain ⟨u, hu⟩ := exists_unit_vector
  have hk := h.D_kt p hp u hu 2 hr2
  have hfil : (bushOf D p).filter (fun e => dist e u ≤ 2) = bushOf D p := by
    apply Finset.filter_true_of_mem
    intro e he
    have he1 : ‖e‖ = 1 := (h.D_mem (p, e) (mem_bushOf.mp he)).2
    calc dist e u = ‖e - u‖ := dist_eq_norm e u
      _ ≤ ‖e‖ + ‖u‖ := norm_sub_le e u
      _ = 2 := by rw [he1, hu]; norm_num
  rwa [hfil] at hk

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.withFst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Regularize.lean:23-24, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit c7aca52cd124.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The codomains of a family of maps, with `E2` (for `Prod.fst`) adjoined at `none`. -/
def withFst {I : Type} (Y : I → Type) : Option I → Type := fun o => Option.elim o E2 Y

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.addFst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Regularize.lean:31-35, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit c7aca52cd124.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The family of maps with `Prod.fst` adjoined at `none`. -/
def addFst {I : Type} {Y : I → Type} (f : ∀ i, E2 × E2 → Y i) :
    ∀ o, E2 × E2 → withFst Y o
  | none => Prod.fst
  | some i => f i

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_tower_balanced_refinement.leafFiber_card_le, obligation o036, Submission/Obl/wz_tower_balanced_refinement/Regularize.lean:49-51, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped ENNReal
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma leafFiber_card_le {α β : Type*} [DecidableEq α]
    (S : Finset α) (p : α → β) (i : α) : (leafFiber S p i).card ≤ S.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_tower_balanced_refinement.weighted_color, obligation o036, Submission/Obl/wz_tower_balanced_refinement/Regularize.lean:13-28, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped ENNReal
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Weighted pigeonholing, written without division so it also covers infinite weights. -/
theorem weighted_color {α : Type*} [DecidableEq α] {q : ℕ} (hq : 0 < q)
    (S : Finset α) (c : α → Fin q) (w : α → ℝ≥0∞) :
    ∃ b : Fin q, (∑ i ∈ S, w i) ≤ q * ∑ i ∈ S.filter (fun i => c i = b), w i := by
  classical
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun b : Fin q => ∑ i ∈ S.filter (fun i => c i = b), w i) Finset.univ_nonempty
  refine ⟨b, ?_⟩
  calc
    (∑ i ∈ S, w i) = ∑ b : Fin q, ∑ i ∈ S.filter (fun i => c i = b), w i := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    _ ≤ ∑ _b : Fin q, ∑ i ∈ S.filter (fun i => c i = b), w i :=
      Finset.sum_le_sum fun a ha => hmax a ha
    _ = q * ∑ i ∈ S.filter (fun i => c i = b), w i := by simp

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.regularize_finite_partitions, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/Regularization.lean:12-128, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators ENNReal
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Simultaneously balance a finite family of partitions. Unlike nested
regularization, this permits unrelated point, line, and incidence partitions;
the price is a power of the number of size colors. -/
theorem regularize_finite_partitions {α I : Type*} [DecidableEq α]
    [Fintype I] [DecidableEq I] [Nonempty I]
    {Y : I → Type*} [∀ i, DecidableEq (Y i)]
    (H : Finset α) (hH : H.Nonempty) (f : ∀ i, α → Y i)
    {q : ℕ} (hq : 0 < q) (color : ℕ → Fin q)
    (hcolor : ∀ a b : ℕ, 0 < a → a ≤ H.card → 0 < b → b ≤ H.card →
      color a = color b → (a : ℝ) ≤ 2 * b) :
    ∃ S ⊆ H, S.Nonempty ∧
      (H.card : ℝ) ≤ 2 * (q : ℝ) ^ Fintype.card I * S.card ∧
      ∀ i, Balanced S (f i) (8 * Fintype.card I * (q : ℝ) ^ Fintype.card I) := by
  classical
  let Q := Fintype.card (I → Fin q)
  have hQ : 0 < Q := by simp only [Q, Fintype.card_fun, Fintype.card_fin]; positivity
  have hQR : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hJ : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  let e := Fintype.equivFin (I → Fin q)
  let c : α → Fin Q := fun x => e (fun i => color (leafFiber H (f i) x).card)
  obtain ⟨b, hb⟩ := weighted_color hQ H c (fun _ => 1)
  let U := H.filter (fun x => c x = b)
  have hUH : U ⊆ H := Finset.filter_subset _ _
  have hmass : (H.card : ℝ) ≤ (Q : ℝ) * U.card := by
    have hn : H.card ≤ Q * U.card := by
      have hh : (H.card : ENNReal) ≤ (Q : ENNReal) * U.card := by
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hb
      exact_mod_cast hh
    exact_mod_cast hn
  have hHp : 0 < (H.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hH
  have hUp : 0 < (U.card : ℝ) := by
    by_contra hn
    have hn' := not_lt.mp hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hQR.le hn'
    linarith
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (show 0 < U.card by exact_mod_cast hUp)
  have hsame (i : I) (x : α) (hx : x ∈ U) (y : α) (hy : y ∈ U) :
      color (leafFiber H (f i) x).card = color (leafFiber H (f i) y).card := by
    have hc : c x = c y := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    exact congrFun (e.injective hc) i
  have hcompare (i : I) (x : α) (hx : x ∈ U) (y : α) (hy : y ∈ U) :
      ((leafFiber H (f i) x).card : ℝ) ≤ 2 * (leafFiber H (f i) y).card :=
    hcolor _ _ (leafFiber_pos (f i) (hUH hx)) (leafFiber_card_le _ _ _)
      (leafFiber_pos (f i) (hUH hy)) (leafFiber_card_le _ _ _) (hsame i x hx y hy)
  let M : I → ℝ := fun i => (leafFiber H (f i) x₀).card
  have hM : ∀ i, 0 < M i := fun i => by
    dsimp [M]
    exact_mod_cast leafFiber_pos (f i) (hUH hx₀)
  have hfilt (T : Finset α) (i : I) (y : α) :
      T.filter (fun z => f i z = f i y) = leafFiber T (f i) y := by
    ext z
    simp [leafFiber]
  have himage (i : I) : M i * ((U.image (f i)).card : ℝ) ≤ 2 * H.card := by
    have hsum : (∑ a ∈ H.image (f i), ((H.filter (fun x => f i x = a)).card : ℝ)) = H.card := by
      exact_mod_cast (Finset.card_eq_sum_card_image (f i) H).symm
    have hsumle : (∑ a ∈ U.image (f i), ((H.filter (fun x => f i x = a)).card : ℝ)) ≤ H.card := by
      calc
        _ ≤ ∑ a ∈ H.image (f i), ((H.filter (fun x => f i x = a)).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image hUH)
            (fun _ _ _ => Nat.cast_nonneg _)
        _ = _ := hsum
    calc
      M i * ((U.image (f i)).card : ℝ) = ∑ _a ∈ U.image (f i), M i := by simp [mul_comm]
      _ ≤ ∑ a ∈ U.image (f i), 2 * ((H.filter (fun x => f i x = a)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        rw [hfilt]
        exact hcompare i x₀ hx₀ x hx
      _ = 2 * ∑ a ∈ U.image (f i), ((H.filter (fun x => f i x = a)).card : ℝ) := by
        rw [Finset.mul_sum]
      _ ≤ 2 * H.card := mul_le_mul_of_nonneg_left hsumle (by norm_num)
  let t : I → ℝ := fun i => M i / (4 * Fintype.card I * Q)
  have hden : 0 < 4 * (Fintype.card I : ℝ) * Q := by positivity
  have ht : ∀ i, 0 ≤ t i := fun i => (div_pos (hM i) hden).le
  have hcost : (∑ i, t i * ((U.image (f i)).card : ℝ)) ≤ (U.card : ℝ) / 2 := by
    calc
      _ ≤ ∑ _i : I, (H.card : ℝ) / (2 * Fintype.card I * Q) := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          t i * ((U.image (f i)).card : ℝ) =
              (M i * ((U.image (f i)).card : ℝ)) / (4 * Fintype.card I * Q) := by dsimp [t]; ring
          _ ≤ (2 * H.card) / (4 * Fintype.card I * Q) :=
            div_le_div_of_nonneg_right (himage i) hden.le
          _ = _ := by ring
      _ = (H.card : ℝ) / (2 * Q) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
      _ ≤ (U.card : ℝ) / 2 := by
        apply (div_le_iff₀ (by positivity : 0 < 2 * (Q : ℝ))).mpr
        nlinarith only [hmass]
  obtain ⟨S, hSU, hScard, hfiber⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_separated_projection_dichotomy.exists_dense_fiber_refinement U f t ht
  have hret : (U.card : ℝ) ≤ 2 * S.card := by linarith
  have hSp : 0 < (S.card : ℝ) := by linarith
  have hQeq : (Q : ℝ) = (q : ℝ) ^ Fintype.card I := by
    simp only [Q, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine ⟨S, hSU.trans hUH, Finset.card_pos.mp (by exact_mod_cast hSp), ?_, ?_⟩
  · rw [← hQeq]
    exact hmass.trans (by nlinarith only [mul_le_mul_of_nonneg_left hret hQR.le])
  · intro i x hx y hy
    have hlow := hfiber i y hy
    have hlow' : M i ≤ ((S.filter (fun z => f i z = f i y)).card : ℝ) *
        (4 * Fintype.card I * Q) := (div_le_iff₀ hden).mp hlow
    have hu : ((leafFiber S (f i) x).card : ℝ) ≤ 2 * M i := by
      calc
        _ ≤ ((leafFiber H (f i) x).card : ℝ) := by
          apply Nat.cast_le.mpr
          apply Finset.card_le_card
          intro z hz
          simp only [leafFiber, Finset.mem_filter] at hz ⊢
          exact ⟨hUH (hSU hz.1), hz.2⟩
        _ ≤ 2 * M i := hcompare i x (hSU hx) x₀ hx₀
    rw [← hQeq]
    rw [hfilt] at hlow'
    nlinarith only [hu, hlow']

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale

end WZAdaptation
