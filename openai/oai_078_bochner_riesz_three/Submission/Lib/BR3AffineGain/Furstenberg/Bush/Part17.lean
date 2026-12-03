-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part17.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part16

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
attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_zero Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_zero
-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.coarse_shared_le_capBound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/CoarsePairs.lean:87-144, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o222/x0720 Columns/CoarsePairs.lean (ccadf1f, 8169359).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Shared fine normals obey the original cap bound even for thick coarse
classes. The near-diagonal truncation makes the angular radius at most two. -/
theorem coarse_shared_le_capBound {r R : ℝ} (hrR : r ≤ R) (hR : 0 < R) (hR1 : R ≤ 1)
    {D : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2}
    (hunit : ∀ q ∈ D, ‖q.2‖ = 1)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 32 * R ∧
      (dist q.2 (cls q).2 < R ∨ dist q.2 (-(cls q).2) < R))
    (Bd : ℝ → ℝ) {p p' : E2} (hp : ‖p‖ ≤ 4) (hp' : ‖p'‖ ≤ 4)
    (hcap : ∀ u : E2, ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ →
      (((bushOf D p).filter fun e => dist e u ≤ ρ).card : ℝ) ≤ Bd ρ) :
    ((sharedNormals D cls p p').card : ℝ) ≤
      2 * Bd (288 * R / max (dist p p') (144 * R)) := by
  have hdist : dist p p' ≤ 8 := by rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith)
  have hsharedunit : ∀ e ∈ sharedNormals D cls p p', ‖e‖ = 1 :=
    fun e he => hunit (p, e) (mem_bushOf.mp (Finset.mem_filter.mp he).1)
  by_cases hfar : 144 * R ≤ dist p p'
  · have hdpos : 0 < dist p p' := by linarith
    obtain ⟨u, hu, hcover⟩ := unit_normals_two_caps (sharedNormals D cls p p')
      (v := p - p') (A := 72 * R) (d := dist p p') (by positivity) (by linarith)
      (by rw [dist_eq_norm]) hsharedunit (fun e he => coarse_shared_inner hgeo hp hp' he)
    let ρ := 288 * R / dist p p'
    have hρ : r ≤ ρ := by
      apply hrR.trans
      dsimp [ρ]
      rw [le_div_iff₀ hdpos]
      nlinarith
    have hsub : sharedNormals D cls p p' ⊆
        ((bushOf D p).filter fun e => dist e u ≤ ρ) ∪
        ((bushOf D p).filter fun e => dist e (-u) ≤ ρ) := by
      intro e he
      have hb := (Finset.mem_filter.mp he).1
      have hh := hcover e he
      have heq : 4 * (72 * R) / dist p p' = ρ := by dsimp [ρ]; ring
      rw [heq] at hh
      rcases hh with hh | hh
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hh⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hh⟩)
    rw [max_eq_left hfar]
    calc
      ((sharedNormals D cls p p').card : ℝ) ≤
          (((bushOf D p).filter fun e => dist e u ≤ ρ).card : ℝ) +
          (((bushOf D p).filter fun e => dist e (-u) ≤ ρ).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ Bd ρ + Bd ρ := add_le_add (hcap u hu ρ hρ) (hcap (-u) (by simpa using hu) ρ hρ)
      _ = _ := by dsimp [ρ]; ring
  · have hnear : dist p p' ≤ 144 * R := le_of_not_ge hfar
    obtain ⟨u, hu⟩ : ∃ u : E2, ‖u‖ = 1 := exists_norm_eq E2 zero_le_one
    have hsub : sharedNormals D cls p p' ⊆ (bushOf D p).filter fun e => dist e u ≤ 2 := by
      intro e he
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, ?_⟩
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by rw [hsharedunit e he, hu]; norm_num)
    have hh := hcap u hu 2 (hrR.trans (by linarith))
    have hh0 : 0 ≤ Bd 2 := (Nat.cast_nonneg _).trans hh
    rw [max_eq_right hnear, show 288 * R / (144 * R) = 2 by field_simp; ring]
    have hc : ((sharedNormals D cls p p').card : ℝ) ≤ Bd 2 :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hh
    linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.mass_mul_common_classes_le_shared, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/CoarsePairs.lean:146-175, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o222/x0720 Columns/CoarsePairs.lean (ccadf1f, 8169359).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Every occupied pin/class fiber contributes all its fine normals to the
common-normal count. -/
theorem mass_mul_common_classes_le_shared (D J : Finset (E2 × E2))
    (cls : E2 × E2 → E2 × E2) (p p' : E2) {m : ℝ}
    (hmin : ∀ j ∈ J, p ∈ pinsOf D cls j →
      m ≤ (((bushOf D p).filter fun e => cls (p, e) = j).card : ℝ)) :
    m * ((J.filter fun j => p ∈ pinsOf D cls j ∧ p' ∈ pinsOf D cls j).card : ℝ) ≤
      (sharedNormals D cls p p').card := by
  let C := J.filter fun j => p ∈ pinsOf D cls j ∧ p' ∈ pinsOf D cls j
  let F (j : E2 × E2) := (bushOf D p).filter fun e => cls (p, e) = j
  have hdisj : (C : Set (E2 × E2)).PairwiseDisjoint F := by
    intro j hj j' hj' hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro e he he'
    exact hne ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp he').2)
  have hsub : C.biUnion F ⊆ sharedNormals D cls p p' := by
    intro e he
    obtain ⟨j, hj, he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨heD, hec⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨heD, ?_⟩
    rw [hec]
    exact (Finset.mem_filter.mp hj).2.2
  calc
    m * (C.card : ℝ) = ∑ _j ∈ C, m := by simp [mul_comm]
    _ ≤ ∑ j ∈ C, ((F j).card : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact hmin j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2.1
    _ = ((C.biUnion F).card : ℝ) := by rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    _ ≤ (sharedNormals D cls p p').card := Nat.cast_le.mpr (Finset.card_le_card hsub)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.coarse_common_classes_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/CoarsePairs.lean:177-192, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o222/x0720 Columns/CoarsePairs.lean (ccadf1f, 8169359).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The coarse common-class estimate with the crucial pin/class mass gain. -/
theorem coarse_common_classes_le {r R m : ℝ} (hrR : r ≤ R) (hR : 0 < R) (hR1 : R ≤ 1)
    (hm : 0 < m) {D J : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2}
    (hunit : ∀ q ∈ D, ‖q.2‖ = 1)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 32 * R ∧
      (dist q.2 (cls q).2 < R ∨ dist q.2 (-(cls q).2) < R))
    (Bd : ℝ → ℝ) {p p' : E2} (hp : ‖p‖ ≤ 4) (hp' : ‖p'‖ ≤ 4)
    (hcap : ∀ u : E2, ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ →
      (((bushOf D p).filter fun e => dist e u ≤ ρ).card : ℝ) ≤ Bd ρ)
    (hmin : ∀ j ∈ J, p ∈ pinsOf D cls j →
      m ≤ (((bushOf D p).filter fun e => cls (p, e) = j).card : ℝ)) :
    ((J.filter fun j => p ∈ pinsOf D cls j ∧ p' ∈ pinsOf D cls j).card : ℝ) ≤
      2 * Bd (288 * R / max (dist p p') (144 * R)) / m := by
  rw [le_div_iff₀ hm, mul_comm]
  exact (mass_mul_common_classes_le_shared D J cls p p' hmin).trans
    (coarse_shared_le_capBound hrR hR hR1 hunit hgeo Bd hp hp' hcap)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.coarse_common_classes_le_of_cap, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/CoarsePalette.lean:9-35, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o222/x0720 Columns/CoarsePalette.lean (ccadf1f, 8169359).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A bound at just one angular radius suffices for a coarse pair. -/
theorem coarse_common_classes_le_of_cap {r R m θ V : ℝ}
    (hrR : r ≤ R) (hR : 0 < R) (hR1 : R ≤ 1) (hm : 0 < m)
    {D J : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2}
    (hunit : ∀ q ∈ D, ‖q.2‖ = 1)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 32 * R ∧
      (dist q.2 (cls q).2 < R ∨ dist q.2 (-(cls q).2) < R))
    {p p' : E2} (hp : ‖p‖ ≤ 4) (hp' : ‖p'‖ ≤ 4)
    (hθ : 288 * R / max (dist p p') (144 * R) ≤ θ)
    (hcap : ∀ u : E2, ‖u‖ = 1 →
      (((bushOf D p).filter fun e => dist e u ≤ θ).card : ℝ) ≤ V)
    (hmin : ∀ j ∈ J, p ∈ pinsOf D cls j →
      m ≤ (((bushOf D p).filter fun e => cls (p, e) = j).card : ℝ)) :
    ((J.filter fun j => p ∈ pinsOf D cls j ∧ p' ∈ pinsOf D cls j).card : ℝ) ≤ 2 * V / m := by
  let Bd (ρ : ℝ) := if ρ ≤ θ then V else ((bushOf D p).card : ℝ)
  have hcap' : ∀ u : E2, ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ →
      (((bushOf D p).filter fun e => dist e u ≤ ρ).card : ℝ) ≤ Bd ρ := by
    intro u hu ρ hρ
    dsimp [Bd]
    split_ifs with hρθ
    · refine le_trans ?_ (hcap u hu)
      exact Nat.cast_le.mpr (Finset.card_le_card (by
        intro e he
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.trans hρθ⟩))
    · exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have hh := coarse_common_classes_le hrR hR hR1 hm hunit hgeo Bd hp hp' hcap' hmin
  simpa only [Bd, hθ, ite_true] using hh

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.paletteCapRadius, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/CoarsePalette.lean:37-40, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o222/x0720 Columns/CoarsePalette.lean (ccadf1f, 8169359).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The angular radius associated with one distance shell, including the
terminal shell which contains all distances below the last palette scale. -/
noncomputable def paletteCapRadius (R : ℝ) (ρ : ℕ → ℝ) (a i : ℕ) : ℝ :=
  if i = a then 2 else 288 * R / max (ρ (i + 1)) (144 * R)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.coarse_radius_le_palette, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/CoarsePalette.lean:42-53, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o222/x0720 Columns/CoarsePalette.lean (ccadf1f, 8169359).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem coarse_radius_le_palette {R : ℝ} (hR : 0 < R) (ρ : ℕ → ℝ)
    {a i : ℕ} {d : ℝ} (hshell : i = a ∨ ρ (i + 1) < d) :
    288 * R / max d (144 * R) ≤ paletteCapRadius R ρ a i := by
  have hden : 0 < max d (144 * R) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  unfold paletteCapRadius
  split_ifs with hia
  · rw [div_le_iff₀ hden]
    have hh := le_max_right d (144 * R)
    linarith
  · have hlo : ρ (i + 1) ≤ d := (hshell.resolve_left hia).le
    exact div_le_div_of_nonneg_left (by positivity)
      (lt_of_lt_of_le (by positivity) (le_max_right _ _)) (max_le_max_right _ hlo)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.coarse_cell_energy_le_palette, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/CoarsePalette.lean:55-82, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o222/x0720 Columns/CoarsePalette.lean (ccadf1f, 8169359).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Actual cap counts at the reflected palette radii give the full coarse
cell energy. All pins and normals remain at the original fine scale. -/
theorem coarse_cell_energy_le_palette {ι : Type*} [DecidableEq ι]
    {r R m : ℝ} (hrR : r ≤ R) (hR : 0 < R) (hR1 : R ≤ 1) (hm : 0 < m)
    (D J : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2)
    (P : Finset E2) (cell : E2 → ι) (ρ M V : ℕ → ℝ)
    {h a : ℕ} (hha : h ≤ a)
    (hunit : ∀ q ∈ D, ‖q.2‖ = 1)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 32 * R ∧
      (dist q.2 (cls q).2 < R ∨ dist q.2 (-(cls q).2) < R))
    (hP : ∀ p ∈ P, ‖p‖ ≤ 4)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, cell p = cell q → dist p q ≤ ρ h)
    (hV : ∀ i ∈ Finset.Icc h a, 0 ≤ V i)
    (hM : ∀ p ∈ P, ∀ i ∈ Finset.Icc h a,
      ((P.filter fun q => dist p q ≤ ρ i).card : ℝ) ≤ M i)
    (hcap : ∀ p ∈ P, ∀ i ∈ Finset.Icc h a, ∀ u : E2, ‖u‖ = 1 →
      (((bushOf D p).filter fun e => dist e u ≤ paletteCapRadius R ρ a i).card : ℝ) ≤ V i)
    (hmin : ∀ p ∈ P, ∀ j ∈ J, p ∈ pinsOf D cls j →
      m ≤ (((bushOf D p).filter fun e => cls (p, e) = j).card : ℝ)) :
    (∑ j ∈ J, ∑ c ∈ P.image cell, ((cellPins D cls P cell j c).card : ℝ) ^ 2) ≤
      P.card * ∑ i ∈ Finset.Icc h a, M i * (2 * V i / m) := by
  apply cell_energy_le_palette D J cls P cell ρ M (fun i => 2 * V i / m) hha hdiam
  · intro i hi
    exact div_nonneg (mul_nonneg (by norm_num) (hV i hi)) hm.le
  · exact hM
  · intro p hp q hq i hi hdist hshell
    exact coarse_common_classes_le_of_cap hrR hR hR1 hm hunit hgeo (hP p hp) (hP q hq)
      (coarse_radius_le_palette hR ρ hshell) (hcap p hp i hi) (hmin p hp)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.abs_inner_of_unoriented_close, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/AngularClasses.lean:14-31, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Angular errors up to sign control the absolute value of every unit
linear functional. -/
theorem abs_inner_of_unoriented_close {e f u : E2} {R : ℝ} (hu : ‖u‖ = 1)
    (hclose : dist e f ≤ R ∨ dist e (-f) ≤ R) :
    |inner ℝ f u| ≤ |inner ℝ e u| + R := by
  rcases hclose with hh | hh
  · have hnorm : ‖f - e‖ ≤ R := by simpa only [dist_eq_norm, norm_sub_rev] using hh
    have hid : inner ℝ f u = inner ℝ e u + inner ℝ (f - e) u := by rw [inner_sub_left]; ring
    have hperturb := abs_real_inner_le_norm (f - e) u
    rw [hu, mul_one] at hperturb
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add_right (hperturb.trans hnorm) _)
  · have hnorm : ‖f + e‖ ≤ R := by simpa only [dist_eq_norm, sub_neg_eq_add, add_comm] using hh
    have hid : inner ℝ f u = -inner ℝ e u + inner ℝ (f + e) u := by rw [inner_add_left]; ring
    have hperturb := abs_real_inner_le_norm (f + e) u
    rw [hu, mul_one] at hperturb
    rw [hid]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add_right (hperturb.trans hnorm) _)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.E2, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/Removal.lean:15-16, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.StripSep, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/StripCode.lean:18-20, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Separation of strip labels `(p, e)`. -/
def StripSep (r : ℝ) (x y : E2 × E2) : Prop :=
  (r ≤ dist x.2 y.2 ∧ r ≤ dist x.2 (-y.2)) ∨ r ≤ |inner ℝ (x.1 - y.1) x.2|

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.card_Icc_floor_le, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/StripCode.lean:87-98, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma card_Icc_floor_le {x : ℝ} (hx : 0 ≤ x) :
    ((Finset.Icc ⌊-x⌋ ⌊x⌋).card : ℝ) ≤ 2 * x + 2 := by
  rw [Int.card_Icc]
  have hle : ⌊-x⌋ ≤ ⌊x⌋ := Int.floor_le_floor (by linarith)
  have hnn : 0 ≤ ⌊x⌋ + 1 - ⌊-x⌋ := by omega
  have hcast : (((⌊x⌋ + 1 - ⌊-x⌋).toNat : ℕ) : ℝ) = ((⌊x⌋ + 1 - ⌊-x⌋ : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  rw [hcast]
  push_cast
  have h1 := Int.floor_le x
  have h2 := Int.sub_one_lt_floor (-x)
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.rot, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/Geometry.lean:21-22, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The rotation by a right angle. -/
noncomputable def rot (u : E2) : E2 := !₂[-(u 1), u 0]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.stripCode, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/StripCode.lean:32-34, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The code of a strip label relative to a frame `u` and a point `y`. -/
noncomputable def stripCode (u y : E2) (s s' : ℝ) (j : E2 × E2) : ℤ × ℤ × ℤ :=
  (if 0 ≤ inner ℝ j.2 (rot u) then 1 else 0, ⌊inner ℝ j.2 u / s⌋, ⌊inner ℝ (y - j.1) j.2 / s'⌋)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.floor_close, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/StripCode.lean:22-30, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma floor_close {x x' s : ℝ} (hs : 0 < s) (h : ⌊x / s⌋ = ⌊x' / s⌋) : |x - x'| < s := by
  have h1 := Int.floor_le (x / s)
  have h2 := Int.lt_floor_add_one (x / s)
  have h3 := Int.floor_le (x' / s)
  have h4 := Int.lt_floor_add_one (x' / s)
  rw [h] at h1 h2
  have : |x / s - x' / s| < 1 := by rw [abs_sub_lt_iff]; constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at this
  exact this

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.inner_coords, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/Geometry.lean:14-16, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma inner_coords (x y : E2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.norm_sq_coords, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/Geometry.lean:18-19, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma norm_sq_coords (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.rot_one, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/Geometry.lean:25-25, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma rot_one (u : E2) : rot u 1 = u 0 := rfl

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs

attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.rot_one


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.rot_zero, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/Geometry.lean:24-24, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma rot_zero (u : E2) : rot u 0 = -(u 1) := rfl

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs

attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.rot_zero


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.norm_sq_frame, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/Geometry.lean:27-34, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Pythagoras in the frame `(u, rot u)`. -/
lemma norm_sq_frame {u : E2} (hu : ‖u‖ = 1) (x : E2) :
    ‖x‖ ^ 2 = (inner ℝ x u) ^ 2 + (inner ℝ x (rot u)) ^ 2 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_coords, hu]; norm_num
  rw [norm_sq_coords, inner_coords, inner_coords, rot_zero, rot_one]
  have : (x 0 * u 0 + x 1 * u 1) ^ 2 + (x 0 * -u 1 + x 1 * u 0) ^ 2 =
      (x 0 ^ 2 + x 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by ring
  rw [this, hu2, mul_one]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.frame_close, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/Geometry.lean:36-64, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Two unit vectors nearly orthogonal to `u` and on the same side of it are close. -/
lemma frame_close {u e e' : E2} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (he' : ‖e'‖ = 1)
    (ha : (inner ℝ e u) ^ 2 ≤ 1 / 2) (ha' : (inner ℝ e' u) ^ 2 ≤ 1 / 2)
    (hb : 0 ≤ inner ℝ e (rot u) * inner ℝ e' (rot u)) :
    ‖e - e'‖ ^ 2 ≤ 3 * (inner ℝ e u - inner ℝ e' u) ^ 2 := by
  have h1 := norm_sq_frame hu e
  have h2 := norm_sq_frame hu e'
  have h3 := norm_sq_frame hu (e - e')
  rw [he] at h1; rw [he'] at h2
  rw [inner_sub_left, inner_sub_left] at h3
  set a := inner ℝ e u
  set b := inner ℝ e (rot u)
  set a' := inner ℝ e' u
  set b' := inner ℝ e' (rot u)
  rw [h3]
  have key : (b - b') ^ 2 * (b + b') ^ 2 = (a - a') ^ 2 * (a + a') ^ 2 := by
    have : b ^ 2 - b' ^ 2 = a' ^ 2 - a ^ 2 := by nlinarith
    calc (b - b') ^ 2 * (b + b') ^ 2 = (b ^ 2 - b' ^ 2) ^ 2 := by ring
      _ = (a' ^ 2 - a ^ 2) ^ 2 := by rw [this]
      _ = (a - a') ^ 2 * (a + a') ^ 2 := by ring
  have hbb : 1 ≤ (b + b') ^ 2 := by nlinarith
  have haa : (a + a') ^ 2 ≤ 2 := by nlinarith [sq_nonneg (a - a')]
  have hd : 0 ≤ (b - b') ^ 2 := sq_nonneg _
  have : (b - b') ^ 2 ≤ 2 * (a - a') ^ 2 := by
    calc (b - b') ^ 2 ≤ (b - b') ^ 2 * (b + b') ^ 2 := le_mul_of_one_le_right hd hbb
      _ = (a - a') ^ 2 * (a + a') ^ 2 := key
      _ ≤ (a - a') ^ 2 * 2 := mul_le_mul_of_nonneg_left haa (sq_nonneg _)
      _ = 2 * (a - a') ^ 2 := by ring
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_osw_single_scale_heavy_pairs.stripCode_injOn, obligation o158, Submission/Obl/wz_osw_single_scale_heavy_pairs/StripCode.lean:36-85, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma stripCode_injOn {u y : E2} {r s s' : ℝ} (hu : ‖u‖ = 1) (hs : 0 < s) (hs' : 0 < s')
    (hss : s' + 16 * s ≤ r)
    {Jy : Set (E2 × E2)} (hsep : Jy.Pairwise (StripSep r))
    (hJ : ∀ j ∈ Jy, ‖j.2‖ = 1 ∧ ‖y - j.1‖ ≤ 8 ∧ (inner ℝ j.2 u) ^ 2 ≤ 1 / 2) :
    Set.InjOn (stripCode u y s s') Jy := by
  intro j hj j' hj' hcode
  by_contra hne
  have hS := hsep hj hj' hne
  obtain ⟨he, _, ha⟩ := hJ j hj
  obtain ⟨he', hy', ha'⟩ := hJ j' hj'
  simp only [stripCode, Prod.mk.injEq] at hcode
  obtain ⟨hsign, ha_eq, hc_eq⟩ := hcode
  have hb : 0 ≤ inner ℝ j.2 (rot u) * inner ℝ j'.2 (rot u) := by
    split_ifs at hsign with h1 h2 h2
    · exact mul_nonneg h1 h2
    · norm_num at hsign
    · norm_num at hsign
    · exact (mul_pos_of_neg_of_neg (not_le.mp h1) (not_le.mp h2)).le
  have hadiff := floor_close hs ha_eq
  have hcdiff := floor_close hs' hc_eq
  have hclose := frame_close hu he he' ha ha' hb
  have hee : ‖j.2 - j'.2‖ < 2 * s := by
    have h3 : (inner ℝ j.2 u - inner ℝ j'.2 u) ^ 2 < s ^ 2 := by
      have := abs_nonneg (inner ℝ j.2 u - inner ℝ j'.2 u)
      rw [← sq_abs]; nlinarith
    by_contra hcon
    have hcon' : 2 * s ≤ ‖j.2 - j'.2‖ := not_lt.mp hcon
    nlinarith [norm_nonneg (j.2 - j'.2)]
  have hkey : inner ℝ (j.1 - j'.1) j.2 = inner ℝ (y - j'.1) j'.2 - inner ℝ (y - j.1) j.2 +
      inner ℝ (y - j'.1) (j.2 - j'.2) := by
    simp only [inner_sub_left, inner_sub_right]; ring
  have hcross : |inner ℝ (y - j'.1) (j.2 - j'.2)| < 16 * s := by
    calc |inner ℝ (y - j'.1) (j.2 - j'.2)| ≤ ‖y - j'.1‖ * ‖j.2 - j'.2‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ 8 * ‖j.2 - j'.2‖ := mul_le_mul_of_nonneg_right hy' (norm_nonneg _)
      _ < 8 * (2 * s) := by linarith
      _ = 16 * s := by ring
  have hoff : |inner ℝ (j.1 - j'.1) j.2| < r := by
    rw [hkey]
    have h5 : |inner ℝ (y - j'.1) j'.2 - inner ℝ (y - j.1) j.2| < s' := by
      rw [abs_sub_comm]; exact hcdiff
    calc |inner ℝ (y - j'.1) j'.2 - inner ℝ (y - j.1) j.2 + inner ℝ (y - j'.1) (j.2 - j'.2)|
        ≤ |inner ℝ (y - j'.1) j'.2 - inner ℝ (y - j.1) j.2| +
          |inner ℝ (y - j'.1) (j.2 - j'.2)| := abs_add_le _ _
      _ < s' + 16 * s := add_lt_add h5 hcross
      _ ≤ r := hss
  have hdist : dist j.2 j'.2 < r := by rw [dist_eq_norm]; linarith
  rcases hS with ⟨h1, _⟩ | h2
  · linarith
  · linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.wide_frame_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/WideStripPacking.lean:12-57, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0675 High/WideStripPacking.lean; accepted maximality imported.
--     Ported from internal o141, session x0563's WideStripPacking.lean (branch x0563); namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open scoped BigOperators Classical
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

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.abs_sub_lt_of_floor_eq, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/AtScale.lean:31-45, lib da2150fe199f.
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

theorem abs_sub_lt_of_floor_eq {ρ a b : ℝ} (hρ : 0 < ρ) (h : ⌊a / ρ⌋ = ⌊b / ρ⌋) :
    |a - b| < ρ := by
  have ha1 := Int.floor_le (a / ρ)
  have ha2 := Int.lt_floor_add_one (a / ρ)
  have hb1 := Int.floor_le (b / ρ)
  have hb2 := Int.lt_floor_add_one (b / ρ)
  rw [h] at ha1 ha2
  have h1 : a / ρ - b / ρ < 1 := by linarith
  have h2 : b / ρ - a / ρ < 1 := by linarith
  rw [abs_lt]
  constructor
  · have : (b - a) / ρ < 1 := by rw [sub_div]; exact h2
    rw [div_lt_one hρ] at this; linarith
  · have : (a - b) / ρ < 1 := by rw [sub_div]; exact h1
    rwa [div_lt_one hρ] at this

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.dist_le_of_cellOf_eq, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/AtScale.lean:47-56, lib da2150fe199f.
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

/-- Two points of the same `ρ`-square are within `2 ρ`. -/
theorem dist_le_of_cellOf_eq {ρ : ℝ} (hρ : 0 < ρ) {x y : E2}
    (h : cellOf ρ x = cellOf ρ y) : dist x y ≤ 2 * ρ := by
  have h0 : |x 0 - y 0| < ρ := abs_sub_lt_of_floor_eq hρ (Prod.ext_iff.mp h).1
  have h1 : |x 1 - y 1| < ρ := abs_sub_lt_of_floor_eq hρ (Prod.ext_iff.mp h).2
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  rw [Real.sqrt_le_left (by positivity)]
  have e0 : |x 0 - y 0| ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0.le 2
  have e1 : |x 1 - y 1| ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1.le 2
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.dist_le_of_arcOf_eq, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/AtScale.lean:58-61, lib da2150fe199f.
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

/-- Two normals of the same `ρ`-square are within `2 ρ`. -/
theorem dist_le_of_arcOf_eq {ρ : ℝ} (hρ : 0 < ρ) {e f : E2}
    (h : arcOf ρ e = arcOf ρ f) : dist e f ≤ 2 * ρ :=
  dist_le_of_cellOf_eq hρ h

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.coarse_classes_in_arc_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/AngularClasses.lean:33-82, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Only a constant number of separated coarse classes can arise at a
fixed pin from normals in one angular grid square. -/
theorem coarse_classes_in_arc_le {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8)
    {D J : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2}
    (hJ : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hsep : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → StripSep R j j')
    (hcls : ∀ q ∈ D, cls q ∈ J)
    (hunit : ∀ q ∈ D, ‖q.2‖ = 1)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 32 * R ∧
      (dist q.2 (cls q).2 < 2 * R ∨ dist q.2 (-(cls q).2) < 2 * R))
    {p u : E2} (hp : ‖p‖ ≤ 4) (hu : u ∈ bushOf D p) :
    ((((bushOf D p).filter fun e => arcOf R e = arcOf R u).image
      fun e => cls (p, e)).card : ℝ) ≤ 67080 := by
  let C := ((bushOf D p).filter fun e => arcOf R e = arcOf R u).image fun e => cls (p, e)
  let v := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp u
  have hv : ‖v‖ = 1 := by
    rw [Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp_norm]
    exact hunit (p, u) (mem_bushOf.mp hu)
  have huv : inner ℝ u v = 0 := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp_inner u
  have hCJ : C ⊆ J := by
    intro j hj
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
    exact hcls (p, e) (mem_bushOf.mp (Finset.mem_filter.mp he).1)
  have hbound := wide_frame_count hv hR (by positivity : 0 ≤ 4 * R)
    (by positivity : 0 ≤ 32 * R) C (fun j hj j' hj' hne => hsep j (hCJ hj) j' (hCJ hj') hne) (by
      intro j hj
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨heD, heArc⟩ := Finset.mem_filter.mp he
      have heD' := mem_bushOf.mp heD
      have heclose := dist_le_of_arcOf_eq hR heArc
      have heangle : |inner ℝ e v| ≤ 2 * R := by
        have hid : inner ℝ e v = inner ℝ (e - u) v := by rw [inner_sub_left, huv, sub_zero]
        rw [hid]
        calc
          _ ≤ ‖e - u‖ * ‖v‖ := abs_real_inner_le_norm _ _
          _ = dist e u := by rw [hv, mul_one, dist_eq_norm]
          _ ≤ 2 * R := heclose
      have hg := hgeo (p, e) heD'
      have hangle : |inner ℝ (cls (p, e)).2 v| ≤ 4 * R := by
        have hh := abs_inner_of_unoriented_close hv (hg.2.imp le_of_lt le_of_lt)
        linarith
      refine ⟨(hJ _ (hcls _ heD')).2,
        norm_le_eight_of_norm_le_four hp (hJ _ (hcls _ heD')).1, ?_, hangle, hg.1.le⟩
      rw [← sq_abs]
      have hz := abs_nonneg (inner ℝ (cls (p, e)).2 v)
      nlinarith)
  have heq : 2 * (64 * (4 * R) / R + 2) * (4 * (32 * R) / R + 2) = 67080 := by
    field_simp
    <;> ring
  exact hbound.trans_eq heq

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.coarse_star_le_arc_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/AngularClasses.lean:84-112, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The coarse star of a pin has at most a constant times its number of
occupied angular grid squares. -/
theorem coarse_star_le_arc_count {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8)
    {D J : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2}
    (hJ : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hsep : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → StripSep R j j')
    (hcls : ∀ q ∈ D, cls q ∈ J)
    (hunit : ∀ q ∈ D, ‖q.2‖ = 1)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 32 * R ∧
      (dist q.2 (cls q).2 < 2 * R ∨ dist q.2 (-(cls q).2) < 2 * R))
    {p : E2} (hp : ‖p‖ ≤ 4) :
    (((bushOf D p).image fun e => cls (p, e)).card : ℝ) ≤
      67080 * ((bushOf D p).image (arcOf R)).card := by
  let A := (bushOf D p).image (arcOf R)
  let C (a : ℤ × ℤ) := ((bushOf D p).filter fun e => arcOf R e = a).image fun e => cls (p, e)
  have hcover : (bushOf D p).image (fun e => cls (p, e)) ⊆ A.biUnion C := by
    intro j hj
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_biUnion.mpr ⟨arcOf R e, Finset.mem_image_of_mem _ he,
      Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩, rfl⟩⟩
  calc
    _ ≤ ((A.biUnion C).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hcover)
    _ ≤ ∑ a ∈ A, ((C a).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, (67080 : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      exact coarse_classes_in_arc_le hR hRsmall hJ hsep hcls hunit hgeo hp hu
    _ = _ := by simp [A, mul_comm]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.pin_map_fiber_card, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/AngularClasses.lean:114-133, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Labels at one pin are in bijection with their normals, also after
restricting by an arbitrary class map. -/
theorem pin_map_fiber_card {Y : Type*} (D : Finset (E2 × E2))
    (f : E2 × E2 → Y) (p : E2) (y : Y) :
    (D.filter fun q => q.1 = p ∧ f q = y).card =
      ((bushOf D p).filter fun e => f (p, e) = y).card := by
  have heq : (D.filter fun q => q.1 = p ∧ f q = y) =
      ((bushOf D p).filter fun e => f (p, e) = y).image (fun e => (p, e)) := by
    ext q
    constructor
    · intro hq
      obtain ⟨hqD, hqp, hqy⟩ := Finset.mem_filter.mp hq
      have hpair : (p, q.2) = q := Prod.ext hqp.symm rfl
      exact Finset.mem_image.mpr ⟨q.2,
        Finset.mem_filter.mpr ⟨mem_bushOf.mpr (hpair.symm ▸ hqD), hpair.symm ▸ hqy⟩, hpair⟩
    · intro hq
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_filter.mpr ⟨mem_bushOf.mp (Finset.mem_filter.mp he).1,
        rfl, (Finset.mem_filter.mp he).2⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ hh => (Prod.mk.inj hh).2)]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.pin_fiber_global_bounds, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/AngularClasses.lean:174-211, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Global joint balance compares any occupied pin/map fiber to the average
fiber of one fixed reference bush. -/
theorem pin_fiber_global_bounds {Y : Type*} [DecidableEq Y]
    (D : Finset (E2 × E2)) (f : E2 × E2 → Y) {K : ℝ}
    (hbal : Balanced D (fun q => (q.1, f q)) K) (p₀ : E2)
    {q : E2 × E2} (hq : q ∈ D) :
    (((bushOf D p₀).image fun e => f (p₀, e)).card : ℝ) *
        (leafFiber D (fun q => (q.1, f q)) q).card ≤ K * (bushOf D p₀).card ∧
      ((bushOf D p₀).card : ℝ) ≤ K * ((bushOf D p₀).image fun e => f (p₀, e)).card *
        (leafFiber D (fun q => (q.1, f q)) q).card := by
  let E := bushOf D p₀
  let A := E.image fun e => f (p₀, e)
  let w (y : Y) : ℝ := ((E.filter fun e => f (p₀, e) = y).card : ℝ)
  let m : ℝ := (leafFiber D (fun q => (q.1, f q)) q).card
  have hsum : (E.card : ℝ) = ∑ y ∈ A, w y := by
    dsimp only [A, w]
    exact_mod_cast Finset.card_eq_sum_card_image (fun e => f (p₀, e)) E
  have hb (y : Y) (hy : y ∈ A) : w y ≤ K * m ∧ m ≤ K * w y := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    have hh := hbal (p₀, e) (mem_bushOf.mp he) q hq
    have hh' := hbal q hq (p₀, e) (mem_bushOf.mp he)
    have hfib : (leafFiber D (fun q => (q.1, f q)) (p₀, e)).card =
        (E.filter fun u => f (p₀, u) = f (p₀, e)).card := by
      simp only [leafFiber, Prod.mk.injEq]
      dsimp only [E]
      convert pin_map_fiber_card D f p₀ (f (p₀, e)) using 1 <;>
        congr 1 <;> ext z <;> simp only [Finset.mem_filter]
    rw [hfib] at hh hh'
    exact ⟨hh, hh'⟩
  constructor
  · calc
      (A.card : ℝ) * m = ∑ _y ∈ A, m := by simp
      _ ≤ ∑ y ∈ A, K * w y := Finset.sum_le_sum fun y hy => (hb y hy).2
      _ = K * E.card := by rw [hsum, Finset.mul_sum]
  · calc
      (E.card : ℝ) = ∑ y ∈ A, w y := hsum
      _ ≤ ∑ _y ∈ A, K * m := Finset.sum_le_sum fun y hy => (hb y hy).1
      _ = K * A.card * m := by simp; ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.coarse_pin_fiber_mass_global, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/AngularClasses.lean:213-236, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Every occupied coarse pin/class fiber has the mass predicted by the
angular profile of a single reference bush, with an absolute packing loss. -/
theorem coarse_pin_fiber_mass_global {R K : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8)
    (hK : 0 ≤ K) {D J : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2}
    (hJ : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hsep : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → StripSep R j j')
    (hcls : ∀ q ∈ D, cls q ∈ J)
    (hunit : ∀ q ∈ D, ‖q.2‖ = 1)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 32 * R ∧
      (dist q.2 (cls q).2 < 2 * R ∨ dist q.2 (-(cls q).2) < 2 * R))
    (hbal : Balanced D (fun q => (q.1, cls q)) K)
    (p₀ : E2) (hp₀ : ‖p₀‖ ≤ 4) {q : E2 × E2} (hq : q ∈ D) :
    ((bushOf D p₀).card : ℝ) ≤
      67080 * K * ((bushOf D p₀).image (arcOf R)).card *
        (leafFiber D (fun q => (q.1, cls q)) q).card := by
  have hstar := coarse_star_le_arc_count hR hRsmall hJ hsep hcls hunit hgeo hp₀
  have hh := (pin_fiber_global_bounds D cls hbal p₀ hq).2
  calc
    _ ≤ K * ((bushOf D p₀).image fun e => cls (p₀, e)).card *
        (leafFiber D (fun q => (q.1, cls q)) q).card := hh
    _ ≤ K * (67080 * ((bushOf D p₀).image (arcOf R)).card) *
        (leafFiber D (fun q => (q.1, cls q)) q).card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstar hK) (Nat.cast_nonneg _)
    _ = _ := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.coarse_pin_class_min, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/TubeWeights.lean:52-76, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Joint balance supplies the minimum fiber used in the counting estimates. -/
theorem coarse_pin_class_min {R K : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8)
    (hK : 0 < K) {D J : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2}
    (hJ : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hsep : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → StripSep R j j')
    (hcls : ∀ q ∈ D, cls q ∈ J) (hunit : ∀ q ∈ D, ‖q.2‖ = 1)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 32 * R ∧
      (dist q.2 (cls q).2 < 2 * R ∨ dist q.2 (-(cls q).2) < 2 * R))
    (hbal : Balanced D (fun q => (q.1, cls q)) K)
    (p₀ : E2) (hp₀ : ‖p₀‖ ≤ 4) (hne : (bushOf D p₀).Nonempty)
    {p : E2} {j : E2 × E2} (hpj : p ∈ pinsOf D cls j) :
    (bushOf D p₀).card / (67080 * K * ((bushOf D p₀).image (arcOf R)).card) ≤
      (((bushOf D p).filter fun e => cls (p, e) = j).card : ℝ) := by
  obtain ⟨e, he, hce⟩ := mem_pinsOf.mp hpj
  have hh := coarse_pin_fiber_mass_global hR hRsmall hK.le hJ hsep hcls hunit hgeo hbal p₀ hp₀ he
  have hfib : (leafFiber D (fun q => (q.1, cls q)) (p, e)).card =
      ((bushOf D p).filter fun u => cls (p, u) = j).card := by
    simp only [leafFiber, Prod.mk.injEq, hce]
    convert pin_map_fiber_card D cls p j using 1 <;>
      congr 1 <;> ext z <;> simp only [Finset.mem_filter]
  rw [hfib] at hh
  have hA : (0 : ℝ) < ((bushOf D p₀).image (arcOf R)).card :=
    Nat.cast_pos.mpr (hne.image _).card_pos
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hh]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.palBase_gt_one, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/PaletteArithmetic.lean:12-17, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section Palette
variable {r : ℝ} {n : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem palBase_gt_one (hr : 0 < r) (hr1 : r < 1) (hn : 0 < n) : 1 < palBase r n := by
  unfold palBase
  apply Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr hr1
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 < 1 / (n : ℝ) := by positivity
  linarith

end Palette
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.palBase_pow_n, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/PaletteArithmetic.lean:19-24, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section Palette
variable {r : ℝ} {n : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem palBase_pow_n (hr : 0 < r) (hn : 0 < n) : palBase r n ^ (-(n : ℝ)) = r := by
  unfold palBase
  rw [← Real.rpow_mul hr.le]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : -(1 / (n : ℝ)) * -(n : ℝ) = 1 := by field_simp
  rw [h, Real.rpow_one]

end Palette
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.r_le_palScale, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/PaletteArithmetic.lean:35-42, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section Palette
variable {r : ℝ} {n : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem r_le_palScale (hr : 0 < r) (hr1 : r < 1) (hn : 0 < n) {i : ℕ} (hi : i ≤ n) :
    r ≤ palScale r n i := by
  unfold palScale
  calc r = palBase r n ^ (-(n : ℝ)) := (palBase_pow_n hr hn).symm
    _ ≤ palBase r n ^ (-(i : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (palBase_gt_one hr hr1 hn).le (by
          have : (i : ℝ) ≤ n := by exact_mod_cast hi
          linarith)

end Palette
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_class_angle, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyWeights.lean:40-60, lib da2150fe199f.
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

/-- Angular errors in the fine and coarse assignments add, with either
orientation allowed at each step. -/
theorem HighConfig.coarse_class_angle
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) {a : ℕ} (ha : a ≤ n)
    {q : E2 × E2} (hq : q ∈ S) :
    dist q.2 (tb a (cls q)).2 < 2 * palScale r n a ∨
      dist q.2 (-(tb a (cls q)).2) < 2 * palScale r n a := by
  have hf := (H.cls_geo q (H.sub hq)).2
  have hc := (H.tube_geo a ha (cls q) (H.cls_mem q (H.sub hq))).2
  have hrR := r_le_palScale H.fail.r_pos hr1 hn ha
  have hb : r + palScale r n a ≤ 2 * palScale r n a := by linarith
  rcases hf with hf | hf <;> rcases hc with hc | hc
  · exact Or.inl (((dist_triangle _ _ _).trans_lt (add_lt_add hf hc)).trans_le hb)
  · exact Or.inr (((dist_triangle _ _ _).trans_lt (add_lt_add hf hc)).trans_le hb)
  · exact Or.inr (((dist_triangle _ _ _).trans_lt
      (add_lt_add hf (by simpa only [dist_neg_neg] using hc))).trans_le hb)
  · exact Or.inl (((dist_triangle _ _ _).trans_lt
      (add_lt_add hf (by simpa only [dist_neg_neg, neg_neg] using
        (show dist (-(cls q).2) (-(-(tb a (cls q)).2)) < palScale r n a by
          rwa [dist_neg_neg])))).trans_le hb)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.assigned_tube_incidence, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/TubeSecondMoment.lean:11-41, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Transfer a pin incidence through a coarse tube assignment. The width
of the original class remains arbitrary. -/
theorem assigned_tube_incidence {p : E2} {j t : E2 × E2} {ι Δ : ℝ}
    (hp : ‖p‖ ≤ 4) (hj : ‖j.1‖ ≤ 4)
    (hpin : |inner ℝ (p - j.1) j.2| < ι)
    (hoff : |inner ℝ (j.1 - t.1) t.2| < 9 * Δ)
    (hangle : dist j.2 t.2 < Δ ∨ dist j.2 (-t.2) < Δ) :
    |inner ℝ (p - t.1) t.2| < ι + 17 * Δ := by
  have hnorm : ‖p - j.1‖ ≤ 8 := (norm_sub_le _ _).trans (by linarith)
  have hperturb : ∀ e : E2, |inner ℝ (p - j.1) e| < ι → ‖t.2 - e‖ < Δ →
      |inner ℝ (p - j.1) t.2| < ι + 8 * Δ := by
    intro e he hd
    have hh : |inner ℝ (p - j.1) (t.2 - e)| < 8 * Δ := by
      calc
        _ ≤ ‖p - j.1‖ * ‖t.2 - e‖ := abs_real_inner_le_norm _ _
        _ ≤ 8 * ‖t.2 - e‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
        _ < 8 * Δ := by linarith
    have heq : inner ℝ (p - j.1) t.2 =
        inner ℝ (p - j.1) e + inner ℝ (p - j.1) (t.2 - e) := by
      rw [inner_sub_right]
      ring
    rw [heq]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hfirst : |inner ℝ (p - j.1) t.2| < ι + 8 * Δ := by
    rcases hangle with ha | ha
    · exact hperturb j.2 hpin (by simpa only [← dist_eq_norm, dist_comm] using ha)
    · exact hperturb (-j.2) (by simpa only [inner_neg_right, abs_neg] using hpin)
        (by simpa only [dist_eq_norm, sub_neg_eq_add, add_comm] using ha)
  have heq : p - t.1 = (p - j.1) + (j.1 - t.1) := by abel
  rw [heq, inner_add_left]
  exact (abs_add_le _ _).trans_lt (by linarith)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_class_incidence, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyGeometry.lean:101-116, lib da2150fe199f.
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

/-- The two assignments, first to a fine line and then to an `a`-tube,
give width `26 palScale a` on the original pins. -/
theorem HighConfig.coarse_class_incidence
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) {a : ℕ} (ha : a ≤ n)
    {q : E2 × E2} (hq : q ∈ S) :
    |inner ℝ (q.1 - (tb a (cls q)).1) (tb a (cls q)).2| < 26 * palScale r n a := by
  have hqD := H.sub hq
  have hc := H.cls_mem q hqD
  have hgeo := H.tube_geo a ha (cls q) hc
  have hh := Columns.assigned_tube_incidence
    (H.fail.P_norm q.1 (H.fail.D_mem q hqD).1)
    (H.fail.P_norm (cls q).1 (H.fail.D_mem (cls q) (H.lines_sub hc)).1)
    (H.cls_geo q hqD).1 hgeo.1 hgeo.2
  have hrR := r_le_palScale H.fail.r_pos hr1 hn ha
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.palBase_pos, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/PaletteArithmetic.lean:10-10, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section Palette
variable {r : ℝ} {n : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem palBase_pos (hr : 0 < r) : 0 < palBase r n := Real.rpow_pos_of_pos hr _

end Palette
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

end WZAdaptation
