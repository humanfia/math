-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part29.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part28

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
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.exists_fin_cover, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/ChartedEndgame.lean:83-95, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), ChartedEndgame.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A finite set of centres, enumerated, covers what its balls cover. -/
lemma exists_fin_cover {δ : ℝ} (Z : Finset ℝ) (A : Set ℝ)
    (hA : ∀ a ∈ A, ∃ c ∈ Z, |a - c| ≤ δ) :
    ∃ (m : ℕ) (cc : Fin m → ℝ), A ⊆ (⋃ j, closedBall (cc j) δ) ∧ m = Z.card := by
  refine ⟨Z.card, fun j => Z.orderEmbOfFin rfl j, ?_, rfl⟩
  intro a ha
  obtain ⟨c, hc, hac⟩ := hA a ha
  have hcr : c ∈ Set.range (Z.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hc
  obtain ⟨j, hj⟩ := hcr
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  rw [mem_closedBall, Real.dist_eq]
  simpa [hj] using hac

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.near_four, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/ChartedEndgame.lean:67-81, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), ChartedEndgame.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A point within `4δ` of `y` is within `δ` of one of four fixed points. -/
lemma near_four {δ y z : ℝ} (_hδ : 0 < δ) (h : |z - y| ≤ 4 * δ) :
    ∃ c ∈ ({y - 3 * δ, y - δ, y + δ, y + 3 * δ} : Finset ℝ), |z - c| ≤ δ := by
  rw [abs_le] at h
  by_cases h1 : z - y ≤ -2 * δ
  · refine ⟨y - 3 * δ, by simp, ?_⟩
    rw [abs_le]; constructor <;> linarith
  by_cases h2 : z - y ≤ 0
  · refine ⟨y - δ, by simp, ?_⟩
    rw [abs_le]; constructor <;> linarith
  by_cases h3 : z - y ≤ 2 * δ
  · refine ⟨y + δ, by simp, ?_⟩
    rw [abs_le]; constructor <;> linarith
  · refine ⟨y + 3 * δ, by simp, ?_⟩
    rw [abs_le]; constructor <;> linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.rd2, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Rounding.lean:17-18, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Rounding.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Coordinatewise rounding of a point of the plane `ℝ × ℝ`. -/
noncomputable def rd2 (δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (rd δ p.1, rd δ p.2)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.rd2_injOn, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/ChartedEndgame.lean:20-41, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), ChartedEndgame.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma rd2_injOn {δ : ℝ} (hδ : 0 < δ) {W : Finset (ℝ × ℝ)}
    (hsep : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → δ ≤ dist w w') :
    Set.InjOn (rd2 δ) (W : Set (ℝ × ℝ)) := by
  intro w hw w' hw' he
  by_contra hne
  have h := hsep w hw w' hw' hne
  have h1 : rd δ w.1 = rd δ w'.1 := congrArg Prod.fst he
  have h2 : rd δ w.2 = rd δ w'.2 := congrArg Prod.snd he
  have a1 := rd_le hδ w.1
  have a2 := lt_rd_add hδ w.1
  have a3 := rd_le hδ w'.1
  have a4 := lt_rd_add hδ w'.1
  have b1 := rd_le hδ w.2
  have b2 := lt_rd_add hδ w.2
  have b3 := rd_le hδ w'.2
  have b4 := lt_rd_add hδ w'.2
  have d1 : dist w.1 w'.1 < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have d2 : dist w.2 w'.2 < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have : dist w w' < δ := by rw [Prod.dist_eq]; exact max_lt d1 d2
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.rd_sep, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Rounding.lean:44-53, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Rounding.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma rd_sep {δ : ℝ} (hδ : 0 < δ) {x y : ℝ} (h : rd δ x ≠ rd δ y) :
    δ ≤ dist (rd δ x) (rd δ y) := by
  have hne : ⌊x / δ⌋ ≠ ⌊y / δ⌋ := by
    intro he
    exact h (by simp only [rd, he])
  rw [Real.dist_eq, rd, rd, ← sub_mul, abs_mul, abs_of_pos hδ]
  have : (1 : ℝ) ≤ |((⌊x / δ⌋ : ℤ) : ℝ) - ((⌊y / δ⌋ : ℤ) : ℝ)| := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.charted_endgame, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/ChartedEndgame.lean:97-278, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), ChartedEndgame.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem charted_endgame {δ F K γ β : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hK : 1 ≤ K)
    (hγ : 0 ≤ γ)
    (W : Finset (ℝ × ℝ)) (hWne : W.Nonempty)
    (hWb : ∀ w ∈ W, |w.1| ≤ 7 / 2 ∧ |w.2| ≤ 7 / 2)
    (hWsep : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → δ ≤ dist w w')
    (Y0 Y1 : Finset ℝ) (hY0 : (Y0.card : ℝ) ≤ F) (hY1 : (Y1.card : ℝ) ≤ F)
    (hW0 : ∀ w ∈ W, ∃ y ∈ Y0, |w.1 - y| ≤ δ) (hW1 : ∀ w ∈ W, ∃ y ∈ Y1, |w.2 - y| ≤ δ)
    (hsq : ∀ x y ρ : ℝ, δ ≤ ρ →
      ((W.filter (fun w => |w.1 - x| ≤ ρ ∧ |w.2 - y| ≤ ρ)).card : ℝ) ≤
        K * ρ ^ γ * W.card)
    (hWbig : F ^ 2 ≤ K * W.card)
    (T : Finset ℝ) (hTne : T.Nonempty) (hT01 : ∀ t ∈ T, t ∈ Icc (0 : ℝ) 1)
    (hTfr : ∀ x ρ : ℝ, δ ≤ ρ →
      ((T.filter (fun t => dist t x ≤ ρ)).card : ℝ) ≤ K * ρ ^ β * T.card)
    (Wt : ℝ → Finset (ℝ × ℝ)) (hWt : ∀ t ∈ T, Wt t ⊆ W)
    (hWtbig : ∀ t ∈ T, (W.card : ℝ) ≤ K * (Wt t).card)
    (Yt : ℝ → Finset ℝ) (hYt : ∀ t ∈ T, ((Yt t).card : ℝ) ≤ F)
    (hcov : ∀ t ∈ T, ∀ w ∈ Wt t, ∃ y ∈ Yt t, |w.1 + t * w.2 - y| ≤ 2 * δ) :
    ∃ (G : Set (ℝ × ℝ)) (S : Set ℝ), G.Finite ∧ G.Nonempty ∧ S.Finite ∧ S.Nonempty ∧
      (∀ p ∈ G, |p.1| ≤ 4 ∧ |p.2| ≤ 4) ∧
      (∀ x y ρ : ℝ, δ ≤ ρ →
        ({p ∈ G | dist p.1 x ≤ ρ ∧ dist p.2 y ≤ ρ}.ncard : ℝ) ≤
          (K * 2 ^ γ) * ρ ^ γ * G.ncard) ∧
      (∀ x ρ : ℝ, δ ≤ ρ → ((S ∩ closedBall x ρ).ncard : ℝ) ≤ K * ρ ^ β * S.ncard) ∧
      (∀ t ∈ S, t ∈ Icc (0 : ℝ) 1) ∧
      (∀ a ∈ Prod.fst '' G, ∀ a' ∈ Prod.fst '' G, a ≠ a' → δ ≤ dist a a') ∧
      (∀ a ∈ Prod.snd '' G, ∀ a' ∈ Prod.snd '' G, a ≠ a' → δ ≤ dist a a') ∧
      ((Prod.fst '' G).ncard : ℝ) ≤ 3 * F ∧ ((Prod.snd '' G).ncard : ℝ) ≤ 3 * F ∧
      F ^ 2 ≤ K * G.ncard ∧
      (∀ t ∈ S, ∃ H : Set (ℝ × ℝ), H ⊆ G ∧ (G.ncard : ℝ) ≤ K * H.ncard ∧
        ∃ (m : ℕ) (cc : Fin m → ℝ),
          (fun p : ℝ × ℝ => p.1 + t * p.2) '' H ⊆ (⋃ j, closedBall (cc j) δ) ∧
          (m : ℝ) ≤ 4 * F) := by
  classical
  have hinj := rd2_injOn hδ hWsep
  set GF : Finset (ℝ × ℝ) := W.image (rd2 δ) with hGF
  have hGcard : GF.card = W.card := Finset.card_image_of_injOn hinj
  have hGn : ((GF : Set (ℝ × ℝ)).ncard : ℝ) = W.card := by
    rw [Set.ncard_coe_finset, hGcard]
  have hfst : Prod.fst '' (GF : Set (ℝ × ℝ)) =
      ((W.image (fun w => rd δ w.1) : Finset ℝ) : Set ℝ) := by
    ext a
    simp only [GF, Finset.coe_image, Set.mem_image, Finset.mem_coe, rd2]
    constructor
    · rintro ⟨p, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  have hsnd : Prod.snd '' (GF : Set (ℝ × ℝ)) =
      ((W.image (fun w => rd δ w.2) : Finset ℝ) : Set ℝ) := by
    ext a
    simp only [GF, Finset.coe_image, Set.mem_image, Finset.mem_coe, rd2]
    constructor
    · rintro ⟨p, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  refine ⟨(GF : Set (ℝ × ℝ)), (T : Set ℝ), Finset.finite_toSet _, ?_,
    Finset.finite_toSet _, Finset.coe_nonempty.mpr hTne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact Finset.coe_nonempty.mpr (hWne.image _)
  · -- coordinates bounded by 4
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨h1, h2⟩ := hWb w hw
    have e1 := abs_rd_le hδ w.1
    have e2 := abs_rd_le hδ w.2
    exact ⟨by simp only [rd2]; linarith, by simp only [rd2]; linarith⟩
  · -- square Frostman
    intro x y ρ hρ
    have hρ0 : 0 < ρ := hδ.trans_le hρ
    have hsub : {p ∈ (GF : Set (ℝ × ℝ)) | dist p.1 x ≤ ρ ∧ dist p.2 y ≤ ρ} ⊆
        (((W.filter (fun w => |w.1 - x| ≤ ρ + δ ∧ |w.2 - y| ≤ ρ + δ)).image (rd2 δ) :
          Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
      rintro p ⟨hp, hpx, hpy⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, ?_, ?_⟩, rfl⟩)
      · have := abs_sub_rd_lt hδ w.1
        rw [Real.dist_eq] at hpx
        simp only [rd2] at hpx
        calc |w.1 - x| = |(w.1 - rd δ w.1) + (rd δ w.1 - x)| := by ring_nf
          _ ≤ |w.1 - rd δ w.1| + |rd δ w.1 - x| := abs_add_le _ _
          _ ≤ ρ + δ := by linarith
      · have := abs_sub_rd_lt hδ w.2
        rw [Real.dist_eq] at hpy
        simp only [rd2] at hpy
        calc |w.2 - y| = |(w.2 - rd δ w.2) + (rd δ w.2 - y)| := by ring_nf
          _ ≤ |w.2 - rd δ w.2| + |rd δ w.2 - y| := abs_add_le _ _
          _ ≤ ρ + δ := by linarith
    have h1 : ({p ∈ (GF : Set (ℝ × ℝ)) | dist p.1 x ≤ ρ ∧ dist p.2 y ≤ ρ}.ncard : ℝ) ≤
        ((W.filter (fun w => |w.1 - x| ≤ ρ + δ ∧ |w.2 - y| ≤ ρ + δ)).card : ℝ) := by
      have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at this
      exact_mod_cast this.trans Finset.card_image_le
    have h2 := hsq x y (ρ + δ) (by linarith)
    have h3 : (ρ + δ) ^ γ ≤ 2 ^ γ * ρ ^ γ := by
      rw [← Real.mul_rpow (by norm_num) hρ0.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hγ
    rw [hGn]
    have hK0 : 0 ≤ K := by linarith
    have hW0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
    calc _ ≤ _ := h1
      _ ≤ K * (ρ + δ) ^ γ * W.card := h2
      _ ≤ K * (2 ^ γ * ρ ^ γ) * W.card := by gcongr
      _ = K * 2 ^ γ * ρ ^ γ * W.card := by ring
  · -- Frostman of the slopes
    intro x ρ hρ
    have hset : (T : Set ℝ) ∩ closedBall x ρ =
        ((T.filter (fun t => dist t x ≤ ρ) : Finset ℝ) : Set ℝ) := by
      ext t; simp [mem_closedBall]
    rw [hset, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact hTfr x ρ hρ
  · intro t ht; exact hT01 t (Finset.mem_coe.mp ht)
  · rw [hfst]
    intro a ha a' ha' hne
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨w', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha')
    exact rd_sep hδ hne
  · rw [hsnd]
    intro a ha a' ha' hne
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨w', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha')
    exact rd_sep hδ hne
  · rw [hfst, Set.ncard_coe_finset]
    have := card_rd_image_le hδ (W := W) (fun w => w.1) Y0 hW0
    have : ((W.image (fun w => rd δ w.1)).card : ℝ) ≤ 3 * (Y0.card : ℝ) := by
      exact_mod_cast this
    linarith
  · rw [hsnd, Set.ncard_coe_finset]
    have := card_rd_image_le hδ (W := W) (fun w => w.2) Y1 hW1
    have : ((W.image (fun w => rd δ w.2)).card : ℝ) ≤ 3 * (Y1.card : ℝ) := by
      exact_mod_cast this
    linarith
  · rw [hGn]; exact hWbig
  · intro t ht
    have ht' : t ∈ T := Finset.mem_coe.mp ht
    obtain ⟨ht0, ht1⟩ := hT01 t ht'
    have hinjt : Set.InjOn (rd2 δ) ((Wt t : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) :=
      hinj.mono (by exact_mod_cast hWt t ht')
    refine ⟨(((Wt t).image (rd2 δ) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)), ?_, ?_, ?_⟩
    · exact Finset.coe_subset.mpr (Finset.image_subset_image (hWt t ht'))
    · rw [Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinjt,
        hGcard]
      exact hWtbig t ht'
    · set Z : Finset ℝ := (Yt t).biUnion
        (fun y => ({y - 3 * δ, y - δ, y + δ, y + 3 * δ} : Finset ℝ)) with hZ
      obtain ⟨m, cc, hcc, hm⟩ := exists_fin_cover (δ := δ) Z
        ((fun p : ℝ × ℝ => p.1 + t * p.2) ''
          (((Wt t).image (rd2 δ) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) (by
          rintro a ⟨p, hp, rfl⟩
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
          obtain ⟨y, hy, hwy⟩ := hcov t ht' w hw
          have e1 := abs_sub_rd_lt hδ w.1
          have e2 := abs_sub_rd_lt hδ w.2
          have hnear : |(rd2 δ w).1 + t * (rd2 δ w).2 - y| ≤ 4 * δ := by
            simp only [rd2]
            have ht2 : |t * (rd δ w.2 - w.2)| ≤ δ := by
              rw [abs_mul, abs_of_nonneg ht0]
              have : |rd δ w.2 - w.2| ≤ δ := by
                rw [abs_sub_comm]; exact e2.le
              nlinarith [abs_nonneg (rd δ w.2 - w.2)]
            have e1' : |rd δ w.1 - w.1| ≤ δ := by rw [abs_sub_comm]; exact e1.le
            calc |rd δ w.1 + t * rd δ w.2 - y|
                = |(rd δ w.1 - w.1) + t * (rd δ w.2 - w.2) + (w.1 + t * w.2 - y)| := by
                  ring_nf
              _ ≤ |(rd δ w.1 - w.1) + t * (rd δ w.2 - w.2)| + |w.1 + t * w.2 - y| :=
                  abs_add_le _ _
              _ ≤ |rd δ w.1 - w.1| + |t * (rd δ w.2 - w.2)| + |w.1 + t * w.2 - y| := by
                  gcongr; exact abs_add_le _ _
              _ ≤ 4 * δ := by linarith
          obtain ⟨c, hc, hzc⟩ := near_four hδ hnear
          exact ⟨c, Finset.mem_biUnion.mpr ⟨y, hy, hc⟩, hzc⟩)
      refine ⟨m, cc, hcc, ?_⟩
      have hZc : Z.card ≤ 4 * (Yt t).card := by
        calc Z.card ≤ ∑ y ∈ Yt t, ({y - 3 * δ, y - δ, y + δ, y + 3 * δ} : Finset ℝ).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _y ∈ Yt t, 4 := by
              apply Finset.sum_le_sum
              intro y _
              exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                  ((Finset.card_insert_le _ _).trans (by simp)))))
          _ = 4 * (Yt t).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hm]
      have : (Z.card : ℝ) ≤ 4 * ((Yt t).card : ℝ) := by exact_mod_cast hZc
      linarith [hYt t ht']

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.region_cover, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Charts.lean:51-58, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Charts.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma region_cover (τ : ℝ) : ∃ c : Fin 4, region c τ := by
  by_cases h0 : τ < 0
  · exact ⟨3, h0⟩
  by_cases h1 : τ ≤ 1 / 2
  · exact ⟨0, le_of_not_gt h0, h1⟩
  by_cases h2 : τ ≤ 1
  · exact ⟨1, lt_of_not_ge h1, h2⟩
  · exact ⟨2, lt_of_not_ge h2⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.exists_popular_chart, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Charts.lean:208-230, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Charts.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Some chart holds at least a quarter of a finite set of positions. -/
lemma exists_popular_chart (X : Finset ℝ) :
    ∃ c : Fin 4, (X.card : ℝ) ≤ 4 * ((X.filter (fun τ => region c τ)).card : ℝ) := by
  classical
  have hsub : X ⊆ Finset.univ.biUnion (fun c : Fin 4 => X.filter (fun τ => region c τ)) := by
    intro τ hτ
    obtain ⟨c, hc⟩ := region_cover τ
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hτ, hc⟩⟩
  have hsum : X.card ≤ ∑ c : Fin 4, (X.filter (fun τ => region c τ)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  by_contra hcon
  push Not at hcon
  have : ∀ c : Fin 4, 4 * (X.filter (fun τ => region c τ)).card < X.card := by
    intro c
    have := hcon c
    exact_mod_cast this
  have h4 : 4 * ∑ c : Fin 4, (X.filter (fun τ => region c τ)).card < 4 * X.card := by
    rw [Finset.mul_sum]
    calc ∑ c : Fin 4, 4 * (X.filter (fun τ => region c τ)).card
        < ∑ _c : Fin 4, X.card := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          (fun c _ => this c)
      _ = 4 * X.card := by simp
  omega

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.positions_endgame, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Charts.lean:232-431, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Charts.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem positions_endgame {δ F K γ β B : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hK : 1 ≤ K)
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hB : 1 ≤ B)
    (W : Finset (ℝ × ℝ)) (hWne : W.Nonempty)
    (hWb : ∀ w ∈ W, |w.1| ≤ 7 / 2 ∧ |w.2| ≤ 7 / 2)
    (hWsep : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → δ ≤ dist w w')
    (Y0 Y1 : Finset ℝ) (hY0 : (Y0.card : ℝ) ≤ F) (hY1 : (Y1.card : ℝ) ≤ F)
    (hW0 : ∀ w ∈ W, ∃ y ∈ Y0, |w.1 - y| ≤ δ) (hW1 : ∀ w ∈ W, ∃ y ∈ Y1, |w.2 - y| ≤ δ)
    (hsq : ∀ x y ρ : ℝ, δ ≤ ρ →
      ((W.filter (fun w => |w.1 - x| ≤ ρ ∧ |w.2 - y| ≤ ρ)).card : ℝ) ≤
        K * ρ ^ γ * W.card)
    (hWbig : F ^ 2 ≤ K * W.card)
    (X : Finset ℝ) (hXne : X.Nonempty) (hXB : ∀ τ ∈ X, |τ| ≤ B)
    (hXfr : ∀ x ρ : ℝ, δ ≤ ρ →
      ((X.filter (fun τ => dist τ x ≤ ρ)).card : ℝ) ≤ K * ρ ^ β * X.card)
    (Wx : ℝ → Finset (ℝ × ℝ)) (hWx : ∀ τ ∈ X, Wx τ ⊆ W)
    (hWxbig : ∀ τ ∈ X, (W.card : ℝ) ≤ K * (Wx τ).card)
    (Yx : ℝ → Finset ℝ) (hYx : ∀ τ ∈ X, ((Yx τ).card : ℝ) ≤ F)
    (hcovx : ∀ τ ∈ X, ∀ w ∈ Wx τ, ∃ y ∈ Yx τ, |hgt w τ - y| ≤ δ) :
    ∃ (G : Set (ℝ × ℝ)) (S : Set ℝ), G.Finite ∧ G.Nonempty ∧ S.Finite ∧ S.Nonempty ∧
      (∀ p ∈ G, |p.1| ≤ 4 ∧ |p.2| ≤ 4) ∧
      (∀ x y ρ : ℝ, δ ≤ ρ →
        ({p ∈ G | dist p.1 x ≤ ρ ∧ dist p.2 y ≤ ρ}.ncard : ℝ) ≤
          ((4 * K * (2 * (1 + B) ^ 2) ^ β) * 2 ^ γ) * ρ ^ γ * G.ncard) ∧
      (∀ x ρ : ℝ, δ ≤ ρ → ((S ∩ closedBall x ρ).ncard : ℝ) ≤
          (4 * K * (2 * (1 + B) ^ 2) ^ β) * ρ ^ β * S.ncard) ∧
      (∀ t ∈ S, t ∈ Icc (0 : ℝ) 1) ∧
      (∀ a ∈ Prod.fst '' G, ∀ a' ∈ Prod.fst '' G, a ≠ a' → δ ≤ dist a a') ∧
      (∀ a ∈ Prod.snd '' G, ∀ a' ∈ Prod.snd '' G, a ≠ a' → δ ≤ dist a a') ∧
      ((Prod.fst '' G).ncard : ℝ) ≤ 3 * F ∧ ((Prod.snd '' G).ncard : ℝ) ≤ 3 * F ∧
      F ^ 2 ≤ (4 * K * (2 * (1 + B) ^ 2) ^ β) * G.ncard ∧
      (∀ t ∈ S, ∃ H : Set (ℝ × ℝ), H ⊆ G ∧
        (G.ncard : ℝ) ≤ (4 * K * (2 * (1 + B) ^ 2) ^ β) * H.ncard ∧
        ∃ (m : ℕ) (cc : Fin m → ℝ),
          (fun p : ℝ × ℝ => p.1 + t * p.2) '' H ⊆ (⋃ j, closedBall (cc j) δ) ∧
          (m : ℝ) ≤ 4 * F) := by
  classical
  set K₁ : ℝ := 4 * K * (2 * (1 + B) ^ 2) ^ β with hK₁
  have hBB : (1 : ℝ) ≤ 2 * (1 + B) ^ 2 := by nlinarith
  have hpow : (1 : ℝ) ≤ (2 * (1 + B) ^ 2) ^ β := Real.one_le_rpow hBB hβ
  have hKK₁ : K ≤ K₁ := by
    rw [hK₁]; nlinarith
  have hK₁1 : 1 ≤ K₁ := hK.trans hKK₁
  obtain ⟨c, hc⟩ := exists_popular_chart X
  set Xc : Finset ℝ := X.filter (fun τ => region c τ) with hXc
  have hXcne : Xc.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.card_empty, Nat.cast_zero, mul_zero] at hc
    have : (0 : ℝ) < X.card := by exact_mod_cast hXne.card_pos
    linarith
  have hXcX : Xc ⊆ X := Finset.filter_subset _ _
  have hXcreg : ∀ τ ∈ Xc, region c τ := fun τ hτ => (Finset.mem_filter.mp hτ).2
  have hslope_inj : Set.InjOn (chartSlope c) (Xc : Set ℝ) := by
    intro τ hτ τ' hτ' he
    have := chartSlope_dist c hB (hXcreg τ hτ) (hXcreg τ' hτ') (hXB τ (hXcX hτ))
      (hXB τ' (hXcX hτ'))
    rw [he, sub_self, abs_zero, mul_zero] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  set T : Finset ℝ := Xc.image (chartSlope c) with hT
  have hTcard : T.card = Xc.card := Finset.card_image_of_injOn hslope_inj
  -- the column of a slope
  have hpre : ∀ t ∈ T, ∃ τ ∈ Xc, chartSlope c τ = t := fun t ht => Finset.mem_image.mp ht
  let g : ℝ → ℝ := fun t => if h : ∃ τ ∈ Xc, chartSlope c τ = t then Classical.choose h else 0
  have hg : ∀ t ∈ T, g t ∈ Xc ∧ chartSlope c (g t) = t := by
    intro t ht
    have h := hpre t ht
    simp only [g, dif_pos h]
    exact Classical.choose_spec h
  set W' : Finset (ℝ × ℝ) := W.image (chartMap c) with hW'
  have hW'card : W'.card = W.card :=
    Finset.card_image_of_injective _ (chartMap_injective c)
  obtain ⟨Z0, Z1, hZ0, hZ1, hWZ0, hWZ1⟩ := chartMap_fibers c (δ := δ) W Y0 Y1 hY0 hY1 hW0 hW1
  have key := charted_endgame (K := K₁) (γ := γ) (β := β) (F := F) hδ hδ2 hK₁1 hγ W'
    (hWne.image _)
    (by
      intro w' hw'
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
      exact chartMap_bound c (hWb w hw))
    (by
      intro w' hw' w'' hw'' hne
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw''
      rw [chartMap_dist]
      exact hWsep w hw v hv (fun h => hne (by rw [h])))
    Z0 Z1 hZ0 hZ1
    (by
      intro w' hw'
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
      exact hWZ0 w hw)
    (by
      intro w' hw'
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
      exact hWZ1 w hw)
    (by
      intro x y ρ hρ
      obtain ⟨x', y', hxy⟩ := chartMap_square c x y ρ
      have hfil : W'.filter (fun w => |w.1 - x| ≤ ρ ∧ |w.2 - y| ≤ ρ) =
          (W.filter (fun w => |w.1 - x'| ≤ ρ ∧ |w.2 - y'| ≤ ρ)).image (chartMap c) := by
        rw [hW']
        ext z
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hz⟩
          exact ⟨w, ⟨hw, (hxy w).mp hz⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hz⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, (hxy w).mpr hz⟩
      rw [hfil, Finset.card_image_of_injective _ (chartMap_injective c), hW'card]
      have hρ0 : 0 ≤ ρ ^ γ := Real.rpow_nonneg (hδ.le.trans hρ) _
      calc _ ≤ K * ρ ^ γ * W.card := hsq x' y' ρ hρ
        _ ≤ K₁ * ρ ^ γ * W.card := by gcongr)
    (by rw [hW'card]; linarith [mul_le_mul_of_nonneg_right hKK₁ (Nat.cast_nonneg (α := ℝ) W.card)])
    T (hXcne.image _)
    (by
      intro t ht
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp ht
      exact chartSlope_mem c (hXcreg τ hτ))
    (by
      intro x ρ hρ
      have hρ0 : 0 < ρ := hδ.trans_le hρ
      rw [hTcard]
      have hsub : T.filter (fun t => dist t x ≤ ρ) ⊆
          (Xc.filter (fun τ => dist (chartSlope c τ) x ≤ ρ)).image (chartSlope c) := by
        intro t ht
        obtain ⟨htT, htx⟩ := Finset.mem_filter.mp ht
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp htT
        exact Finset.mem_image.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ, htx⟩, rfl⟩
      have h1 : ((T.filter (fun t => dist t x ≤ ρ)).card : ℝ) ≤
          ((Xc.filter (fun τ => dist (chartSlope c τ) x ≤ ρ)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
      by_cases hemp : (Xc.filter (fun τ => dist (chartSlope c τ) x ≤ ρ)).Nonempty
      · obtain ⟨τ₀, hτ₀⟩ := hemp
        obtain ⟨hτ₀X, hτ₀x⟩ := Finset.mem_filter.mp hτ₀
        have hsub2 : Xc.filter (fun τ => dist (chartSlope c τ) x ≤ ρ) ⊆
            X.filter (fun τ => dist τ τ₀ ≤ 2 * (1 + B) ^ 2 * ρ) := by
          intro τ hτ
          obtain ⟨hτX, hτx⟩ := Finset.mem_filter.mp hτ
          refine Finset.mem_filter.mpr ⟨hXcX hτX, ?_⟩
          have hd := chartSlope_dist c hB (hXcreg τ hτX) (hXcreg τ₀ hτ₀X) (hXB τ (hXcX hτX))
            (hXB τ₀ (hXcX hτ₀X))
          rw [Real.dist_eq] at hτx hτ₀x ⊢
          have : |chartSlope c τ - chartSlope c τ₀| ≤ 2 * ρ := by
            calc |chartSlope c τ - chartSlope c τ₀|
                = |(chartSlope c τ - x) - (chartSlope c τ₀ - x)| := by ring_nf
              _ ≤ |chartSlope c τ - x| + |chartSlope c τ₀ - x| := abs_sub _ _
              _ ≤ 2 * ρ := by linarith
          have hBp : 0 ≤ (1 + B) ^ 2 := by positivity
          nlinarith
        have h2 : ((Xc.filter (fun τ => dist (chartSlope c τ) x ≤ ρ)).card : ℝ) ≤
            ((X.filter (fun τ => dist τ τ₀ ≤ 2 * (1 + B) ^ 2 * ρ)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub2
        have hρ' : δ ≤ 2 * (1 + B) ^ 2 * ρ := by nlinarith
        have h3 := hXfr τ₀ (2 * (1 + B) ^ 2 * ρ) hρ'
        have h4 : (2 * (1 + B) ^ 2 * ρ) ^ β = (2 * (1 + B) ^ 2) ^ β * ρ ^ β :=
          Real.mul_rpow (by positivity) hρ0.le
        rw [h4] at h3
        have hXc4 : (X.card : ℝ) ≤ 4 * (Xc.card : ℝ) := hc
        have hρb : 0 ≤ ρ ^ β := Real.rpow_nonneg hρ0.le _
        have hK0 : 0 ≤ K := by linarith
        calc ((T.filter (fun t => dist t x ≤ ρ)).card : ℝ)
            ≤ K * ((2 * (1 + B) ^ 2) ^ β * ρ ^ β) * X.card := h1.trans (h2.trans h3)
          _ ≤ K * ((2 * (1 + B) ^ 2) ^ β * ρ ^ β) * (4 * Xc.card) := by gcongr
          _ = K₁ * ρ ^ β * Xc.card := by rw [hK₁]; ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.card_empty, Nat.cast_zero] at h1
        have : 0 ≤ K₁ * ρ ^ β * (Xc.card : ℝ) := by
          have := Real.rpow_nonneg hρ0.le β
          positivity
        linarith)
    (fun t => (Wx (g t)).image (chartMap c))
    (by
      intro t ht
      exact Finset.image_subset_image (hWx (g t) (hXcX (hg t ht).1)))
    (by
      intro t ht
      rw [hW'card, Finset.card_image_of_injective _ (chartMap_injective c)]
      have h1 := hWxbig (g t) (hXcX (hg t ht).1)
      have : K * ((Wx (g t)).card : ℝ) ≤ K₁ * ((Wx (g t)).card : ℝ) :=
        mul_le_mul_of_nonneg_right hKK₁ (Nat.cast_nonneg _)
      linarith)
    (fun t => (Yx (g t)).image (fun y => y / chartScale c (g t)))
    (by
      intro t ht
      exact le_trans (by exact_mod_cast Finset.card_image_le) (hYx (g t) (hXcX (hg t ht).1)))
    (by
      intro t ht w' hw'
      obtain ⟨hgX, hgs⟩ := hg t ht
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
      obtain ⟨y, hy, hwy⟩ := hcovx (g t) (hXcX hgX) w hw
      refine ⟨y / chartScale c (g t), Finset.mem_image_of_mem _ hy, ?_⟩
      have hreg := hXcreg (g t) hgX
      have hlam := chartScale_ge c hreg
      have hlam0 : 0 < chartScale c (g t) := by linarith
      have hid := chart_identity c hreg w
      rw [hgs] at hid
      have e : (chartMap c w).1 + t * (chartMap c w).2 - y / chartScale c (g t) =
          (hgt w (g t) - y) / chartScale c (g t) := by
        rw [hid]; field_simp
      rw [e, abs_div, abs_of_pos hlam0, div_le_iff₀ hlam0]
      nlinarith)
  exact key

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.rpow_neg_logratio, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Endgame.lean:19-25, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Endgame.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma rpow_neg_logratio {δ F : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hF : 0 < F) :
    δ ^ (-(Real.log F / Real.log δ⁻¹)) = F := by
  have hl : 0 < Real.log δ⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hδ, hδ1⟩)
  rw [Real.rpow_def_of_pos hδ, Real.log_inv] at *
  have hl' : Real.log δ ≠ 0 := by linarith
  rw [show Real.log δ * -(Real.log F / -Real.log δ) = Real.log F by field_simp]
  exact Real.exp_log hF

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.graph_data_of_tube, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Endgame.lean:27-133, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Endgame.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem graph_data_of_tube {δ ζ e b β F K B : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (_hζ : 0 < ζ) (hb : 0 < b) (hβ : 0 ≤ β) (hB : 1 ≤ B) (hK : 1 ≤ K) (hF : 1 ≤ F)
    (hFe : F ≤ δ ^ (-(1 - e)))
    (hloss : (4 * K * (2 * (1 + B) ^ 2) ^ β) * 2 ^ (1 + b) ≤ δ ^ (-ζ))
    (h4 : 4 ≤ δ ^ (-(ζ / 2)))
    (W : Finset (ℝ × ℝ)) (hWne : W.Nonempty)
    (hWb : ∀ w ∈ W, |w.1| ≤ 7 / 2 ∧ |w.2| ≤ 7 / 2)
    (hWsep : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → δ ≤ dist w w')
    (Y0 Y1 : Finset ℝ) (hY0 : (Y0.card : ℝ) ≤ F) (hY1 : (Y1.card : ℝ) ≤ F)
    (hW0 : ∀ w ∈ W, ∃ y ∈ Y0, |w.1 - y| ≤ δ) (hW1 : ∀ w ∈ W, ∃ y ∈ Y1, |w.2 - y| ≤ δ)
    (hsq : ∀ x y ρ : ℝ, δ ≤ ρ →
      ((W.filter (fun w => |w.1 - x| ≤ ρ ∧ |w.2 - y| ≤ ρ)).card : ℝ) ≤
        K * ρ ^ (1 + b) * W.card)
    (hWbig : F ^ 2 ≤ K * W.card)
    (X : Finset ℝ) (hXne : X.Nonempty) (hXB : ∀ τ ∈ X, |τ| ≤ B)
    (hXfr : ∀ x ρ : ℝ, δ ≤ ρ →
      ((X.filter (fun τ => dist τ x ≤ ρ)).card : ℝ) ≤ K * ρ ^ β * X.card)
    (Wx : ℝ → Finset (ℝ × ℝ)) (hWx : ∀ τ ∈ X, Wx τ ⊆ W)
    (hWxbig : ∀ τ ∈ X, (W.card : ℝ) ≤ K * (Wx τ).card)
    (Yx : ℝ → Finset ℝ) (hYx : ∀ τ ∈ X, ((Yx τ).card : ℝ) ≤ F)
    (hcovx : ∀ τ ∈ X, ∀ w ∈ Wx τ, ∃ y ∈ Yx τ, |hgt w τ - y| ≤ δ) :
    ∃ α C : ℝ, 0 ≤ α ∧ α ≤ 1 - e ∧ 1 ≤ C ∧ C ≤ δ ^ (-ζ) ∧
      ∃ (G : Set (ℝ × ℝ)) (S : Set ℝ), G.Finite ∧ G.Nonempty ∧ S.Finite ∧ S.Nonempty ∧
        (∀ p ∈ G, |p.1| ≤ 4 ∧ |p.2| ≤ 4) ∧
        (∀ x y ρ : ℝ, δ ≤ ρ →
          ({p ∈ G | dist p.1 x ≤ ρ ∧ dist p.2 y ≤ ρ}.ncard : ℝ) ≤ C * ρ ^ (1 + b) * G.ncard) ∧
        (∀ x ρ : ℝ, δ ≤ ρ → ((S ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ C * ρ ^ β * S.ncard) ∧
        (∀ t ∈ S, t ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ a ∈ Prod.fst '' G, ∀ a' ∈ Prod.fst '' G, a ≠ a' → δ ≤ dist a a') ∧
        (∀ a ∈ Prod.snd '' G, ∀ a' ∈ Prod.snd '' G, a ≠ a' → δ ≤ dist a a') ∧
        ((Prod.fst '' G).ncard : ℝ) ≤ δ ^ (-α - ζ) ∧
        ((Prod.snd '' G).ncard : ℝ) ≤ δ ^ (-α - ζ) ∧
        δ ^ (ζ - 2 * α) ≤ (G.ncard : ℝ) ∧
        (∀ t ∈ S, ∃ H : Set (ℝ × ℝ), H ⊆ G ∧ δ ^ ζ * G.ncard ≤ (H.ncard : ℝ) ∧
          ∃ (m : ℕ) (cc : Fin m → ℝ),
            (fun p : ℝ × ℝ => p.1 + t * p.2) '' H ⊆ (⋃ j, Metric.closedBall (cc j) δ) ∧
            (m : ℝ) ≤ δ ^ (-α - ζ / 2)) := by
  have hδ1 : δ < 1 := by linarith
  have hγ : (0 : ℝ) ≤ 1 + b := by linarith
  obtain ⟨G, S, hGf, hGne, hSf, hSne, hG4, hGsq, hSfr, hS01, hfsep, hssep, hfc, hsc, hGbig,
    hH⟩ := positions_endgame (γ := 1 + b) hδ hδ2 hK hγ hβ hB W hWne hWb hWsep Y0 Y1 hY0 hY1
      hW0 hW1 hsq hWbig X hXne hXB hXfr Wx hWx hWxbig Yx hYx hcovx
  set K₁ : ℝ := 4 * K * (2 * (1 + B) ^ 2) ^ β with hK₁
  have hBB : (1 : ℝ) ≤ 2 * (1 + B) ^ 2 := by nlinarith
  have hpow : (1 : ℝ) ≤ (2 * (1 + B) ^ 2) ^ β := Real.one_le_rpow hBB hβ
  have hK₁1 : 1 ≤ K₁ := by rw [hK₁]; nlinarith
  have h2b : (1 : ℝ) ≤ 2 ^ (1 + b) := Real.one_le_rpow (by norm_num) hγ
  have hK₁le : K₁ ≤ K₁ * 2 ^ (1 + b) := by nlinarith
  have hK₁z : K₁ ≤ δ ^ (-ζ) := hK₁le.trans hloss
  have hFpos : 0 < F := by linarith
  set α : ℝ := Real.log F / Real.log δ⁻¹ with hα
  have hlogpos : 0 < Real.log δ⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hδ, hδ1⟩)
  have hFα : δ ^ (-α) = F := rpow_neg_logratio hδ hδ1 hFpos
  have hα0 : 0 ≤ α := div_nonneg (Real.log_nonneg hF) hlogpos.le
  have hαe : α ≤ 1 - e := by
    rw [hα, div_le_iff₀ hlogpos]
    have := Real.log_le_log hFpos hFe
    rw [Real.log_rpow hδ] at this
    rw [Real.log_inv]
    have h' : (1 - e) * (-Real.log δ) = -(1 - e) * Real.log δ := by ring
    linarith
  have hz : δ ^ ζ * δ ^ (-ζ) = 1 := by
    rw [← Real.rpow_add hδ]; simp
  have hzpos : 0 < δ ^ ζ := Real.rpow_pos_of_pos hδ ζ
  have hK₁dz : δ ^ ζ * K₁ ≤ 1 := by
    calc δ ^ ζ * K₁ ≤ δ ^ ζ * δ ^ (-ζ) := mul_le_mul_of_nonneg_left hK₁z hzpos.le
      _ = 1 := hz
  have hK₁4 : 4 ≤ K₁ := by rw [hK₁]; nlinarith
  have h3 : 3 ≤ δ ^ (-ζ) := by linarith
  have hF0 : 0 ≤ F := hFpos.le
  have h3F : 3 * F ≤ F * δ ^ (-ζ) := by nlinarith [mul_le_mul_of_nonneg_left h3 hF0]
  have h4F : 4 * F ≤ F * δ ^ (-(ζ / 2)) := by nlinarith [mul_le_mul_of_nonneg_left h4 hF0]
  have hαζ : δ ^ (-α - ζ) = F * δ ^ (-ζ) := by
    rw [sub_eq_add_neg, Real.rpow_add hδ, hFα]
  have hαζ2 : δ ^ (-α - ζ / 2) = F * δ ^ (-(ζ / 2)) := by
    rw [sub_eq_add_neg, Real.rpow_add hδ, hFα]
  have hζ2α : δ ^ (ζ - 2 * α) = δ ^ ζ * F ^ 2 := by
    rw [sub_eq_add_neg, Real.rpow_add hδ, show -(2 * α) = (-α) * 2 by ring,
      Real.rpow_mul hδ.le, hFα]
    norm_cast
  refine ⟨α, K₁ * 2 ^ (1 + b), hα0, hαe, hK₁1.trans hK₁le, hloss, G, S, hGf, hGne, hSf,
    hSne, hG4, hGsq, ?_, hS01, hfsep, hssep, ?_, ?_, ?_, ?_⟩
  · intro x ρ hρ
    have h := hSfr x ρ hρ
    have hρ0 : 0 ≤ ρ ^ β := Real.rpow_nonneg (hδ.le.trans hρ) _
    have hS0 : (0 : ℝ) ≤ S.ncard := Nat.cast_nonneg _
    calc _ ≤ K₁ * ρ ^ β * S.ncard := h
      _ ≤ K₁ * 2 ^ (1 + b) * ρ ^ β * S.ncard := by
        apply mul_le_mul_of_nonneg_right _ hS0
        exact mul_le_mul_of_nonneg_right hK₁le hρ0
  · rw [hαζ]; linarith
  · rw [hαζ]; linarith
  · rw [hζ2α]
    have hG0 : (0 : ℝ) ≤ G.ncard := Nat.cast_nonneg _
    calc δ ^ ζ * F ^ 2 ≤ δ ^ ζ * (K₁ * G.ncard) := mul_le_mul_of_nonneg_left hGbig hzpos.le
      _ = (δ ^ ζ * K₁) * G.ncard := by ring
      _ ≤ 1 * G.ncard := mul_le_mul_of_nonneg_right hK₁dz hG0
      _ = G.ncard := one_mul _
  · intro t ht
    obtain ⟨H, hHG, hHd, m, cc, hcc, hm⟩ := hH t ht
    refine ⟨H, hHG, ?_, m, cc, hcc, ?_⟩
    · have hH0 : (0 : ℝ) ≤ H.ncard := Nat.cast_nonneg _
      calc δ ^ ζ * G.ncard ≤ δ ^ ζ * (K₁ * H.ncard) := mul_le_mul_of_nonneg_left hHd hzpos.le
        _ = (δ ^ ζ * K₁) * H.ncard := by ring
        _ ≤ 1 * H.ncard := mul_le_mul_of_nonneg_right hK₁dz hH0
        _ = H.ncard := one_mul _
    · rw [hαζ2]; linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.tube_model_false, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Contradiction.lean:61-91, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Case A contradiction.**  For positive `e, b, β` there are `ζ, δ₀` such that no tube model in
the sense of x0658's `graph_data_of_tube` exists at a scale `δ ≤ δ₀`. -/
theorem tube_model_false {e b β : ℝ} (he : 0 < e) (hb : 0 < b) (hβ : 0 < β) :
    ∃ ζ δ₀ : ℝ, 0 < ζ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧ ∀ (δ F K B : ℝ), 0 < δ → δ ≤ δ₀ →
      1 ≤ B → 1 ≤ K → 1 ≤ F → F ≤ δ ^ (-(1 - e)) →
      (4 * K * (2 * (1 + B) ^ 2) ^ β) * 2 ^ (1 + b) ≤ δ ^ (-ζ) →
      4 ≤ δ ^ (-(ζ / 2)) →
      ∀ (W : Finset (ℝ × ℝ)), W.Nonempty →
      (∀ w ∈ W, |w.1| ≤ 7 / 2 ∧ |w.2| ≤ 7 / 2) →
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → δ ≤ dist w w') →
      ∀ (Y0 Y1 : Finset ℝ), (Y0.card : ℝ) ≤ F → (Y1.card : ℝ) ≤ F →
      (∀ w ∈ W, ∃ y ∈ Y0, |w.1 - y| ≤ δ) → (∀ w ∈ W, ∃ y ∈ Y1, |w.2 - y| ≤ δ) →
      (∀ x y ρ : ℝ, δ ≤ ρ →
        ((W.filter (fun w => |w.1 - x| ≤ ρ ∧ |w.2 - y| ≤ ρ)).card : ℝ) ≤
          K * ρ ^ (1 + b) * W.card) →
      F ^ 2 ≤ K * W.card →
      ∀ (X : Finset ℝ), X.Nonempty → (∀ τ ∈ X, |τ| ≤ B) →
      (∀ x ρ : ℝ, δ ≤ ρ →
        ((X.filter (fun τ => dist τ x ≤ ρ)).card : ℝ) ≤ K * ρ ^ β * X.card) →
      ∀ (Wx : ℝ → Finset (ℝ × ℝ)), (∀ τ ∈ X, Wx τ ⊆ W) →
      (∀ τ ∈ X, (W.card : ℝ) ≤ K * (Wx τ).card) →
      ∀ (Yx : ℝ → Finset ℝ), (∀ τ ∈ X, ((Yx τ).card : ℝ) ≤ F) →
      (∀ τ ∈ X, ∀ w ∈ Wx τ, ∃ y ∈ Yx τ, |hgt w τ - y| ≤ δ) → False := by
  obtain ⟨ζ, δ₀, hζ, hδ₀, hδ₀1, hnot⟩ := graph_data_false he hb hβ
  refine ⟨ζ, min δ₀ (1 / 2), hζ, lt_min hδ₀ (by norm_num), min_le_right _ _, ?_⟩
  intro δ F K B hδ hδδ₀ hB hK hF hFe hloss h4 W hWne hWb hWsep Y0 Y1 hY0 hY1 hW0 hW1 hsq hWbig
    X hXne hXB hXfr Wx hWx hWxbig Yx hYx hcovx
  have hδ2 : δ ≤ 1 / 2 := hδδ₀.trans (min_le_right _ _)
  exact hnot δ hδ (hδδ₀.trans (min_le_left _ _))
    (graph_data_of_tube hδ hδ2 hζ hb hβ.le hB hK hF hFe hloss h4 W hWne hWb hWsep Y0 Y1 hY0 hY1
      hW0 hW1 hsq hWbig X hXne hXB hXfr Wx hWx hWxbig Yx hYx hcovx)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.anchorCode, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/AnchorCodes.lean:24-25, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The anchor code of a line. -/
def anchorCode (x₀ x₁ : ℝ) (l : ℝ × ℝ) : ℝ × ℝ := (lineHeight l x₀, lineHeight l x₁)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.anchorCode_close, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/AnchorCodes.lean:46-85, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Parameters are controlled by codes. -/
theorem anchorCode_close {x₀ x₁ q D : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hgap : q ≤ |x₁ - x₀|)
    (hx₀ : |x₀| ≤ 4) {l l' : ℝ × ℝ}
    (hu : |lineHeight l x₀ - lineHeight l' x₀| ≤ D) (hv : |lineHeight l x₁ - lineHeight l' x₁| ≤ D) :
    |l.1 - l'.1| ≤ 9 * D / q ∧ |l.2 - l'.2| ≤ 9 * D / q := by
  have hD : 0 ≤ D := le_trans (abs_nonneg _) hu
  have hgap0 : 0 < |x₁ - x₀| := lt_of_lt_of_le hq hgap
  have hc : (l.1 - l'.1) * (x₁ - x₀) =
      (lineHeight l x₁ - lineHeight l' x₁) - (lineHeight l x₀ - lineHeight l' x₀) := by
    simp only [lineHeight]; ring
  have hcabs : |l.1 - l'.1| * |x₁ - x₀| ≤ 2 * D := by
    rw [← abs_mul, hc]
    calc |(lineHeight l x₁ - lineHeight l' x₁) - (lineHeight l x₀ - lineHeight l' x₀)|
        ≤ |lineHeight l x₁ - lineHeight l' x₁| + |lineHeight l x₀ - lineHeight l' x₀| :=
          abs_sub _ _
      _ ≤ 2 * D := by linarith
  have hc1 : |l.1 - l'.1| ≤ 2 * D / q := by
    rw [le_div_iff₀ hq]
    calc |l.1 - l'.1| * q ≤ |l.1 - l'.1| * |x₁ - x₀| :=
          mul_le_mul_of_nonneg_left hgap (abs_nonneg _)
      _ ≤ 2 * D := hcabs
  have ha : l.2 - l'.2 = (lineHeight l x₀ - lineHeight l' x₀) - (l.1 - l'.1) * x₀ := by
    simp only [lineHeight]; ring
  have hq9 : 2 * D / q ≤ 9 * D / q := by
    apply div_le_div_of_nonneg_right _ hq.le; linarith
  refine ⟨hc1.trans hq9, ?_⟩
  rw [ha]
  have hDq : D ≤ D / q := by
    rw [le_div_iff₀ hq]; nlinarith
  calc |(lineHeight l x₀ - lineHeight l' x₀) - (l.1 - l'.1) * x₀|
      ≤ |lineHeight l x₀ - lineHeight l' x₀| + |(l.1 - l'.1) * x₀| := abs_sub _ _
    _ ≤ D + (2 * D / q) * 4 := by
        rw [abs_mul]
        have := mul_le_mul hc1 hx₀ (abs_nonneg _) (by positivity)
        linarith
    _ ≤ 9 * D / q := by
        have : D + 2 * D / q * 4 = D + 8 * D / q := by ring
        rw [this]
        have h8 : 8 * D / q + D / q = 9 * D / q := by ring
        linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.anchorParam, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/AnchorCodes.lean:27-28, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The anchor parameter of a column position. -/
noncomputable def anchorParam (x₀ x₁ x : ℝ) : ℝ := (x - x₀) / (x₁ - x₀)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.anchorParam_abs_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Bridge.lean:102-111, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem anchorParam_abs_le {x₀ x₁ x q : ℝ} (hq : 0 < q) (hx : |x| ≤ 4) (hx₀ : |x₀| ≤ 4)
    (hgap : q ≤ |x₁ - x₀|) : |anchorParam x₀ x₁ x| ≤ 8 / q := by
  have hg : 0 < |x₁ - x₀| := lt_of_lt_of_le hq hgap
  simp only [anchorParam]
  rw [abs_div, div_le_div_iff₀ hg hq]
  have h8 : |x - x₀| ≤ 8 := by
    calc |x - x₀| ≤ |x| + |x₀| := abs_sub _ _
      _ ≤ 8 := by linarith
  have h0 : 0 ≤ |x - x₀| := abs_nonneg _
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.anchorParam_injective, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/AnchorCodes.lean:37-44, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The anchor parameter is injective. -/
theorem anchorParam_injective {x₀ x₁ : ℝ} (h : x₀ ≠ x₁) :
    Function.Injective (anchorParam x₀ x₁) := by
  intro x y hxy
  have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  simp only [anchorParam] at hxy
  field_simp at hxy
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.card_sup_ball_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Thinning.lean:80-158, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Packing in the sup metric.** -/
theorem card_sup_ball_le {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 ≤ ρ) (L : Finset (ℝ × ℝ))
    (hsep : ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → σ ≤ dist l l') (z : ℝ × ℝ) :
    ((L.filter (fun l => dist l z ≤ ρ)).card : ℝ) ≤ (2 * ρ / σ + 2) ^ 2 := by
  classical
  set K : ℕ := ⌈2 * ρ / σ⌉₊ + 1 with hK
  -- grid code relative to the corner of the ball
  set g : ℝ × ℝ → ℕ × ℕ := fun l =>
    (⌊(l.1 - (z.1 - ρ)) / σ⌋₊, ⌊(l.2 - (z.2 - ρ)) / σ⌋₊) with hg
  have hmaps : ∀ l ∈ L.filter (fun l => dist l z ≤ ρ),
      g l ∈ Finset.range K ×ˢ Finset.range K := by
    intro l hl
    have hd := (Finset.mem_filter.mp hl).2
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hd
    obtain ⟨h1, h2⟩ := hd
    have hb : ∀ t : ℝ, |t| ≤ ρ → ⌊(t + ρ) / σ⌋₊ < K := by
      intro t ht
      have hle : (t + ρ) / σ ≤ 2 * ρ / σ := by
        apply div_le_div_of_nonneg_right _ hσ.le
        linarith [(abs_le.mp ht).2]
      have := Nat.floor_le_floor hle
      have h2 : ⌊2 * ρ / σ⌋₊ ≤ ⌈2 * ρ / σ⌉₊ := Nat.floor_le_ceil _
      omega
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · have := hb (l.1 - z.1) h1
      simpa [hg, sub_sub_eq_add_sub, add_comm, add_sub_assoc] using this
    · have := hb (l.2 - z.2) h2
      simpa [hg, sub_sub_eq_add_sub, add_comm, add_sub_assoc] using this
  have hinj : Set.InjOn g ↑(L.filter (fun l => dist l z ≤ ρ)) := by
    intro l hl l' hl' heq
    by_contra hne
    have hlL := (Finset.mem_filter.mp hl).1
    have hl'L := (Finset.mem_filter.mp hl').1
    have hs := hsep l hlL l' hl'L hne
    simp only [hg, Prod.mk.injEq] at heq
    have hnn1 : 0 ≤ (l.1 - (z.1 - ρ)) / σ := by
      have hd := (Finset.mem_filter.mp hl).2
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at hd
      apply div_nonneg _ hσ.le; linarith [(abs_le.mp hd.1).1]
    have hnn1' : 0 ≤ (l'.1 - (z.1 - ρ)) / σ := by
      have hd := (Finset.mem_filter.mp hl').2
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at hd
      apply div_nonneg _ hσ.le; linarith [(abs_le.mp hd.1).1]
    have hnn2 : 0 ≤ (l.2 - (z.2 - ρ)) / σ := by
      have hd := (Finset.mem_filter.mp hl).2
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hd
      apply div_nonneg _ hσ.le; linarith [(abs_le.mp hd.2).1]
    have hnn2' : 0 ≤ (l'.2 - (z.2 - ρ)) / σ := by
      have hd := (Finset.mem_filter.mp hl').2
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hd
      apply div_nonneg _ hσ.le; linarith [(abs_le.mp hd.2).1]
    have close : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ⌊a⌋₊ = ⌊b⌋₊ → |a - b| < 1 := by
      intro a b ha hb hab
      have h1 := Nat.floor_le ha
      have h2 := Nat.lt_floor_add_one a
      have h3 := Nat.floor_le hb
      have h4 := Nat.lt_floor_add_one b
      rw [hab] at h1 h2
      rw [abs_lt]; constructor <;> linarith
    have c1 := close _ _ hnn1 hnn1' heq.1
    have c2 := close _ _ hnn2 hnn2' heq.2
    rw [← sub_div, abs_div, abs_of_pos hσ, div_lt_one hσ] at c1 c2
    have e1 : l.1 - (z.1 - ρ) - (l'.1 - (z.1 - ρ)) = l.1 - l'.1 := by ring
    have e2 : l.2 - (z.2 - ρ) - (l'.2 - (z.2 - ρ)) = l.2 - l'.2 := by ring
    rw [e1] at c1; rw [e2] at c2
    have : dist l l' < σ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt c1 c2
    linarith
  have hcard := Finset.card_le_card_of_injOn g hmaps hinj
  rw [Finset.card_product, Finset.card_range] at hcard
  have hKr : (K : ℝ) ≤ 2 * ρ / σ + 2 := by
    rw [hK]; push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * ρ / σ by positivity)
    linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  calc ((L.filter (fun l => dist l z ≤ ρ)).card : ℝ) ≤ (K * K : ℕ) := by exact_mod_cast hcard
    _ = (K : ℝ) ^ 2 := by push_cast; ring
    _ ≤ (2 * ρ / σ + 2) ^ 2 := pow_le_pow_left₀ hK0 hKr 2

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.code_degree_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/BridgeThin.lean:125-160, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The sup-ball degree bound transported through anchor codes. -/
theorem code_degree_le {δ σ q x₀ x₁ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hgap : q ≤ |x₁ - x₀|) (hx₀ : |x₀| ≤ 4) (L G : Finset (ℝ × ℝ)) (hGL : G ⊆ L)
    (hLsep : ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → σ ≤ dist l l') (l : ℝ × ℝ) :
    ((G.filter (fun l' => dist (anchorCode x₀ x₁ l) (anchorCode x₀ x₁ l') < δ)).card : ℝ) ≤
      (18 * δ / (q * σ) + 2) ^ 2 := by
  classical
  have hsub : G.filter (fun l' => dist (anchorCode x₀ x₁ l) (anchorCode x₀ x₁ l') < δ) ⊆
      L.filter (fun l' => dist l' l ≤ 9 * δ / q) := by
    intro l' hl'
    obtain ⟨hl'G, hlt⟩ := Finset.mem_filter.mp hl'
    refine Finset.mem_filter.mpr ⟨hGL hl'G, ?_⟩
    have hu : |lineHeight l' x₀ - lineHeight l x₀| ≤ δ := by
      have : |lineHeight l' x₀ - lineHeight l x₀| ≤
          dist (anchorCode x₀ x₁ l) (anchorCode x₀ x₁ l') := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [anchorCode]
        rw [abs_sub_comm]
        exact le_max_left _ _
      linarith
    have hv : |lineHeight l' x₁ - lineHeight l x₁| ≤ δ := by
      have : |lineHeight l' x₁ - lineHeight l x₁| ≤
          dist (anchorCode x₀ x₁ l) (anchorCode x₀ x₁ l') := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [anchorCode]
        rw [abs_sub_comm (lineHeight l x₁)]
        exact le_max_right _ _
      linarith
    obtain ⟨h1, h2⟩ := anchorCode_close hq hq1 hgap hx₀ hu hv
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le h1 h2
  have hρ : 0 ≤ 9 * δ / q := by positivity
  have hpack := card_sup_ball_le hσ hρ L hLsep l
  have e : 2 * (9 * δ / q) / σ + 2 = 18 * δ / (q * σ) + 2 := by field_simp; ring
  rw [e] at hpack
  exact (by exact_mod_cast Finset.card_le_card hsub : ((G.filter _).card : ℝ) ≤ _).trans hpack

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.greedy_thin, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Thinning.lean:19-78, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Greedy thinning.** -/
theorem greedy_thin {α : Type*} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (hrefl : ∀ i, R i i) (hsymm : ∀ i j, R i j → R j i) (D : ℕ) (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    ∀ F : Finset α, (∀ i ∈ F, (F.filter (R i)).card ≤ D) →
      ∃ S : Finset α, S ⊆ F ∧ (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ R i j) ∧
        ∑ i ∈ F, w i ≤ (D : ℝ) * ∑ i ∈ S, w i := by
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
    intro hdeg
    rcases F.eq_empty_or_nonempty with hF | hF
    · exact ⟨∅, by simp [hF], by simp, by simp [hF]⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image F w hF
    set N := F.filter (R i) with hN
    set F' := F \ N with hF'
    have hiN : i ∈ N := Finset.mem_filter.mpr ⟨hi, hrefl i⟩
    have hsub : F' ⊂ F := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      intro h
      have : i ∈ F' := h ▸ hi
      exact (Finset.mem_sdiff.mp this).2 hiN
    have hdeg' : ∀ j ∈ F', (F'.filter (R j)).card ≤ D := by
      intro j hj
      exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
        (hdeg j (Finset.mem_sdiff.mp hj).1)
    obtain ⟨S', hS'F', hS'ind, hS'w⟩ := ih F' hsub hdeg'
    have hiS' : i ∉ S' := fun h => (Finset.mem_sdiff.mp (hS'F' h)).2 hiN
    refine ⟨insert i S', ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact (Finset.mem_sdiff.mp (hS'F' hj)).1
    · intro a ha b hb hab
      have hnotR : ∀ j ∈ S', ¬ R i j := by
        intro j hj hR
        exact (Finset.mem_sdiff.mp (hS'F' hj)).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hS'F' hj)).1, hR⟩)
      by_cases hai : a = i
      · by_cases hbi : b = i
        · exact absurd (hai.trans hbi.symm) hab
        · have hbS : b ∈ S' := (Finset.mem_insert.mp hb).resolve_left hbi
          rw [hai]; exact hnotR b hbS
      · have haS : a ∈ S' := (Finset.mem_insert.mp ha).resolve_left hai
        by_cases hbi : b = i
        · rw [hbi]; intro hR; exact hnotR a haS (hsymm _ _ hR)
        · have hbS : b ∈ S' := (Finset.mem_insert.mp hb).resolve_left hbi
          exact hS'ind a haS b hbS hab
    · have hsplit : ∑ j ∈ F, w j = ∑ j ∈ N, w j + ∑ j ∈ F', w j := by
        have := Finset.sum_sdiff (f := w) (Finset.filter_subset (R i) F)
        rw [hF', hN]
        linarith
      have hNw : ∑ j ∈ N, w j ≤ (D : ℝ) * w i := by
        calc ∑ j ∈ N, w j ≤ ∑ _j ∈ N, w i := Finset.sum_le_sum (fun j hj =>
              hmax j (Finset.mem_filter.mp hj).1)
          _ = (N.card : ℝ) * w i := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (D : ℝ) * w i := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg i hi) (hw i)
      rw [Finset.sum_insert hiS', hsplit, mul_add]
      linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.hgt_anchorCode, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/AnchorCodes.lean:30-35, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem hgt_anchorCode {x₀ x₁ : ℝ} (h : x₀ ≠ x₁) (l : ℝ × ℝ) (x : ℝ) :
    hgt (anchorCode x₀ x₁ l) (anchorParam x₀ x₁ x) = lineHeight l x := by
  have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  simp only [hgt, anchorCode, anchorParam, lineHeight]
  field_simp
  ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.le_div_mul_of_mul_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Bridge.lean:41-42, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem le_div_mul_of_mul_le {A B c : ℝ} (hc : 0 < c) (h : c * A ≤ B) : A ≤ 1 / c * B := by
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]; linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.le_nine_mul_div, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Bridge.lean:38-39, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem le_nine_mul_div {ρ q : ℝ} (hρ : 0 ≤ ρ) (hq : 0 < q) (hq1 : q ≤ 1) : ρ ≤ 9 * ρ / q := by
  rw [le_div_iff₀ hq]; nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.sum_meets_swap, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/BridgeThin.lean:117-123, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Double counting of (line, column) incidences. -/
theorem sum_meets_swap (Yc : ℝ → Finset ℝ) (δ : ℝ) (G : Finset (ℝ × ℝ)) (S : Finset ℝ) :
    ∑ l ∈ G, ((S.filter (fun x => Meets Yc δ x l)).card : ℝ) =
      ∑ x ∈ S, ((G.filter (fun l => Meets Yc δ x l)).card : ℝ) := by
  classical
  simp only [Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData

end WZAdaptation
