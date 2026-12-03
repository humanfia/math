-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part26.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part25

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
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.stripSep_mono, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseTubeCounts.lean:26-31, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `StripSep` is monotone in the scale. -/
theorem stripSep_mono {a b : ℝ} (hab : b ≤ a) {x y : E2 × E2} (h : StripSep a x y) :
    StripSep b x y := by
  rcases h with ⟨h1, h2⟩ | h3
  · exact Or.inl ⟨le_trans hab h1, le_trans hab h2⟩
  · exact Or.inr (le_trans hab h3)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.near_tubes_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseTubeCounts.lean:39-68, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- In a `StripSep w` family, at most `nearTubeConst` tubes are within `¬ StripSep W` of a given
one, for `W ≤ 67 w`. -/
theorem near_tubes_le {w W : ℝ} (hw : 0 < w) (hw2 : 67 * w ≤ 1 / 2) (hW : W ≤ 67 * w)
    {J₁ : Finset (E2 × E2)} (hJ₁ : ∀ j ∈ J₁, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hsep : ∀ x ∈ J₁, ∀ y ∈ J₁, x ≠ y → StripSep w x y) {k : E2 × E2} (hk : k ∈ J₁) :
    ((J₁.filter (fun j => ¬ StripSep W j k ∨ ¬ StripSep W k j)).card : ℝ) ≤ nearTubeConst := by
  classical
  have hsep' : (J₁ : Set (E2 × E2)).Pairwise (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.StripSep w) := by
    intro x hx y hy hxy
    exact hsep x (by simpa using hx) y (by simpa using hy) hxy
  have hcount := strip_neighbor_count hw (by linarith : 0 < 67 * w) hw2 J₁ hJ₁ hsep' hk
  have hr64 : 64 * (67 * w) / w = 64 * 67 := by field_simp
  have hr36 : 36 * (67 * w) / w = 36 * 67 := by field_simp
  rw [hr64, hr36] at hcount
  have hsub : J₁.filter (fun j => ¬ StripSep W j k ∨ ¬ StripSep W k j) ⊆
      J₁.filter (fun j =>
        ¬ Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.StripSep (67 * w) j k ∨
        ¬ Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.StripSep (67 * w) k j) := by
    intro j hj
    obtain ⟨hjJ, hjn⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hjJ, ?_⟩
    rcases hjn with h | h
    · left; intro h'; exact h (stripSep_mono hW h')
    · right; intro h'; exact h (stripSep_mono hW h')
  calc ((J₁.filter (fun j => ¬ StripSep W j k ∨ ¬ StripSep W k j)).card : ℝ)
      ≤ (J₁.filter (fun j =>
          ¬ Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.StripSep (67 * w) j k ∨
          ¬ Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.StripSep (67 * w) k j)).card := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ nearTubeConst := by rw [nearTubeConst]; linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.delta_tubes_in_tube_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseTubeCounts.lean:70-138, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **`δ`-tubes inside a `w`-tube, counted through labels.** -/
theorem delta_tubes_in_tube_le {δ w Lmin Lmax : ℝ} (hδ : 0 < δ) (hδw : δ ≤ w)
    (hw2 : 67 * w ≤ 1 / 2) (hLmax : 0 ≤ Lmax)
    {S J₀ J₁ : Finset (E2 × E2)} {cls tbA tbI : E2 × E2 → E2 × E2}
    (hcls : ∀ q ∈ S, cls q ∈ J₀) (hJ₀4 : ∀ ℓ ∈ J₀, ‖ℓ.1‖ ≤ 4)
    (htbA : ∀ ℓ ∈ J₀, tbA ℓ ∈ J₀)
    (htbAgeo : ∀ ℓ ∈ J₀, |inner ℝ (ℓ.1 - (tbA ℓ).1) (tbA ℓ).2| < 9 * δ ∧
      (dist ℓ.2 (tbA ℓ).2 < δ ∨ dist ℓ.2 (-(tbA ℓ).2) < δ))
    (htbI : ∀ ℓ ∈ J₀, tbI ℓ ∈ J₁)
    (htbIgeo : ∀ ℓ ∈ J₀, |inner ℝ (ℓ.1 - (tbI ℓ).1) (tbI ℓ).2| < 9 * w ∧
      (dist ℓ.2 (tbI ℓ).2 < w ∨ dist ℓ.2 (-(tbI ℓ).2) < w))
    (hJ₁ : ∀ j ∈ J₁, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hJ₁sep : ∀ x ∈ J₁, ∀ y ∈ J₁, x ≠ y → StripSep w x y)
    (X : Finset (E2 × E2))
    (hLmin : ∀ ℓa ∈ X, Lmin ≤ ((S.filter (fun q => tbA (cls q) = ℓa)).card : ℝ))
    (hLmaxk : ∀ k' ∈ J₁, ((S.filter (fun q => tbI (cls q) = k')).card : ℝ) ≤ Lmax)
    {k : E2 × E2} (hk : k ∈ J₁) :
    ((X.filter (fun ℓa => tbI ℓa = k)).card : ℝ) * Lmin ≤ nearTubeConst * Lmax := by
  classical
  have hw : 0 < w := lt_of_lt_of_le hδ hδw
  set Y := X.filter (fun ℓa => tbI ℓa = k) with hY
  set U := S.filter (fun q => tbA (cls q) ∈ Y) with hU
  set Near := J₁.filter (fun j => ¬ StripSep (25 * δ + 42 * w) j k ∨
    ¬ StripSep (25 * δ + 42 * w) k j) with hNear
  -- lower: the labels of the tubes of `Y`
  have hUsum : (U.card : ℝ) = ∑ ℓa ∈ Y, ((S.filter (fun q => tbA (cls q) = ℓa)).card : ℝ) := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun q => tbA (cls q)) (s := U) (t := Y)
      (fun q hq => (Finset.mem_filter.mp hq).2)
    have h2 : ∀ ℓa ∈ Y, U.filter (fun q => tbA (cls q) = ℓa) =
        S.filter (fun q => tbA (cls q) = ℓa) := by
      intro ℓa hℓa
      ext q
      simp only [hU, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hqS, _⟩, hq⟩; exact ⟨hqS, hq⟩
      · rintro ⟨hqS, hq⟩; exact ⟨⟨hqS, hq ▸ hℓa⟩, hq⟩
    rw [h1]
    push_cast
    exact Finset.sum_congr rfl (fun ℓa hℓa => by rw [h2 ℓa hℓa])
  have hlow : (Y.card : ℝ) * Lmin ≤ U.card := by
    rw [hUsum]
    calc (Y.card : ℝ) * Lmin = ∑ _ℓa ∈ Y, Lmin := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ℓa ∈ Y, ((S.filter (fun q => tbA (cls q) = ℓa)).card : ℝ) :=
          Finset.sum_le_sum (fun ℓa hℓa => hLmin ℓa (Finset.mem_filter.mp hℓa).1)
  -- upper: the labels of `U` lie in tubes near `k`
  have hsubU : U ⊆ Near.biUnion (fun k' => S.filter (fun q => tbI (cls q) = k')) := by
    intro q hq
    obtain ⟨hqS, hqY⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqX, hqk⟩ := Finset.mem_filter.mp hqY
    have hℓ := hcls q hqS
    have hℓa : tbA (cls q) ∈ J₀ := htbA _ hℓ
    have hnot := tubes_close_of_lines_close (hJ₀4 _ hℓ) (hJ₀4 _ hℓa)
      (hJ₁ _ (htbI _ hℓ)).1 (hJ₁ _ (htbI _ hℓa)).1 (htbAgeo _ hℓ) (htbIgeo _ hℓ)
      (htbIgeo _ hℓa)
    rw [hqk] at hnot
    refine Finset.mem_biUnion.mpr ⟨tbI (cls q), ?_, Finset.mem_filter.mpr ⟨hqS, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨htbI _ hℓ, Or.inl hnot⟩
  have hNear : (Near.card : ℝ) ≤ nearTubeConst :=
    near_tubes_le (W := 25 * δ + 42 * w) hw hw2 (by linarith) hJ₁ hJ₁sep hk
  have hup : (U.card : ℝ) ≤ nearTubeConst * Lmax := by
    calc (U.card : ℝ) ≤ (Near.biUnion (fun k' => S.filter (fun q => tbI (cls q) = k'))).card := by
          exact_mod_cast Finset.card_le_card hsubU
      _ ≤ ∑ k' ∈ Near, ((S.filter (fun q => tbI (cls q) = k')).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _k' ∈ Near, Lmax := Finset.sum_le_sum (fun k' hk' =>
          hLmaxk k' (Finset.mem_filter.mp hk').1)
      _ = Near.card * Lmax := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ nearTubeConst * Lmax := mul_le_mul_of_nonneg_right hNear hLmax
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.lines_near_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeUpper.lean:267-331, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Lines within `(9 W, W)` of a line `ℓ₀` lie in the `O(1)` tubes of the `w`-family near the
tube of `ℓ₀`, so they number at most `2 (64 W' / w + 2) (36 W' / w + 2) N_max`,
`W' = 25 W + 42 w`. -/
theorem lines_near_le {S : Finset (E2 × E2)} {cls tb : E2 × E2 → E2 × E2} {W w Nmax : ℝ}
    (hw : 0 < w) (hW0 : 0 ≤ W) (hW' : 25 * W + 42 * w ≤ 1 / 2)
    (hT4 : ∀ q ∈ S, ‖(tb (cls q)).1‖ ≤ 4 ∧ ‖(tb (cls q)).2‖ = 1)
    (hℓ4 : ∀ q ∈ S, ‖(cls q).1‖ ≤ 4)
    (hsep : ∀ x ∈ S.image (fun a => tb (cls a)), ∀ y ∈ S.image (fun a => tb (cls a)), x ≠ y →
      StripSep w x y)
    (htbgeo : ∀ q ∈ S, |inner ℝ ((cls q).1 - (tb (cls q)).1) (tb (cls q)).2| < 9 * w ∧
      (dist (cls q).2 (tb (cls q)).2 < w ∨ dist (cls q).2 (-(tb (cls q)).2) < w))
    (hN : ∀ q ∈ S, (((S.filter (fun a => tb (cls a) = tb (cls q))).image cls).card : ℝ) ≤ Nmax)
    {q₀ : E2 × E2} (hq₀ : q₀ ∈ S) :
    ((((S.image cls).filter (fun ℓ => |inner ℝ (ℓ.1 - (cls q₀).1) (cls q₀).2| < 9 * W ∧
        (dist ℓ.2 (cls q₀).2 < W ∨ dist ℓ.2 (-(cls q₀).2) < W))).card : ℝ)) ≤
      2 * (64 * (25 * W + 42 * w) / w + 2) * (36 * (25 * W + 42 * w) / w + 2) * Nmax := by
  classical
  set T := S.image (fun a => tb (cls a)) with hT
  set W' := 25 * W + 42 * w with hW'def
  set k₀ := tb (cls q₀) with hk₀
  have hk₀T : k₀ ∈ T := Finset.mem_image.mpr ⟨q₀, hq₀, rfl⟩
  set Near := (S.image cls).filter (fun ℓ => |inner ℝ (ℓ.1 - (cls q₀).1) (cls q₀).2| < 9 * W ∧
        (dist ℓ.2 (cls q₀).2 < W ∨ dist ℓ.2 (-(cls q₀).2) < W)) with hNear
  set T' := T.filter (fun j => ¬ StripSep W' j k₀ ∨ ¬ StripSep W' k₀ j) with hT'
  -- every near line has its tube in T'
  have hmaps : ∀ ℓ ∈ Near, ∃ q ∈ S, cls q = ℓ ∧ tb (cls q) ∈ T' := by
    intro ℓ hℓ
    obtain ⟨hℓS, hclose⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hℓS
    refine ⟨q, hq, rfl, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q, hq, rfl⟩, Or.inl ?_⟩⟩
    exact tubes_close_of_lines_close (hℓ4 q hq) (hℓ4 q₀ hq₀) (hT4 q hq).1 (hT4 q₀ hq₀).1
      hclose (htbgeo q hq) (htbgeo q₀ hq₀)
  -- count by tubes
  have hcover : Near ⊆ T'.biUnion (fun j => (S.filter (fun a => tb (cls a) = j)).image cls) := by
    intro ℓ hℓ
    obtain ⟨q, hq, hqℓ, hqT'⟩ := hmaps ℓ hℓ
    exact Finset.mem_biUnion.mpr ⟨tb (cls q), hqT', Finset.mem_image.mpr
      ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩, hqℓ⟩⟩
  have h1 : (Near.card : ℝ) ≤ ∑ j ∈ T', (((S.filter (fun a => tb (cls a) = j)).image cls).card : ℝ) := by
    have := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast this
  have h2 : ∑ j ∈ T', (((S.filter (fun a => tb (cls a) = j)).image cls).card : ℝ) ≤ T'.card * Nmax := by
    calc ∑ j ∈ T', (((S.filter (fun a => tb (cls a) = j)).image cls).card : ℝ)
        ≤ ∑ _j ∈ T', Nmax := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
          exact hN q hq
      _ = T'.card * Nmax := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the neighbour tubes are few
  have hTprop : ∀ j ∈ T, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1 := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    exact hT4 q hq
  have hsep' : (T : Set (E2 × E2)).Pairwise
      (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.StripSep w) :=
    fun x hx y hy hne => hsep x hx y hy hne
  have hWpos : 0 < W' := by rw [hW'def]; linarith
  have hcount := strip_neighbor_count hw hWpos hW' T hTprop hsep' hk₀T
  have hT'eq : T' = T.filter (fun j => ¬ Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.StripSep W' j k₀ ∨
      ¬ Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.StripSep W' k₀ j) := rfl
  rw [← hT'eq] at hcount
  have hN0 : 0 ≤ Nmax := (Nat.cast_nonneg _).trans (hN q₀ hq₀)
  calc (Near.card : ℝ) ≤ T'.card * Nmax := h1.trans h2
    _ ≤ (2 * (64 * W' / w + 2) * (36 * W' / w + 2)) * Nmax := mul_le_mul_of_nonneg_right hcount hN0

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.coarse_close_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseTubeCounts.lean:158-263, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Closeness counts for the `δ`-lines of a tube.** `J = J(T)`: the `δ`-tubes (map `tbA`) of
the labels whose `ρ`-tube (map `tbH`) is `T`. For `W ≤ w` (the scale of a third family `tbI`),
the members of `J` within `(9 W, W)` of a member `j₀` satisfy
`#close · (L_min,a · L_T) ≤ nearTubeConst² · L_max,w · L_max,a · #J`,
with `L_min,a ≤` labels of every `δ`-tube of `J`, `L_max,a`, `L_max,w` upper bounds for the
labels of `δ`- and `w`-tubes, and `L_T` the labels of `T`. -/
theorem coarse_close_count {δ w W LminA LmaxA LmaxI : ℝ} (hδ : 0 < δ) (hδw : δ ≤ w)
    (hw2 : 67 * w ≤ 1 / 2) (hW0 : 0 ≤ W) (hWw : W ≤ w) (hLmaxI : 0 ≤ LmaxI)
    (hLminA : 0 ≤ LminA)
    {S J₀ J₁ : Finset (E2 × E2)} {cls tbA tbI tbH : E2 × E2 → E2 × E2} {T : E2 × E2}
    (hcls : ∀ q ∈ S, cls q ∈ J₀) (hJ₀4 : ∀ ℓ ∈ J₀, ‖ℓ.1‖ ≤ 4)
    (htbA : ∀ ℓ ∈ J₀, tbA ℓ ∈ J₀)
    (htbAgeo : ∀ ℓ ∈ J₀, |inner ℝ (ℓ.1 - (tbA ℓ).1) (tbA ℓ).2| < 9 * δ ∧
      (dist ℓ.2 (tbA ℓ).2 < δ ∨ dist ℓ.2 (-(tbA ℓ).2) < δ))
    (htbI : ∀ ℓ ∈ J₀, tbI ℓ ∈ J₁)
    (htbIgeo : ∀ ℓ ∈ J₀, |inner ℝ (ℓ.1 - (tbI ℓ).1) (tbI ℓ).2| < 9 * w ∧
      (dist ℓ.2 (tbI ℓ).2 < w ∨ dist ℓ.2 (-(tbI ℓ).2) < w))
    (hJ₁ : ∀ j ∈ J₁, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hJ₁sep : ∀ x ∈ J₁, ∀ y ∈ J₁, x ≠ y → StripSep w x y)
    (hLminA' : ∀ q ∈ S, LminA ≤ ((S.filter (fun q' => tbA (cls q') = tbA (cls q))).card : ℝ))
    (hLmaxA' : ∀ q ∈ S, ((S.filter (fun q' => tbA (cls q') = tbA (cls q))).card : ℝ) ≤ LmaxA)
    (hLmaxI' : ∀ k' ∈ J₁, ((S.filter (fun q => tbI (cls q) = k')).card : ℝ) ≤ LmaxI)
    {j₀ : E2 × E2}
    (hj₀ : j₀ ∈ (S.filter (fun q => tbH (cls q) = T)).image (fun q => tbA (cls q))) :
    ((((S.filter (fun q => tbH (cls q) = T)).image (fun q => tbA (cls q))).filter
        (fun j => |inner ℝ (j.1 - j₀.1) j₀.2| < 9 * W ∧
          (dist j.2 j₀.2 < W ∨ dist j.2 (-j₀.2) < W))).card : ℝ) *
        (LminA * ((S.filter (fun q => tbH (cls q) = T)).card : ℝ)) ≤
      nearTubeConst ^ 2 * LmaxI * LmaxA *
        (((S.filter (fun q => tbH (cls q) = T)).image (fun q => tbA (cls q))).card : ℝ) := by
  classical
  have hw : 0 < w := lt_of_lt_of_le hδ hδw
  set A := S.filter (fun q => tbH (cls q) = T) with hA
  set J := A.image (fun q => tbA (cls q)) with hJ
  have hJJ₀ : ∀ j ∈ J, j ∈ J₀ := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    exact htbA _ (hcls q (Finset.mem_filter.mp hq).1)
  -- every `δ`-tube of `J` holds at least `L_min,a` labels
  have hJmin : ∀ ℓa ∈ J, LminA ≤ ((S.filter (fun q => tbA (cls q) = ℓa)).card : ℝ) := by
    intro ℓa hℓa
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hℓa
    exact hLminA' q (Finset.mem_filter.mp hq).1
  -- the `δ`-tubes of `J` inside one `w`-tube
  have hNi : ∀ k ∈ J₁, ((J.filter (fun ℓa => tbI ℓa = k)).card : ℝ) * LminA ≤
      nearTubeConst * LmaxI := fun k hk =>
    delta_tubes_in_tube_le hδ hδw hw2 hLmaxI hcls hJ₀4 htbA htbAgeo htbI htbIgeo hJ₁ hJ₁sep
      J hJmin hLmaxI' hk
  -- the closeness count, through the `w`-tubes (`lines_near_le` with `cls = id`)
  by_cases hLpos : 0 < LminA
  · set Nmax : ℝ := nearTubeConst * LmaxI / LminA with hNmax
    have hN : ∀ q ∈ J, (((J.filter (fun a => tbI (id a) = tbI (id q))).image id).card : ℝ) ≤
        Nmax := by
      intro q hq
      rw [Finset.image_id, hNmax, le_div_iff₀ hLpos]
      exact hNi (tbI q) (htbI q (hJJ₀ q hq))
    have hW' : 25 * W + 42 * w ≤ 1 / 2 := by linarith
    have hnear := lines_near_le (S := J) (cls := id) (tb := tbI) (W := W) (w := w) (Nmax := Nmax)
      hw hW0 hW'
      (fun q hq => hJ₁ _ (htbI q (hJJ₀ q hq))) (fun q hq => hJ₀4 q (hJJ₀ q hq))
      (fun x hx y hy hxy => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hy
        exact hJ₁sep _ (htbI q (hJJ₀ q hq)) _ (htbI q' (hJJ₀ q' hq')) hxy)
      (fun q hq => htbIgeo q (hJJ₀ q hq)) hN hj₀
    rw [Finset.image_id] at hnear
    have hconst : 2 * (64 * (25 * W + 42 * w) / w + 2) * (36 * (25 * W + 42 * w) / w + 2) ≤
        nearTubeConst := by
      have h1 : 64 * (25 * W + 42 * w) / w ≤ 64 * 67 := by
        rw [div_le_iff₀ hw]; nlinarith
      have h2 : 36 * (25 * W + 42 * w) / w ≤ 36 * 67 := by
        rw [div_le_iff₀ hw]; nlinarith
      have h1' : 0 ≤ 64 * (25 * W + 42 * w) / w := by positivity
      have h2' : 0 ≤ 36 * (25 * W + 42 * w) / w := by positivity
      rw [nearTubeConst]
      nlinarith
    have hNmax0 : 0 ≤ Nmax := by
      rw [hNmax]; exact div_nonneg (mul_nonneg nearTubeConst_pos.le hLmaxI) hLpos.le
    have hclose : ((J.filter (fun j => |inner ℝ (j.1 - j₀.1) j₀.2| < 9 * W ∧
        (dist j.2 j₀.2 < W ∨ dist j.2 (-j₀.2) < W))).card : ℝ) ≤ nearTubeConst * Nmax := by
      calc _ ≤ 2 * (64 * (25 * W + 42 * w) / w + 2) * (36 * (25 * W + 42 * w) / w + 2) * Nmax := by
            simpa using hnear
        _ ≤ nearTubeConst * Nmax := mul_le_mul_of_nonneg_right hconst hNmax0
    -- `#J ≥ L_T / L_max,a`
    have hJcard : (A.card : ℝ) ≤ J.card * LmaxA := by
      apply card_image_ge_of_fibers (Finset.filter_subset _ _)
      intro q hq
      exact hLmaxA' q (Finset.mem_filter.mp hq).1
    have hc0 : (0 : ℝ) ≤ (J.filter (fun j => |inner ℝ (j.1 - j₀.1) j₀.2| < 9 * W ∧
        (dist j.2 j₀.2 < W ∨ dist j.2 (-j₀.2) < W))).card := by positivity
    calc ((J.filter (fun j => |inner ℝ (j.1 - j₀.1) j₀.2| < 9 * W ∧
          (dist j.2 j₀.2 < W ∨ dist j.2 (-j₀.2) < W))).card : ℝ) * (LminA * A.card)
        ≤ (nearTubeConst * Nmax) * (LminA * (J.card * LmaxA)) := by
          apply mul_le_mul hclose _ (mul_nonneg hLminA (Nat.cast_nonneg _))
            (mul_nonneg nearTubeConst_pos.le hNmax0)
          exact mul_le_mul_of_nonneg_left hJcard hLminA
      _ = nearTubeConst ^ 2 * LmaxI * LmaxA * J.card := by
          rw [hNmax]; field_simp
  · have h0 : LminA = 0 := le_antisymm (not_lt.mp hLpos) hLminA
    rw [h0, zero_mul, mul_zero]
    have hLmaxA0 : 0 ≤ LmaxA := by
      obtain ⟨q, hq, -⟩ := Finset.mem_image.mp hj₀
      exact le_trans (Nat.cast_nonneg _) (hLmaxA' q (Finset.mem_filter.mp hq).1)
    have := nearTubeConst_pos
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg this.le 2) hLmaxI) hLmaxA0)
      (Nat.cast_nonneg _)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.height, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/Basic.lean:8-9, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from workspace o157, branch x0572 (commit 9dec67f), TubeCoordinates/Basic.lean;
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- An affine line is represented by its slope and intercept. -/
def height (l : ℝ × ℝ) (x : ℝ) : ℝ := l.1 * x + l.2

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.inner_eq_chart_error, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/NormalChart.lean:29-38, lib da2150fe199f.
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

/-- Normal incidence equals vertical affine incidence times the transverse
component of the normal. -/
lemma inner_eq_chart_error {v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hv : ‖v‖ = 1) (p q e : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane)
    (he : inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v) ≠ 0) :
    inner ℝ (q - p) e = inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v) *
      ((pointChart v q).2 - height (lineChart v (p, e)) (pointChart v q).1) := by
  rw [inner_frame hv]
  simp only [pointChart, height, lineChart, cotNormal, inner_sub_left]
  field_simp
  ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.lineChart_height_pin, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/NormalChart.lean:24-27, lib da2150fe199f.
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

lemma lineChart_height_pin (v p e : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) :
    height (lineChart v (p, e)) (pointChart v p).1 = (pointChart v p).2 := by
  simp only [height, lineChart]
  ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.chart_offset_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/NormalChart.lean:86-113, lib da2150fe199f.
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

lemma chart_offset_bound {v p p' e e' : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hv : ‖v‖ = 1)
    (he : ‖e‖ = 1) (hne : inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v) ≠ 0) (hp' : ‖p'‖ ≤ 4) :
    |inner ℝ (p - p') e| ≤
      |(lineChart v (p, e)).2 - (lineChart v (p', e')).2| +
        4 * |(lineChart v (p, e)).1 - (lineChart v (p', e')).1| := by
  have hi : inner ℝ (p - p') e = inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v) *
      (((lineChart v (p, e)).2 - (lineChart v (p', e')).2) +
        ((lineChart v (p, e)).1 - (lineChart v (p', e')).1) * (pointChart v p').1) := by
    have hh := inner_eq_chart_error hv p p' e hne
    have hp := lineChart_height_pin v p' e'
    rw [inner_sub_left] at hh ⊢
    simp only [height] at hh hp
    rw [← hp] at hh
    nlinarith only [hh]
  have hn : |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)| ≤ 1 := by
    simpa only [he, perp_norm, hv, mul_one] using abs_real_inner_le_norm e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)
  have hx : |(pointChart v p').1| ≤ 4 := by
    have hh := abs_real_inner_le_norm p' v
    simp only [hv, mul_one] at hh
    exact hh.trans hp'
  rw [hi, abs_mul]
  calc
    _ ≤ |((lineChart v (p, e)).2 - (lineChart v (p', e')).2) +
        ((lineChart v (p, e)).1 - (lineChart v (p', e')).1) * (pointChart v p').1| := by
      exact mul_le_of_le_one_left (abs_nonneg _) hn
    _ ≤ |(lineChart v (p, e)).2 - (lineChart v (p', e')).2| +
        |((lineChart v (p, e)).1 - (lineChart v (p', e')).1) * (pointChart v p').1| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul]; nlinarith [abs_nonneg ((lineChart v (p, e)).1 - (lineChart v (p', e')).1)]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.normal_distance_of_slope, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/NormalChart.lean:56-84, lib da2150fe199f.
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

/-- Cotangent coordinates control the distance between unoriented normals. -/
lemma normal_distance_of_slope {v e e' : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} {c : ℝ} (hv : ‖v‖ = 1)
    (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (hc : 0 < c)
    (hw : c ≤ |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|) (hw' : c ≤ |inner ℝ e' (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|) :
    c * dist e e' ≤ |cotNormal v e - cotNormal v e'| ∨
      c * dist e (-e') ≤ |cotNormal v e - cotNormal v e'| := by
  by_cases hs : 0 ≤ inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)
  · rw [abs_of_nonneg hs] at hw
    by_cases hs' : 0 ≤ inner ℝ e' (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)
    · rw [abs_of_nonneg hs'] at hw'
      exact Or.inl (by simpa only [dist_eq_norm] using cotNormal_expanding hv he he' hc hw hw')
    · rw [abs_of_neg (lt_of_not_ge hs')] at hw'
      have hb : c ≤ inner ℝ (-e') (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v) := by simpa using hw'
      exact Or.inr (by simpa only [dist_eq_norm, cotNormal_neg] using
        cotNormal_expanding hv he (by simpa using he') hc hw hb)
  · rw [abs_of_neg (lt_of_not_ge hs)] at hw
    have ha : c ≤ inner ℝ (-e) (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v) := by simpa using hw
    by_cases hs' : 0 ≤ inner ℝ e' (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)
    · rw [abs_of_nonneg hs'] at hw'
      have hh := cotNormal_expanding hv (by simpa using he) he' hc ha hw'
      have hd : dist (-e) e' = dist e (-e') := by
        simpa only [neg_neg] using dist_neg_neg e (-e')
      rw [← dist_eq_norm, hd, cotNormal_neg] at hh
      exact Or.inr hh
    · rw [abs_of_neg (lt_of_not_ge hs')] at hw'
      have hb : c ≤ inner ℝ (-e') (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v) := by simpa using hw'
      have hh := cotNormal_expanding hv (by simpa using he) (by simpa using he') hc ha hb
      rw [← dist_eq_norm, dist_neg_neg, cotNormal_neg, cotNormal_neg] at hh
      exact Or.inl hh

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.tubeLine_square_close, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeLineFrostman.lean:27-86, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Chart squares are closeness balls.** Labels with unit, transverse normals whose tube
lines lie in a common `ρ`-square are `(9 W, W)`-close, `W = 5 λ ρ`. -/
theorem tubeLine_square_close {v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hv : ‖v‖ = 1) {cT aT lam ρ c a : ℝ}
    (hlam : 0 < lam) (hρ : 0 < ρ) {j j₀ : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane}
    (hj1 : ‖j.2‖ = 1) (hj₀1 : ‖j₀.2‖ = 1) (hj4 : ‖j.1‖ ≤ 4)
    (hjt : 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|) (hj₀t : 1 / 2 ≤ |inner ℝ j₀.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|)
    (hsq : |(tubeLine v cT aT lam j).1 - c| ≤ ρ ∧ |(tubeLine v cT aT lam j).2 - a| ≤ ρ)
    (hsq₀ : |(tubeLine v cT aT lam j₀).1 - c| ≤ ρ ∧ |(tubeLine v cT aT lam j₀).2 - a| ≤ ρ) :
    |inner ℝ (j.1 - j₀.1) j₀.2| < 9 * (5 * lam * ρ) ∧
      (dist j.2 j₀.2 < 5 * lam * ρ ∨ dist j.2 (-j₀.2) < 5 * lam * ρ) := by
  -- chart differences
  have hcot : |(lineChart v j).1 - (lineChart v j₀).1| ≤ 2 * lam * ρ := by
    have e : (lineChart v j).1 - (lineChart v j₀).1 =
        lam * ((tubeLine v cT aT lam j).1 - (tubeLine v cT aT lam j₀).1) := by
      simp only [tubeLine]; field_simp; ring
    rw [e, abs_mul, abs_of_pos hlam]
    have : |(tubeLine v cT aT lam j).1 - (tubeLine v cT aT lam j₀).1| ≤ 2 * ρ := by
      calc |(tubeLine v cT aT lam j).1 - (tubeLine v cT aT lam j₀).1|
          ≤ |(tubeLine v cT aT lam j).1 - c| + |c - (tubeLine v cT aT lam j₀).1| :=
            abs_sub_le _ _ _
        _ ≤ ρ + ρ := by rw [abs_sub_comm c]; linarith [hsq.1, hsq₀.1]
        _ = 2 * ρ := by ring
    nlinarith
  have hint : |(lineChart v j₀).2 - (lineChart v j).2| ≤ 2 * lam * ρ := by
    have e : (lineChart v j₀).2 - (lineChart v j).2 =
        lam * ((tubeLine v cT aT lam j₀).2 - (tubeLine v cT aT lam j).2) := by
      simp only [tubeLine]; field_simp; ring
    rw [e, abs_mul, abs_of_pos hlam]
    have : |(tubeLine v cT aT lam j₀).2 - (tubeLine v cT aT lam j).2| ≤ 2 * ρ := by
      calc |(tubeLine v cT aT lam j₀).2 - (tubeLine v cT aT lam j).2|
          ≤ |(tubeLine v cT aT lam j₀).2 - a| + |a - (tubeLine v cT aT lam j).2| :=
            abs_sub_le _ _ _
        _ ≤ ρ + ρ := by rw [abs_sub_comm a]; linarith [hsq.2, hsq₀.2]
        _ = 2 * ρ := by ring
    nlinarith
  have hcot' : |(lineChart v j₀).1 - (lineChart v j).1| ≤ 2 * lam * ρ := by
    rw [abs_sub_comm]; exact hcot
  have hne₀ : inner ℝ j₀.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v) ≠ 0 := by
    intro h; rw [h, abs_zero] at hj₀t; norm_num at hj₀t
  have hpos : 0 < lam * ρ := mul_pos hlam hρ
  refine ⟨?_, ?_⟩
  · -- the offset, measured with the normal of `j₀`
    have hb := chart_offset_bound (p := j₀.1) (p' := j.1) (e := j₀.2) (e' := j.2) hv hj₀1 hne₀ hj4
    have hpair₀ : (j₀.1, j₀.2) = j₀ := rfl
    have hpair : (j.1, j.2) = j := rfl
    rw [hpair₀, hpair] at hb
    have hflip : inner ℝ (j.1 - j₀.1) j₀.2 = -inner ℝ (j₀.1 - j.1) j₀.2 := by
      rw [← inner_neg_left, neg_sub]
    rw [hflip, abs_neg]
    calc |inner ℝ (j₀.1 - j.1) j₀.2|
        ≤ |(lineChart v j₀).2 - (lineChart v j).2| +
            4 * |(lineChart v j₀).1 - (lineChart v j).1| := hb
      _ ≤ 2 * lam * ρ + 4 * (2 * lam * ρ) := by linarith
      _ < 9 * (5 * lam * ρ) := by nlinarith
  · have hd := normal_distance_of_slope hv hj1 hj₀1 (by norm_num : (0 : ℝ) < 1 / 2) hjt hj₀t
    have hcotN : |cotNormal v j.2 - cotNormal v j₀.2| ≤ 2 * lam * ρ := by
      simpa [lineChart] using hcot
    rcases hd with hd | hd
    · left; linarith
    · right; linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.square_subset_close, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeLineFrostman.lean:123-139, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The members of a finset of lines whose tube lines lie in a `ρ`-square are, if there is one
such member `j₀`, among the `(9 (5 λ ρ), 5 λ ρ)`-neighbours of `j₀`. -/
theorem square_subset_close {v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hv : ‖v‖ = 1) {cT aT lam ρ c a : ℝ}
    (hlam : 0 < lam) (hρ : 0 < ρ) {J : Finset (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane)}
    (hJ : ∀ j ∈ J, ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 ∧ 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|)
    {j₀ : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hj₀ : j₀ ∈ J)
    (hj₀sq : |(tubeLine v cT aT lam j₀).1 - c| ≤ ρ ∧ |(tubeLine v cT aT lam j₀).2 - a| ≤ ρ) :
    J.filter (fun j => |(tubeLine v cT aT lam j).1 - c| ≤ ρ ∧
        |(tubeLine v cT aT lam j).2 - a| ≤ ρ) ⊆
      J.filter (fun j => |inner ℝ (j.1 - j₀.1) j₀.2| < 9 * (5 * lam * ρ) ∧
        (dist j.2 j₀.2 < 5 * lam * ρ ∨ dist j.2 (-j₀.2) < 5 * lam * ρ)) := by
  intro j hj
  obtain ⟨hjJ, hjsq⟩ := Finset.mem_filter.mp hj
  obtain ⟨hj1, hj4, hjt⟩ := hJ j hjJ
  obtain ⟨hj₀1, -, hj₀t⟩ := hJ j₀ hj₀
  exact Finset.mem_filter.mpr ⟨hjJ,
    tubeLine_square_close hv hlam hρ hj1 hj₀1 hj4 hjt hj₀t hjsq hj₀sq⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.coarse_square_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeLineFrostman.lean:141-201, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Chart squares of a coarse tube, counted through labels.** `J(T)` = the `δ`-tubes (`tbA`)
of the labels of the `ρ`-tube `T` (`tbH`); `tbI` a family at the scale `w ≥ 5 λ ρ'`. Then every
`ρ'`-square of the chart of `(v, c_T, a_T, λ)` holds `#J(T)`-proportionally few members:
`#square · (L_min,a · L_T) ≤ nearTubeConst² · L_max,w · L_max,a · #J(T)`. -/
theorem coarse_square_count {v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hv : ‖v‖ = 1) {cT aT lam ρ' c a : ℝ}
    (hlam : 0 < lam) (hρ' : 0 < ρ') {δ w LminA LmaxA LmaxI : ℝ} (hδ : 0 < δ) (hδw : δ ≤ w)
    (hw2 : 67 * w ≤ 1 / 2) (hWw : 5 * lam * ρ' ≤ w) (hLmaxI : 0 ≤ LmaxI)
    (hLminA : 0 ≤ LminA)
    {S J₀ J₁ : Finset (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane)} {cls tbA tbI tbH : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane}
    {T : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane}
    (hcls : ∀ q ∈ S, cls q ∈ J₀) (hJ₀4 : ∀ ℓ ∈ J₀, ‖ℓ.1‖ ≤ 4)
    (htbA : ∀ ℓ ∈ J₀, tbA ℓ ∈ J₀)
    (htbAgeo : ∀ ℓ ∈ J₀, |inner ℝ (ℓ.1 - (tbA ℓ).1) (tbA ℓ).2| < 9 * δ ∧
      (dist ℓ.2 (tbA ℓ).2 < δ ∨ dist ℓ.2 (-(tbA ℓ).2) < δ))
    (htbI : ∀ ℓ ∈ J₀, tbI ℓ ∈ J₁)
    (htbIgeo : ∀ ℓ ∈ J₀, |inner ℝ (ℓ.1 - (tbI ℓ).1) (tbI ℓ).2| < 9 * w ∧
      (dist ℓ.2 (tbI ℓ).2 < w ∨ dist ℓ.2 (-(tbI ℓ).2) < w))
    (hJ₁ : ∀ j ∈ J₁, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hJ₁sep : ∀ x ∈ J₁, ∀ y ∈ J₁, x ≠ y → StripSep w x y)
    (hLminA' : ∀ q ∈ S, LminA ≤ ((S.filter (fun q' => tbA (cls q') = tbA (cls q))).card : ℝ))
    (hLmaxA' : ∀ q ∈ S, ((S.filter (fun q' => tbA (cls q') = tbA (cls q))).card : ℝ) ≤ LmaxA)
    (hLmaxI' : ∀ k' ∈ J₁, ((S.filter (fun q => tbI (cls q) = k')).card : ℝ) ≤ LmaxI)
    (hJt : ∀ j ∈ (S.filter (fun q => tbH (cls q) = T)).image (fun q => tbA (cls q)),
      ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 ∧ 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|) :
    ((((S.filter (fun q => tbH (cls q) = T)).image (fun q => tbA (cls q))).filter
        (fun j => |(tubeLine v cT aT lam j).1 - c| ≤ ρ' ∧
          |(tubeLine v cT aT lam j).2 - a| ≤ ρ')).card : ℝ) *
        (LminA * ((S.filter (fun q => tbH (cls q) = T)).card : ℝ)) ≤
      nearTubeConst ^ 2 * LmaxI * LmaxA *
        (((S.filter (fun q => tbH (cls q) = T)).image (fun q => tbA (cls q))).card : ℝ) := by
  classical
  set J := (S.filter (fun q => tbH (cls q) = T)).image (fun q => tbA (cls q)) with hJ
  set Sq := J.filter (fun j => |(tubeLine v cT aT lam j).1 - c| ≤ ρ' ∧
    |(tubeLine v cT aT lam j).2 - a| ≤ ρ') with hSq
  by_cases hne : Sq.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hne
    obtain ⟨hj₀J, hj₀sq⟩ := Finset.mem_filter.mp hj₀
    have hsub := square_subset_close hv hlam hρ' hJt hj₀J hj₀sq
    have hcc := coarse_close_count (W := 5 * lam * ρ') hδ hδw hw2 (by positivity) hWw hLmaxI
      hLminA hcls hJ₀4 htbA htbAgeo htbI htbIgeo hJ₁ hJ₁sep hLminA' hLmaxA' hLmaxI' hj₀J
    have hle : (Sq.card : ℝ) ≤ ((J.filter (fun j => |inner ℝ (j.1 - j₀.1) j₀.2| <
        9 * (5 * lam * ρ') ∧ (dist j.2 j₀.2 < 5 * lam * ρ' ∨
          dist j.2 (-j₀.2) < 5 * lam * ρ'))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    calc (Sq.card : ℝ) * (LminA * ((S.filter (fun q => tbH (cls q) = T)).card : ℝ))
        ≤ ((J.filter (fun j => |inner ℝ (j.1 - j₀.1) j₀.2| < 9 * (5 * lam * ρ') ∧
            (dist j.2 j₀.2 < 5 * lam * ρ' ∨ dist j.2 (-j₀.2) < 5 * lam * ρ'))).card : ℝ) *
            (LminA * ((S.filter (fun q => tbH (cls q) = T)).card : ℝ)) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg hLminA (Nat.cast_nonneg _))
      _ ≤ _ := hcc
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero, zero_mul]
    by_cases hJne : J.Nonempty
    · obtain ⟨j, hj⟩ := hJne
      obtain ⟨q, hq, -⟩ := Finset.mem_image.mp hj
      have hLmaxA0 : 0 ≤ LmaxA :=
        le_trans (Nat.cast_nonneg _) (hLmaxA' q (Finset.mem_filter.mp hq).1)
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg nearTubeConst_pos.le 2) hLmaxI)
        hLmaxA0) (Nat.cast_nonneg _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hJne
      rw [hJne, Finset.card_empty, Nat.cast_zero, mul_zero]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.composed_tubes_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeDictionary.lean:77-138, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Composed tubes are not more numerous.** The `ρ`-tubes of the `δ`-tubes of the labels are at
most `nearTubeConst` times the `ρ`-tubes of the labels (`δ ≤ ρ`, `67 ρ ≤ 1/2`). -/
theorem composed_tubes_le {δ ρ : ℝ} (hδ : 0 < δ) (hδρ : 2 * δ ≤ ρ) (hρ2 : 67 * ρ ≤ 1 / 2)
    {S J₀ J₁ : Finset (E2 × E2)} {cls tbA tbH : E2 × E2 → E2 × E2}
    (hcls : ∀ q ∈ S, cls q ∈ J₀) (hJ₀4 : ∀ ℓ ∈ J₀, ‖ℓ.1‖ ≤ 4)
    (htbA : ∀ ℓ ∈ J₀, tbA ℓ ∈ J₀)
    (htbAgeo : ∀ ℓ ∈ J₀, |inner ℝ (ℓ.1 - (tbA ℓ).1) (tbA ℓ).2| < 9 * δ ∧
      (dist ℓ.2 (tbA ℓ).2 < δ ∨ dist ℓ.2 (-(tbA ℓ).2) < δ))
    (htbH : ∀ ℓ ∈ J₀, tbH ℓ ∈ J₁)
    (htbHgeo : ∀ ℓ ∈ J₀, |inner ℝ (ℓ.1 - (tbH ℓ).1) (tbH ℓ).2| < 9 * ρ ∧
      (dist ℓ.2 (tbH ℓ).2 < ρ ∨ dist ℓ.2 (-(tbH ℓ).2) < ρ))
    (hJ₁ : ∀ j ∈ J₁, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hJ₁sep : ∀ x ∈ J₁, ∀ y ∈ J₁, x ≠ y → StripSep ρ x y) :
    ((S.image (fun q => tbH (tbA (cls q)))).card : ℝ) ≤
      nearTubeConst * (S.image (fun q => tbH (cls q))).card := by
  classical
  have hρ : 0 < ρ := by linarith
  set Near : E2 × E2 → Finset (E2 × E2) := fun k =>
    J₁.filter (fun j => ¬ StripSep (67 * ρ) j k ∨ ¬ StripSep (67 * ρ) k j)
    with hNear
  have hsub : S.image (fun q => tbH (tbA (cls q))) ⊆
      (S.image (fun q => tbH (cls q))).biUnion Near := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    have hℓ := hcls q hq
    have hℓa := htbA _ hℓ
    -- the `δ`-tube of `cls q` and `cls q` itself are `(9δ, δ)`-close
    have hclose : |inner ℝ ((tbA (cls q)).1 - (cls q).1) (cls q).2| < 9 * (δ + δ) ∧
        (dist (tbA (cls q)).2 (cls q).2 < δ + δ ∨ dist (tbA (cls q)).2 (-(cls q).2) < δ + δ) := by
      obtain ⟨g1, g2⟩ := htbAgeo _ hℓ
      have hn' := normal_close_symm g2
      have hv : ‖(tbA (cls q)).1 - (cls q).1‖ ≤ 8 := by
        calc ‖(tbA (cls q)).1 - (cls q).1‖ ≤ ‖(tbA (cls q)).1‖ + ‖(cls q).1‖ := norm_sub_le _ _
          _ ≤ 8 := by linarith [hJ₀4 _ hℓa, hJ₀4 _ hℓ]
      have hA : |inner ℝ ((tbA (cls q)).1 - (cls q).1) (tbA (cls q)).2| < 9 * δ := by
        rw [show (tbA (cls q)).1 - (cls q).1 = -((cls q).1 - (tbA (cls q)).1) by abel,
          inner_neg_left, abs_neg]
        exact g1
      have hb := inner_le_of_close hv hA (normal_close_symm hn')
      refine ⟨by linarith, ?_⟩
      rcases hn' with h | h
      · left; linarith
      · right; linarith
    have hnot := tubes_close_of_lines_close (hJ₀4 _ hℓa) (hJ₀4 _ hℓ) (hJ₁ _ (htbH _ hℓa)).1
      (hJ₁ _ (htbH _ hℓ)).1 hclose (htbHgeo _ hℓa) (htbHgeo _ hℓ)
    have h25 : 25 * (δ + δ) + 42 * ρ ≤ 67 * ρ := by linarith
    refine Finset.mem_biUnion.mpr ⟨tbH (cls q), Finset.mem_image_of_mem _ hq, ?_⟩
    refine Finset.mem_filter.mpr ⟨htbH _ hℓa, Or.inl ?_⟩
    intro hs
    exact hnot (stripSep_mono (by linarith) hs)
  have hNearle : ∀ k ∈ S.image (fun q => tbH (cls q)), ((Near k).card : ℝ) ≤ nearTubeConst := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
    exact near_tubes_le (W := 67 * ρ) hρ hρ2 le_rfl hJ₁ hJ₁sep (htbH _ (hcls q hq))
  calc ((S.image (fun q => tbH (tbA (cls q)))).card : ℝ)
      ≤ ((S.image (fun q => tbH (cls q))).biUnion Near).card := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ k ∈ S.image (fun q => tbH (cls q)), ((Near k).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ S.image (fun q => tbH (cls q)), nearTubeConst := Finset.sum_le_sum hNearle
    _ = nearTubeConst * (S.image (fun q => tbH (cls q))).card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fiber_ge_of_balanced, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeDictionary.lean:54-75, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A balanced map has every fiber at least `|S| / (K #image)`. -/
theorem fiber_ge_of_balanced {α β : Type*} [DecidableEq α] [DecidableEq β] {S : Finset α}
    {f : α → β} {K : ℝ} (hbal : Balanced S f K) {q : α} (hq : q ∈ S) :
    (S.card : ℝ) ≤ K * (S.image f).card * (S.filter (fun q' => f q' = f q)).card := by
  classical
  have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := S.image f)
    (fun x hx => Finset.mem_image_of_mem f hx)
  have hfib : ∀ b ∈ S.image f, ((S.filter (fun q' => f q' = b)).card : ℝ) ≤
      K * (S.filter (fun q' => f q' = f q)).card := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have e1 : S.filter (fun q' => f q' = f q) = leafFiber S f q := by
      ext a; simp [leafFiber]
    have e2 : S.filter (fun q' => f q' = f x) = leafFiber S f x := by
      ext a; simp [leafFiber]
    rw [e1, e2]; exact hbal x hx q hq
  calc (S.card : ℝ) = ∑ b ∈ S.image f, ((S.filter (fun q' => f q' = b)).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ _b ∈ S.image f, K * ((S.filter (fun q' => f q' = f q)).card : ℝ) :=
        Finset.sum_le_sum hfib
    _ = K * (S.image f).card * (S.filter (fun q' => f q' = f q)).card := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fiber_le_of_balanced, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeDictionary.lean:28-52, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A balanced map has every fiber at most `K |S| / #image`. -/
theorem fiber_le_of_balanced {α β : Type*} [DecidableEq α] [DecidableEq β] {S : Finset α}
    {f : α → β} {K : ℝ} (hbal : Balanced S f K) {q : α} (hq : q ∈ S) :
    ((S.filter (fun q' => f q' = f q)).card : ℝ) * (S.image f).card ≤ K * S.card := by
  classical
  have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := S.image f)
    (fun x hx => Finset.mem_image_of_mem f hx)
  have hfib : ∀ b ∈ S.image f, ((S.filter (fun q' => f q' = f q)).card : ℝ) ≤
      K * (S.filter (fun q' => f q' = b)).card := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have e1 : S.filter (fun q' => f q' = f q) = leafFiber S f q := by
      ext a; simp [leafFiber]
    have e2 : S.filter (fun q' => f q' = f x) = leafFiber S f x := by
      ext a; simp [leafFiber]
    rw [e1, e2]; exact hbal q hq x hx
  calc ((S.filter (fun q' => f q' = f q)).card : ℝ) * (S.image f).card
      = ∑ _b ∈ S.image f, ((S.filter (fun q' => f q' = f q)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ b ∈ S.image f, K * ((S.filter (fun q' => f q' = b)).card : ℝ) :=
        Finset.sum_le_sum hfib
    _ = K * S.card := by
        rw [← Finset.mul_sum]
        congr 1
        exact_mod_cast h1.symm

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.window_algebra, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLineFrostman.lean:37-103, lib da2150fe199f.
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

/-- The algebra of `HighConfig.window_square_le`. -/
theorem window_algebra {A LT La nS tI tH tC Jc avgI avgH L K Cn Cq Cp aTC R : ℝ}
    (hLa : 0 < La) (hLT : 0 < LT) (htI : 0 < tI) (havgH : 0 < avgH) (havgI : 0 < avgI)
    (hK : 0 < K) (hCn : 0 ≤ Cn) (hR : 0 < R) (haTC : 0 < aTC) (hCp : 0 ≤ Cp)
    (hJc : 0 ≤ Jc) (hA : 0 ≤ A)
    (h1 : A * (La / K * LT) ≤ Cn ^ 2 * (K * nS / tI) * (K * La) * Jc)
    (h2 : nS ≤ K * tC * LT) (h3 : tC ≤ Cn * tH)
    (h4 : tH * (avgH / (K ^ 2 * aTC)) ^ 2 ≤ Cq * L)
    (h5 : (R / (2 * (49 * (K * avgI)))) ^ 2 ≤ Cp * tI) :
    A ≤ (Cn ^ 3 * K ^ 4 * Cq * Cp * (K ^ 2 * aTC) ^ 2 * (2 * (49 * K)) ^ 2 * L / R ^ 2) *
      (avgI / avgH) ^ 2 * Jc := by
  -- step 1: clear `La / K` and `tI`
  have e1 : A * LT * tI ≤ Cn ^ 2 * K ^ 3 * nS * Jc := by
    have hpos : 0 < K * tI / La := by positivity
    have := mul_le_mul_of_nonneg_right h1 hpos.le
    have l : A * (La / K * LT) * (K * tI / La) = A * LT * tI := by
      field_simp
    have rr : Cn ^ 2 * (K * nS / tI) * (K * La) * Jc * (K * tI / La) =
        Cn ^ 2 * K ^ 3 * nS * Jc := by
      field_simp
    linarith
  -- step 2: `nS ≤ K Cn tH LT`, cancel `LT`
  have e2 : A * tI ≤ Cn ^ 3 * K ^ 4 * tH * Jc := by
    have hnS : nS ≤ K * Cn * tH * LT := by
      calc nS ≤ K * tC * LT := h2
        _ ≤ K * (Cn * tH) * LT := by
            apply mul_le_mul_of_nonneg_right _ hLT.le
            exact mul_le_mul_of_nonneg_left h3 hK.le
        _ = K * Cn * tH * LT := by ring
    have h' : A * LT * tI ≤ Cn ^ 2 * K ^ 3 * (K * Cn * tH * LT) * Jc := by
      calc A * LT * tI ≤ Cn ^ 2 * K ^ 3 * nS * Jc := e1
        _ ≤ Cn ^ 2 * K ^ 3 * (K * Cn * tH * LT) * Jc := by
            apply mul_le_mul_of_nonneg_right _ hJc
            exact mul_le_mul_of_nonneg_left hnS (by positivity)
    have h'' : LT * (A * tI) ≤ LT * (Cn ^ 3 * K ^ 4 * tH * Jc) := by
      have : Cn ^ 2 * K ^ 3 * (K * Cn * tH * LT) * Jc = LT * (Cn ^ 3 * K ^ 4 * tH * Jc) := by ring
      nlinarith
    exact le_of_mul_le_mul_left h'' hLT
  -- step 3: bound `tH` above and `tI` below
  have htH' : tH ≤ Cq * L * (K ^ 2 * aTC) ^ 2 / avgH ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : tH * (avgH / (K ^ 2 * aTC)) ^ 2 * (K ^ 2 * aTC) ^ 2 = tH * avgH ^ 2 := by
      field_simp
    nlinarith [h4, sq_nonneg (K ^ 2 * aTC)]
  have htI' : R ^ 2 ≤ Cp * tI * (2 * (49 * (K * avgI))) ^ 2 := by
    have : (R / (2 * (49 * (K * avgI)))) ^ 2 * (2 * (49 * (K * avgI))) ^ 2 = R ^ 2 := by
      field_simp
    nlinarith [h5, sq_nonneg (2 * (49 * (K * avgI)))]
  -- combine
  have hfin : A * R ^ 2 ≤ Cn ^ 3 * K ^ 4 * tH * Jc * (Cp * (2 * (49 * (K * avgI))) ^ 2) := by
    calc A * R ^ 2 ≤ A * (Cp * tI * (2 * (49 * (K * avgI))) ^ 2) :=
          mul_le_mul_of_nonneg_left htI' hA
      _ = (A * tI) * (Cp * (2 * (49 * (K * avgI))) ^ 2) := by ring
      _ ≤ Cn ^ 3 * K ^ 4 * tH * Jc * (Cp * (2 * (49 * (K * avgI))) ^ 2) :=
          mul_le_mul_of_nonneg_right e2 (by positivity)
  have hfin2 : A * R ^ 2 ≤ Cn ^ 3 * K ^ 4 * (Cq * L * (K ^ 2 * aTC) ^ 2 / avgH ^ 2) * Jc *
      (Cp * (2 * (49 * (K * avgI))) ^ 2) := by
    refine hfin.trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hJc
    exact mul_le_mul_of_nonneg_left htH' (by positivity)
  have hfin3 := (le_div_iff₀ (by positivity : (0:ℝ) < R ^ 2)).mpr hfin2
  calc A ≤ Cn ^ 3 * K ^ 4 * (Cq * L * (K ^ 2 * aTC) ^ 2 / avgH ^ 2) * Jc *
        (Cp * (2 * (49 * (K * avgI))) ^ 2) / R ^ 2 := hfin3
    _ = (Cn ^ 3 * K ^ 4 * Cq * Cp * (K ^ 2 * aTC) ^ 2 * (2 * (49 * K)) ^ 2 * L / R ^ 2) *
        (avgI / avgH) ^ 2 * Jc := by
        field_simp

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.window_square_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLineFrostman.lean:110-241, lib da2150fe199f.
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

/-- **Chart squares of a window tube at a third palette index `i`.** -/
theorem HighConfig.window_square_le (hC : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {a h i : ℕ} (ha : a ≤ n) (hh : h ≤ n) (hi : i ≤ n)
    (hδw : palScale r n a ≤ palScale r n i) (hw67 : 67 * palScale r n i ≤ 1 / 2)
    (hrw : 2 * r ≤ palScale r n i)
    (hδρ : 2 * palScale r n a ≤ palScale r n h) (hrρ : 10 * r ≤ palScale r n h)
    (hρ142 : 142 * palScale r n h ≤ 1 / 2)
    (hbal2 : Balanced S (fun q => tb h (tb a (cls q))) (r ^ (-ε)))
    {T : E2 × E2} (hT : T ∈ S.image (fun q => tb h (tb a (cls q))))
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) {c : ℝ} (hrc : r ≤ c)
    (hcfar : r ^ (-κ) * c ^ (1 - s) ≤ 1 / 2) (KY : ℕ)
    (hKY : ((S.image Prod.fst).card : ℝ) ≤ 2 ^ KY)
    {v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hv : ‖v‖ = 1) {cT aT lam ρ' : ℝ} (hlam : 0 < lam) (hρ' : 0 < ρ')
    (hWw : 5 * lam * ρ' ≤ palScale r n i)
    (hJt : ∀ j ∈ windowLines S cls tb a h T,
      ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 ∧ 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|) (x y : ℝ) :
    (((windowLines S cls tb a h T).filter (fun j => |(tubeLine v cT aT lam j).1 - x| ≤ ρ' ∧
        |(tubeLine v cT aT lam j).2 - y| ≤ ρ')).card : ℝ) ≤
      winConst r s ε (r ^ (-ε)) c (palScale r n i)
          (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY (S.image cls).card *
        (arcAvg (palScale r n i) S p₀ / arcAvg (palScale r n h) S p₀) ^ 2 *
          (windowLines S cls tb a h T).card := by
  classical
  have hr := hC.fail.r_pos
  set K := r ^ (-ε) with hKdef
  have hK : 0 < K := Real.rpow_pos_of_pos hr _
  have hpal : ∀ j : ℕ, 0 < palScale r n j := fun j =>
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hr _) _
  set δ := palScale r n a with hδdef
  set ρ := palScale r n h with hρdef
  set w := palScale r n i with hwdef
  have hδ : 0 < δ := hpal a
  obtain ⟨htbJ₁a, htbJ₀a, hJ₀4, hJ₁na, hJ₁sepa, htbgeoa⟩ := hC.tube_facts ha
  obtain ⟨htbJ₁h, htbJ₀h, -, hJ₁nh, hJ₁seph, htbgeoh⟩ := hC.tube_facts hh
  obtain ⟨htbJ₁i, htbJ₀i, -, hJ₁ni, hJ₁sepi, htbgeoi⟩ := hC.tube_facts hi
  have hcls : ∀ q ∈ S, cls q ∈ J₀ := fun q hq => (hC.label_facts hq).2.2.2.1
  obtain ⟨qT, hqTS, hqTT⟩ := Finset.mem_image.mp hT
  -- label counts of the `δ`-tubes
  set La : ℝ := ((S.filter (fun q' => tb a (cls q') = tb a (cls qT))).card : ℝ) with hLa
  have hLapos : 0 < La := by
    have hmem : qT ∈ S.filter (fun q' => tb a (cls q') = tb a (cls qT)) :=
      Finset.mem_filter.mpr ⟨hqTS, rfl⟩
    rw [hLa]; exact_mod_cast Finset.card_pos.mpr ⟨qT, hmem⟩
  have hbalA := hC.bal_tube a ha
  have hfibA : ∀ q ∈ S, leafFiber S (fun q => tb a (cls q)) q =
      S.filter (fun q' => tb a (cls q') = tb a (cls q)) := by
    intro q _; ext x; simp [leafFiber]
  have hLminA' : ∀ q ∈ S, La / K ≤ ((S.filter (fun q' => tb a (cls q') = tb a (cls q))).card : ℝ) := by
    intro q hq
    have := hbalA qT hqTS q hq
    rw [hfibA qT hqTS, hfibA q hq] at this
    rw [div_le_iff₀ hK]; linarith
  have hLmaxA' : ∀ q ∈ S, ((S.filter (fun q' => tb a (cls q') = tb a (cls q))).card : ℝ) ≤ K * La := by
    intro q hq
    have := hbalA q hq qT hqTS
    rw [hfibA qT hqTS, hfibA q hq] at this
    exact this
  -- label counts of the `w`-tubes
  set nS : ℝ := (S.card : ℝ) with hnS
  set tI : ℝ := ((S.image (fun q => tb i (cls q))).card : ℝ) with htI
  have htIpos : 0 < tI := by
    rw [htI]; exact_mod_cast Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hqTS⟩
  have hLmaxI' : ∀ k' ∈ J₁ i, ((S.filter (fun q => tb i (cls q) = k')).card : ℝ) ≤ K * nS / tI := by
    intro k' _
    by_cases hk : ∃ q ∈ S, tb i (cls q) = k'
    · obtain ⟨q, hq, rfl⟩ := hk
      have hf := fiber_le_of_balanced (hC.bal_tube i hi) hq
      rw [le_div_iff₀ htIpos]
      exact hf
    · push Not at hk
      have : S.filter (fun q => tb i (cls q) = k') = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact hk q
      rw [this, Finset.card_empty, Nat.cast_zero]
      positivity
  -- the square count (`coarse_square_count` with the composed outer map)
  have hJt' : ∀ j ∈ (S.filter (fun q => tb h (tb a (cls q)) = T)).image (fun q => tb a (cls q)),
      ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 ∧ 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)| := hJt
  have hsq := coarse_square_count (S := S) (J₀ := J₀) (J₁ := J₁ i) (cls := cls) (tbA := tb a)
    (tbI := tb i) (tbH := fun ℓ => tb h (tb a ℓ)) (T := T) (c := x) (a := y) (cT := cT) (aT := aT)
    hv hlam hρ' hδ hδw hw67 hWw (by positivity) (by positivity)
    hcls hJ₀4 htbJ₀a htbgeoa htbJ₁i htbgeoi hJ₁ni hJ₁sepi hLminA' hLmaxA' hLmaxI' hJt'
  -- `L_T`: the labels of `T`, against all labels (composed balance)
  set LT : ℝ := ((S.filter (fun q => tb h (tb a (cls q)) = T)).card : ℝ) with hLT
  have hLTpos : 0 < LT := by
    rw [hLT]; exact_mod_cast Finset.card_pos.mpr ⟨qT, Finset.mem_filter.mpr ⟨hqTS, hqTT⟩⟩
  set tC : ℝ := ((S.image (fun q => tb h (tb a (cls q)))).card : ℝ) with htC
  have h2 : nS ≤ K * tC * LT := by
    have := fiber_ge_of_balanced hbal2 hqTS
    rw [hqTT] at this
    exact this
  set tH : ℝ := ((S.image (fun q => tb h (cls q))).card : ℝ) with htH
  have h3 : tC ≤ nearTubeConst * tH :=
    composed_tubes_le hδ hδρ (by linarith) hcls hJ₀4 htbJ₀a htbgeoa htbJ₁h htbgeoh hJ₁nh hJ₁seph
  have h4 := hC.tubes_upper hs0 hs1 hh hrρ hρ142 hp₀ hrc hcfar
  have h5 := hC.tubes_lower hi hrw (by linarith) hp₀ KY hKY
  -- arc averages are positive
  have havg : ∀ j : ℕ, 0 < arcAvg (palScale r n j) S p₀ := by
    intro j
    obtain ⟨q₀, hq₀S, hq₀p⟩ := Finset.mem_image.mp hp₀
    have hne : (bushOf S p₀).Nonempty := ⟨q₀.2, by rw [mem_bushOf, ← hq₀p]; exact hq₀S⟩
    unfold arcAvg
    have h1 : (0 : ℝ) < (bushOf S p₀).card := by exact_mod_cast Finset.card_pos.mpr hne
    have h2 : (0 : ℝ) < ((bushOf S p₀).image (arcOf (palScale r n j))).card := by
      exact_mod_cast Finset.card_pos.mpr (hne.image _)
    positivity
  have hR : 0 < r ^ (ε - s) := Real.rpow_pos_of_pos hr _
  have haTC : 0 < arcTubeConst := by rw [arcTubeConst]; norm_num
  have hCp : 0 ≤ pinConst w (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY := by
    unfold pinConst
    have hQ : (0 : ℝ) < ((S.image Prod.fst).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hqTS⟩
    have hw0 : 0 < w := hpal i
    have h26 : 0 ≤ Real.log (1 / (26 * w)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (mul_pos (by norm_num) hw0)]; linarith
    have e1 : 0 ≤ 64 * (26 * w) / w + 2 := by positivity
    have e2 : 0 ≤ 36 * (26 * w) / w + 2 := by positivity
    have e3 : 0 ≤ r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ) := by
      have := Real.rpow_nonneg hr.le (-ε); positivity
    positivity
  have hfinal := window_algebra (A := (((windowLines S cls tb a h T).filter (fun j =>
      |(tubeLine v cT aT lam j).1 - x| ≤ ρ' ∧ |(tubeLine v cT aT lam j).2 - y| ≤ ρ')).card : ℝ))
    (LT := LT) (La := La) (nS := nS) (tI := tI) (tH := tH) (tC := tC)
    (Jc := ((windowLines S cls tb a h T).card : ℝ))
    (avgI := arcAvg w S p₀) (avgH := arcAvg ρ S p₀) (L := ((S.image cls).card : ℝ)) (K := K)
    (Cn := nearTubeConst) (Cq := quadConst r s ε K c)
    (Cp := pinConst w (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY) (aTC := arcTubeConst)
    (R := r ^ (ε - s)) hLapos hLTpos htIpos (havg h) (havg i) hK nearTubeConst_pos.le hR haTC hCp
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hsq h2 h3 h4 h5
  unfold winConst
  exact hfinal

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.image_arcOf_eq_cellOf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLineFrostman.lean:245-247, lib da2150fe199f.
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

/-- `arcOf` and `cellOf` are the same square cells. -/
theorem image_arcOf_eq_cellOf (Q : Finset E2) (ρ : ℝ) :
    Q.image (arcOf ρ) = Q.image (cellOf ρ) := rfl

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.arcAvg_ratio_eq, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLineFrostman.lean:249-271, lib da2150fe199f.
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

/-- The ratio of two arc averages of a reference pin is a power of the palette base: the arcs
are counted by the bush profile. -/
theorem arcAvg_ratio_eq {r : ℝ} {n : ℕ} (hr : 0 < r) (hr1 : r < 1) (hn : 0 < n)
    {S : Finset (E2 × E2)} {p₀ : E2} (hne : (bushOf S p₀).Nonempty) (i h : ℕ) :
    arcAvg (palScale r n i) S p₀ / arcAvg (palScale r n h) S p₀ =
      palBase r n ^ (bushProfile r n S p₀ h - bushProfile r n S p₀ i) := by
  have hB := palBase_gt_one hr hr1 hn
  have hcount : ∀ j : ℕ, (((bushOf S p₀).image (arcOf (palScale r n j))).card : ℝ) =
      palBase r n ^ (bushProfile r n S p₀ j) := by
    intro j
    rw [image_arcOf_eq_cellOf]
    unfold bushProfile cellProfile
    rw [Real.rpow_logb (by linarith) (by linarith : palBase r n ≠ 1)
      (by exact_mod_cast cellCount_pos hne _)]
    rfl
  unfold arcAvg
  rw [hcount i, hcount h]
  have hbush : (0 : ℝ) < (bushOf S p₀).card := by exact_mod_cast Finset.card_pos.mpr hne
  have hBpos : 0 < palBase r n := by linarith
  rw [Real.rpow_sub hBpos]
  have h1 : 0 < palBase r n ^ (bushProfile r n S p₀ i) := Real.rpow_pos_of_pos hBpos _
  have h2 : 0 < palBase r n ^ (bushProfile r n S p₀ h) := Real.rpow_pos_of_pos hBpos _
  field_simp

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.arcAvg_ratio_sq_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLineFrostman.lean:273-297, lib da2150fe199f.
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

/-- With near-uniform bushes `|F t - s t| ≤ d n`, the squared arc-average ratio is at most
`(palScale i / palScale h) ^ (2 s) · r ^ (-4 d)`. -/
theorem arcAvg_ratio_sq_le {r s d : ℝ} {n : ℕ} (hr : 0 < r) (hr1 : r < 1) (hn : 0 < n)
    {S : Finset (E2 × E2)} {p₀ : E2} (hne : (bushOf S p₀).Nonempty) {i h : ℕ} (hi : i ≤ n)
    (hh : h ≤ n) (hunif : ∀ t : ℕ, t ≤ n → |bushProfile r n S p₀ t - s * t| ≤ d * n) :
    (arcAvg (palScale r n i) S p₀ / arcAvg (palScale r n h) S p₀) ^ 2 ≤
      (palScale r n i / palScale r n h) ^ (2 * s) * r ^ (-(4 * d)) := by
  have hB := palBase_gt_one hr hr1 hn
  have hBpos : 0 < palBase r n := by linarith
  rw [arcAvg_ratio_eq hr hr1 hn hne i h]
  have hFi := abs_le.mp (hunif i hi)
  have hFh := abs_le.mp (hunif h hh)
  have hexp : bushProfile r n S p₀ h - bushProfile r n S p₀ i ≤ s * ((h : ℝ) - i) + 2 * d * n := by
    linarith [hFi.1, hFh.2]
  have hratio : palScale r n i / palScale r n h = palBase r n ^ ((h : ℝ) - i) := by
    unfold palScale
    rw [← Real.rpow_sub hBpos]
    congr 1; ring
  have hr4 : r ^ (-(4 * d)) = palBase r n ^ ((n : ℝ) * (4 * d)) := by
    rw [rpow_eq_palBase hr hn]; congr 1; ring
  rw [hratio, hr4, ← Real.rpow_mul hBpos.le, ← Real.rpow_add hBpos, ← Real.rpow_natCast,
    ← Real.rpow_mul hBpos.le]
  apply Real.rpow_le_rpow_of_exponent_le hB.le
  push_cast
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

end WZAdaptation
