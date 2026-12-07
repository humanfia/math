import Submission.Lib.BR3ScalarExpansion.Part1

/-! Allowed LOT-tree reuse. Each declaration below retains the attribution
returned by `lot search --global --use`; owned namespaces have been renamed. -/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.grid_card_lower, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GridFrostmanLower.lean:12-33, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- The number of occupied grid cells has the usual Frostman lower bound. -/
theorem RealFiniteFrostman.grid_card_lower {δ C σ : ℝ} {A : Finset ℝ}
    (hAF : RealFiniteFrostman δ C σ A) (hδ : 0 < δ) (hA : A.Nonempty) :
    1 ≤ ((A.image (realGridIndex δ)).card : ℝ) * C * δ ^ σ := by
  classical
  let G := A.image (realGridIndex δ)
  let e := Fintype.equivFin G
  let cc (i : Fin (Fintype.card G)) := δ * ((e.symm i).1 : ℝ)
  have hcov : Covers δ (↑A : Set ℝ) cc := by
    intro a ha
    have hag : realGridIndex δ a ∈ G := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    refine Set.mem_iUnion.mpr ⟨e ⟨realGridIndex δ a, hag⟩, ?_⟩
    change dist a (δ * ((e.symm (e ⟨realGridIndex δ a, hag⟩)).1 : ℝ)) ≤ δ
    rw [Equiv.symm_apply_apply, Real.dist_eq, abs_of_nonneg (realGridIndex_error hδ a).1]
    exact (realGridIndex_error hδ a).2.le
  have hcount := Submission.Lib.BR3ScalarExpansion.wz_separated_projection_dichotomy.card_le_cover_mul_fiber_bound A id
    (show Covers δ (id '' (↑A : Set ℝ)) cc by simpa only [Set.image_id] using hcov)
    (fun i => hAF (cc i) δ le_rfl)
  rw [Fintype.card_coe] at hcount
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  apply (mul_le_mul_iff_left₀ hAp).mp
  convert hcount using 1 <;> ring

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.fourProductDifference, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/HalfRatioProjection.lean:12-13, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

noncomputable def fourProductDifference (A : Finset ℝ) : Finset ℝ :=
  ((A * A - A * A) + (A * A - A * A)) + ((A * A - A * A) + (A * A - A * A))

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.Covers.of_real_sum_left, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RingCoverDichotomy.lean:13-20, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

theorem Covers.of_real_sum_left {δ a : ℝ} {A B : Finset ℝ} (ha : a ∈ A)
    {m : ℕ} {cc : Fin m → ℝ} (h : Covers δ (↑(A + B) : Set ℝ) cc) :
    Covers δ (↑B : Set ℝ) (fun j => cc j - a) := by
  intro b hb
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (h (Finset.add_mem_add ha hb))
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  simpa only [Metric.mem_closedBall, Real.dist_eq,
    show b - (cc j - a) = a + b - cc j by ring] using hj

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.LargeDenominatorRatios, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/DenseRatioProducts.lean:12-13, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

def LargeDenominatorRatios (q : ℝ) (A : Finset ℝ) : Set ℝ :=
  {t | ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, q ≤ |c - d| ∧ t = (a - b) / (c - d)}

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.Covers.ratio_projection, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/DenseRatioProducts.lean:15-46, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

theorem Covers.ratio_projection {δ q : ℝ} (hδ : 0 ≤ δ) (hq : 0 < q)
    {A : Finset ℝ} {t : ℝ} (ht : t ∈ LargeDenominatorRatios q A)
    {m : ℕ} {cc : Fin m → ℝ}
    (hcov : Covers δ (↑((A * A - A * A) + (A * A - A * A)) : Set ℝ) cc) :
    ∃ centers : Fin m → ℝ,
      Covers (δ / q) ((fun p : ℝ × ℝ => p.1 + t * p.2) ''
        (↑(A ×ˢ A) : Set (ℝ × ℝ))) centers := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hden, rfl⟩ := ht
  have hdenp : 0 < |c - d| := hq.trans_le hden
  have hne : c - d ≠ 0 := abs_pos.mp hdenp
  refine ⟨fun j => cc j / (c - d), ?_⟩
  rintro z ⟨p, hp, rfl⟩
  have hp' := Finset.mem_product.mp hp
  have hmem : (c - d) * (p.1 + (a - b) / (c - d) * p.2) ∈
      (A * A - A * A) + (A * A - A * A) := by
    have hid : (c - d) * (p.1 + (a - b) / (c - d) * p.2) =
        (c * p.1 - d * p.1) + (a * p.2 - b * p.2) := by field_simp
    rw [hid]
    exact Finset.add_mem_add
      (Finset.sub_mem_sub (Finset.mul_mem_mul hc hp'.1) (Finset.mul_mem_mul hd hp'.1))
      (Finset.sub_mem_sub (Finset.mul_mem_mul ha hp'.2) (Finset.mul_mem_mul hb hp'.2))
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hmem)
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  change dist (p.1 + (a - b) / (c - d) * p.2) (cc j / (c - d)) ≤ δ / q
  have hid : p.1 + (a - b) / (c - d) * p.2 - cc j / (c - d) =
      ((c - d) * (p.1 + (a - b) / (c - d) * p.2) - cc j) / (c - d) := by
    field_simp
  rw [Real.dist_eq, hid, abs_div]
  exact (div_le_div_of_nonneg_right (show |(c - d) *
    (p.1 + (a - b) / (c - d) * p.2) - cc j| ≤ δ by
      simpa only [Metric.mem_closedBall, Real.dist_eq] using hj) hdenp.le).trans
        (div_le_div_of_nonneg_left hδ hq hden)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.LargeDenominatorRatios.finite, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RatioDichotomy.lean:11-20, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem LargeDenominatorRatios.finite (q : ℝ) (A : Finset ℝ) :
    (LargeDenominatorRatios q A).Finite := by
  classical
  let P := ((A ×ˢ A) ×ˢ (A ×ˢ A)).image
    (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 - p.1.2) / (p.2.1 - p.2.2))
  apply P.finite_toSet.subset
  rintro t ⟨a, ha, b, hb, c, hc, d, hd, hcd, rfl⟩
  exact Finset.mem_image.mpr ⟨((a, b), (c, d)),
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩,
      Finset.mem_product.mpr ⟨hc, hd⟩⟩, rfl⟩

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.LargeDenominatorRatios.zero_one, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RatioDichotomy.lean:22-28, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem LargeDenominatorRatios.zero_one {q : ℝ} (hq : 0 < q) {A : Finset ℝ}
    (hpair : ∃ c ∈ A, ∃ d ∈ A, q ≤ |c - d|) :
    (0 : ℝ) ∈ LargeDenominatorRatios q A ∧ (1 : ℝ) ∈ LargeDenominatorRatios q A := by
  obtain ⟨c, hc, d, hd, hcd⟩ := hpair
  have hne : c - d ≠ 0 := abs_pos.mp (hq.trans_le hcd)
  exact ⟨⟨c, hc, c, hc, c, hc, d, hd, hcd, by simp⟩,
    ⟨c, hc, d, hd, c, hc, d, hd, hcd, by simp [hne]⟩⟩

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.half_invariant_dense, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/HalfEscape.lean:10-41, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- Approximate invariance under the two contractions generating the unit
interval forces density in that interval. -/
theorem half_invariant_dense {T : Set ℝ} (hTc : IsCompact T) (hT : T.Nonempty)
    {h : ℝ}
    (hinv : ∀ r ∈ T, ∀ b : ℝ, b = 0 ∨ b = 1 →
      ∃ s ∈ T, dist ((r + b) / 2) s ≤ h) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ T, dist x s ≤ 2 * h := by
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (Metric.continuous_infDist_pt T).continuousOn
  have hmax' := isMaxOn_iff.mp hmax
  obtain ⟨b, y, hb, hy, hxy⟩ : ∃ b y : ℝ, (b = 0 ∨ b = 1) ∧
      y ∈ Set.Icc (0 : ℝ) 1 ∧ x₀ = (y + b) / 2 := by
    by_cases hx : x₀ ≤ 1 / 2
    · exact ⟨0, 2 * x₀, Or.inl rfl, ⟨by linarith [hx₀.1], by linarith⟩, by ring⟩
    · exact ⟨1, 2 * x₀ - 1, Or.inr rfl, ⟨by linarith, by linarith [hx₀.2]⟩, by ring⟩
  obtain ⟨r, hr, hyr⟩ := hTc.exists_infDist_eq_dist hT y
  obtain ⟨s, hs, hzs⟩ := hinv r hr b hb
  have hdist : dist x₀ ((r + b) / 2) = dist y r / 2 := by
    rw [hxy, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div]
    norm_num
  have hbound : Metric.infDist x₀ T ≤ Metric.infDist x₀ T / 2 + h := by
    calc Metric.infDist x₀ T ≤ dist x₀ s := Metric.infDist_le_dist_of_mem hs
      _ ≤ dist x₀ ((r + b) / 2) + dist ((r + b) / 2) s := dist_triangle _ _ _
      _ ≤ dist y r / 2 + h := by rw [hdist]; linarith
      _ = Metric.infDist y T / 2 + h := by rw [hyr]
      _ ≤ Metric.infDist x₀ T / 2 + h := by linarith [hmax' y hy]
  intro x hx
  obtain ⟨s, hs, hxs⟩ := hTc.exists_infDist_eq_dist hT x
  refine ⟨s, hs, ?_⟩
  rw [← hxs]
  linarith [hmax' x hx]

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.exists_half_escape, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/HalfEscape.lean:43-55, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem exists_half_escape {T : Set ℝ} (hTc : IsCompact T) (hT : T.Nonempty)
    {h : ℝ} (hgap : ∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ T, 2 * h < dist x s) :
    ∃ r ∈ T, ∃ b : ℝ, (b = 0 ∨ b = 1) ∧ ∀ s ∈ T, h < dist ((r + b) / 2) s := by
  classical
  by_contra hn
  push Not at hn
  have hinv : ∀ r ∈ T, ∀ b : ℝ, b = 0 ∨ b = 1 →
      ∃ s ∈ T, dist ((r + b) / 2) s ≤ h := by
    intro r hr b hb
    exact hn r hr b hb
  obtain ⟨x, hx, hfar⟩ := hgap
  obtain ⟨s, hs, hxs⟩ := half_invariant_dense hTc hT hinv x hx
  exact (not_lt_of_ge hxs) (hfar s hs)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.bounded_large_ratio_dichotomy, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/BoundedRatioDichotomy.lean:10-50, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- The escaping ratio may be chosen in the unit interval. This controls
the diameter of the numerator projection in the product sumset. -/
theorem bounded_large_ratio_dichotomy {q h : ℝ} (hq : 0 < q) (A : Finset ℝ)
    (hpair : ∃ c ∈ A, ∃ d ∈ A, q ≤ |c - d|) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ LargeDenominatorRatios q A,
      t ∈ Set.Icc (0 : ℝ) 1 ∧ dist t x ≤ 2 * h) ∨
    ∃ r ∈ LargeDenominatorRatios q A, r ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ b : ℝ, (b = 0 ∨ b = 1) ∧
        ∀ s ∈ LargeDenominatorRatios q A, h < dist ((r + b) / 2) s := by
  classical
  let T := LargeDenominatorRatios q A ∩ Set.Icc (0 : ℝ) 1
  have h01 := LargeDenominatorRatios.zero_one hq hpair
  have hT0 : (0 : ℝ) ∈ T := ⟨h01.1, by constructor <;> norm_num⟩
  have hT1 : (1 : ℝ) ∈ T := ⟨h01.2, by constructor <;> norm_num⟩
  by_cases hdense : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ T, dist t x ≤ 2 * h
  · exact Or.inl (fun x hx => by
      obtain ⟨t, ht, htx⟩ := hdense x hx
      exact ⟨t, ht.1, ht.2, htx⟩)
  · right
    push Not at hdense
    obtain ⟨x, hx, hfar⟩ := hdense
    obtain ⟨r, hr, b, hb, hescape⟩ := exists_half_escape
      ((LargeDenominatorRatios.finite q A).inter_of_left _).isCompact ⟨0, hT0⟩
      ⟨x, hx, fun s hs => by simpa only [dist_comm] using hfar s hs⟩
    refine ⟨r, hr.1, hr.2, b, hb, ?_⟩
    have hy : (r + b) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
      rcases hb with rfl | rfl <;> constructor <;> linarith [hr.2.1, hr.2.2]
    intro s hs
    by_cases hs0 : 0 ≤ s
    · by_cases hs1 : s ≤ 1
      · exact hescape s ⟨hs, hs0, hs1⟩
      · have hdist : dist ((r + b) / 2) 1 ≤ dist ((r + b) / 2) s := by
          rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [hy.2]),
            abs_of_nonpos (by linarith [hy.2])]
          linarith
        exact (hescape 1 hT1).trans_le hdist
    · have hdist : dist ((r + b) / 2) 0 ≤ dist ((r + b) / 2) s := by
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [hy.1]),
          abs_of_nonneg (by linarith [hy.1])]
        linarith
      exact (hescape 0 hT0).trans_le hdist

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.IndexedRealFrostman, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/SlopeDirections.lean:62-65, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

def IndexedRealFrostman {I : Type*} [Fintype I] (δ C : ℝ) (t : I → ℝ) : Prop :=
  ∀ x r : ℝ, δ ≤ r →
    ((Finset.univ.filter (fun i => dist (t i) x ≤ r)).card : ℝ) ≤
      C * r * (Fintype.card I : ℝ)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.perturbed_grid_frostman, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/DenseSlopes.lean:10-53, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem perturbed_grid_frostman {δ : ℝ} {N : ℕ} (hδ : 0 < δ) (hN : 0 < N)
    (hδN : 1 ≤ δ * (N : ℝ)) (t : Fin N → ℝ)
    (hclose : ∀ i, dist (t i) ((i : ℕ) / (N : ℝ)) ≤ δ) :
    IndexedRealFrostman δ 5 t := by
  classical
  intro x r hr
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let S := Finset.univ.filter (fun i => dist (t i) x ≤ r)
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    let b := S.max' hS
    have ha : a ∈ S := S.min'_mem hS
    have hb : b ∈ S := S.max'_mem hS
    have hab : a ≤ b := S.min'_le_max' hS
    have hsub : S ⊆ Finset.Icc a b := by
      intro i hi
      exact Finset.mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
    have hcard : (S.card : ℝ) ≤ (b : ℕ) + 1 - (a : ℕ) := by
      have hh := Finset.card_le_card hsub
      rw [Fin.card_Icc] at hh
      have hle : (a : ℕ) ≤ (b : ℕ) + 1 := by exact Nat.le_succ_of_le hab
      exact_mod_cast hh
    have hga : dist ((a : ℕ) / (N : ℝ)) x ≤ δ + r := by
      calc dist ((a : ℕ) / (N : ℝ)) x ≤ dist ((a : ℕ) / (N : ℝ)) (t a) + dist (t a) x :=
          dist_triangle _ _ _
        _ ≤ δ + r := add_le_add (by simpa only [dist_comm] using hclose a) (Finset.mem_filter.mp ha).2
    have hgb : dist ((b : ℕ) / (N : ℝ)) x ≤ δ + r := by
      calc dist ((b : ℕ) / (N : ℝ)) x ≤ dist ((b : ℕ) / (N : ℝ)) (t b) + dist (t b) x :=
          dist_triangle _ _ _
        _ ≤ δ + r := add_le_add (by simpa only [dist_comm] using hclose b) (Finset.mem_filter.mp hb).2
    have hgap : ((b : ℕ) : ℝ) - (a : ℕ) ≤ (2 * (δ + r)) * (N : ℝ) := by
      have ha' := abs_le.mp (show |(a : ℕ) / (N : ℝ) - x| ≤ δ + r by simpa only [Real.dist_eq] using hga)
      have hb' := abs_le.mp (show |(b : ℕ) / (N : ℝ) - x| ≤ δ + r by simpa only [Real.dist_eq] using hgb)
      have hh : (b : ℕ) / (N : ℝ) - (a : ℕ) / (N : ℝ) ≤ 2 * (δ + r) := by linarith
      rw [← sub_div, div_le_iff₀ hNr] at hh
      exact hh
    have hdr := mul_le_mul_of_nonneg_right hr hNr.le
    change (S.card : ℝ) ≤ 5 * r * (Fintype.card (Fin N) : ℝ)
    rw [Fintype.card_fin]
    nlinarith
  · change (S.card : ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    have hrp : 0 < r := hδ.trans_le hr
    positivity

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.exists_frostman_slopes_of_dense, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/DenseSlopes.lean:55-74, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- A dense family of slopes in the unit interval supports a finite
indexed family with a uniform one-dimensional Frostman bound. -/
theorem exists_frostman_slopes_of_dense {δ : ℝ} (hδ : 0 < δ) (T : Set ℝ)
    (hdense : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ T, t ∈ Set.Icc (0 : ℝ) 1 ∧ dist t x ≤ δ) :
    ∃ (N : ℕ) (t : Fin N → ℝ), 0 < N ∧ (∀ i, t i ∈ T ∧ t i ∈ Set.Icc (0 : ℝ) 1) ∧
      IndexedRealFrostman δ 5 t := by
  classical
  let N := ⌈δ⁻¹⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (inv_pos.mpr hδ)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hδN : 1 ≤ δ * (N : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (Nat.le_ceil δ⁻¹) hδ.le
    simpa only [mul_inv_cancel₀ hδ.ne'] using hh
  have hgrid (i : Fin N) : (i : ℕ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · apply (div_le_one hNr).mpr
      exact_mod_cast i.isLt.le
  choose t htT hti htclose using fun i : Fin N => hdense _ (hgrid i)
  exact ⟨N, t, hN, fun i => ⟨htT i, hti i⟩, perturbed_grid_frostman hδ hN hδN t htclose⟩

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.Plane, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Basic.lean:8-8, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric
open scoped NNReal ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.IndexedFrostman, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/IndexedDirections.lean:9-12, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric

/-- Counting Frostman condition on an indexed family; repetitions are allowed. -/
def IndexedFrostman {I : Type*} [Fintype I] (δ C : ℝ) (f : I → Plane) : Prop :=
  ∀ (x : Plane) (r : ℝ), δ ≤ r →
    ((Finset.univ.filter (fun i => dist (f i) x ≤ r)).card : ℝ) ≤ C * r * (Fintype.card I : ℝ)

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.cartesianPoint, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/CartesianFrostman.lean:13-13, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

noncomputable def cartesianPoint (p : ℝ × ℝ) : Plane := WithLp.toLp 2 ![p.1, p.2]

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.slope_vector_norm, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/SlopeDirections.lean:16-18, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem slope_vector_norm (t : ℝ) : 1 ≤ ‖cartesianPoint (1, t)‖ := by
  have h := PiLp.norm_apply_le (cartesianPoint (1, t)) 0
  simpa [cartesianPoint] using h

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.unitSlope, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/SlopeDirections.lean:13-14, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

noncomputable def unitSlope (t : ℝ) : Plane :=
  ‖cartesianPoint (1, t)‖⁻¹ • cartesianPoint (1, t)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.unitSlope_one, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/SlopeDirections.lean:34-35, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem unitSlope_one (t : ℝ) : unitSlope t 1 = ‖cartesianPoint (1, t)‖⁻¹ * t := by
  simp [unitSlope, cartesianPoint]

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.unitSlope_zero, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/SlopeDirections.lean:31-32, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem unitSlope_zero (t : ℝ) : unitSlope t 0 = ‖cartesianPoint (1, t)‖⁻¹ := by
  simp [unitSlope, cartesianPoint]

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.Covers.unitSlope_linear, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/SlopeProjection.lean:11-31, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- Normalizing `(1,t)` does not enlarge the radius of a cover. -/
theorem Covers.unitSlope_linear {δ t : ℝ} (hδ : 0 ≤ δ)
    {P : Set (ℝ × ℝ)} {m : ℕ} {cc : Fin m → ℝ}
    (hcov : Covers δ ((fun p : ℝ × ℝ => p.1 + t * p.2) '' P) cc) :
    Covers δ ((fun p : ℝ × ℝ => unitSlope t 0 * p.1 + unitSlope t 1 * p.2) '' P)
      (fun j => ‖cartesianPoint (1, t)‖⁻¹ * cc j) := by
  have hn : 0 < ‖cartesianPoint (1, t)‖ := zero_lt_one.trans_le (slope_vector_norm t)
  have hni : ‖cartesianPoint (1, t)‖⁻¹ ≤ 1 := (inv_le_one₀ hn).mpr (slope_vector_norm t)
  rintro z ⟨p, hp, rfl⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov ⟨p, hp, rfl⟩)
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  change dist (unitSlope t 0 * p.1 + unitSlope t 1 * p.2)
    (‖cartesianPoint (1, t)‖⁻¹ * cc j) ≤ δ
  rw [Real.dist_eq, unitSlope_zero, unitSlope_one,
    show ‖cartesianPoint (1, t)‖⁻¹ * p.1 + ‖cartesianPoint (1, t)‖⁻¹ * t * p.2 -
      ‖cartesianPoint (1, t)‖⁻¹ * cc j =
      ‖cartesianPoint (1, t)‖⁻¹ * (p.1 + t * p.2 - cc j) by ring,
    abs_mul, abs_of_pos (inv_pos.mpr hn)]
  have hj' : |p.1 + t * p.2 - cc j| ≤ δ := by simpa only [Metric.mem_closedBall, Real.dist_eq] using hj
  exact (mul_le_mul_of_nonneg_left hj' (inv_nonneg.mpr hn.le)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hni hδ)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.ClosedFiniteFrostman, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/SeparatedCore.lean:9-11, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric

def ClosedFiniteFrostman (δ C : ℝ) (S : Finset Plane) : Prop :=
  ∀ (x : Plane) (r : ℝ), δ ≤ r →
    (((↑S : Set Plane) ∩ Metric.closedBall x r).ncard : ℝ) ≤ C * r * (S.card : ℝ)

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.ClosedFiniteFrostman.mono_constant, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/RadialFrostman.lean:53-57, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric

theorem ClosedFiniteFrostman.mono_constant {δ C D : ℝ} {F : Finset Plane}
    (hF : ClosedFiniteFrostman δ C F) (hδ : 0 ≤ δ) (hCD : C ≤ D) :
    ClosedFiniteFrostman δ D F := by
  intro x r hr
  exact (hF x r hr).trans (by gcongr; exact hδ.trans hr)

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.plane_inner, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/CircleGeometry.lean:9-10, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric

theorem plane_inner (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.IndexedFrostman.mono_constant, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/IndexedKaufmanCount.lean:14-18, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

theorem IndexedFrostman.mono_constant {I : Type*} [Fintype I] {f : I → Plane}
    {δ C D : ℝ} (hf : IndexedFrostman δ C f) (hδ : 0 ≤ δ) (hCD : C ≤ D) :
    IndexedFrostman δ D f := by
  intro x r hr
  exact (hf x r hr).trans (by gcongr; exact hδ.trans hr)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.cartesianPoint_coord_dist, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/CartesianFrostman.lean:21-28, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem cartesianPoint_coord_dist (p : ℝ × ℝ) (x : Plane) :
    dist p.1 (x 0) ≤ dist (cartesianPoint p) x ∧
      dist p.2 (x 1) ≤ dist (cartesianPoint p) x := by
  constructor
  · simpa [dist_eq_norm, cartesianPoint] using
      PiLp.norm_apply_le (cartesianPoint p - x) 0
  · simpa [dist_eq_norm, cartesianPoint] using
      PiLp.norm_apply_le (cartesianPoint p - x) 1

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.cartesianPoint_injective, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/CartesianFrostman.lean:15-19, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem cartesianPoint_injective : Function.Injective cartesianPoint := by
  intro p q h
  apply Prod.ext
  · exact congrArg (fun x : Plane => x 0) h
  · exact congrArg (fun x : Plane => x 1) h

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.cartesian_frostman, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/CartesianFrostman.lean:34-83, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- Cartesian products of two measures with exponents adding to at least
one satisfy the planar one-dimensional counting bound. -/
theorem cartesian_frostman {δ C D σ τ : ℝ} {A B : Finset ℝ}
    (hδ : 0 < δ) (hC : 1 ≤ C) (hD : 1 ≤ D) (hs : 1 ≤ σ + τ)
    (hA : RealFiniteFrostman δ C σ A) (hB : RealFiniteFrostman δ D τ B) :
    ClosedFiniteFrostman δ (C * D) ((A ×ˢ B).image cartesianPoint) := by
  classical
  let F := (A ×ˢ B).image cartesianPoint
  have hFc : F.card = A.card * B.card := by
    rw [Finset.card_image_of_injective _ cartesianPoint_injective, Finset.card_product]
  intro x r hr
  have hrp : 0 < r := hδ.trans_le hr
  have heq : (↑F : Set Plane) ∩ Metric.closedBall x r =
      (↑(F.filter (fun y => dist y x ≤ r)) : Set Plane) := by
    ext y
    simp
  change (((↑F : Set Plane) ∩ Metric.closedBall x r).ncard : ℝ) ≤ _
  rw [heq, Set.ncard_coe_finset]
  by_cases hr1 : r ≤ 1
  · let SA := A.filter (fun a => dist a (x 0) ≤ r)
    let SB := B.filter (fun b => dist b (x 1) ≤ r)
    have hsub : F.filter (fun y => dist y x ≤ r) ⊆ (SA ×ˢ SB).image cartesianPoint := by
      intro y hy
      obtain ⟨hyF, hyr⟩ := Finset.mem_filter.mp hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hyF
      have hdist := cartesianPoint_coord_dist p x
      exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp).1, hdist.1.trans hyr⟩,
          Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp).2, hdist.2.trans hyr⟩⟩, rfl⟩
    have hc : ((F.filter (fun y => dist y x ≤ r)).card : ℝ) ≤
        (SA.card : ℝ) * (SB.card : ℝ) := by
      have hh := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ cartesianPoint_injective, Finset.card_product] at hh
      exact_mod_cast hh
    have hpow : r ^ (σ + τ) ≤ r := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hrp hr1 hs
    calc ((F.filter (fun y => dist y x ≤ r)).card : ℝ) ≤
        (SA.card : ℝ) * (SB.card : ℝ) := hc
      _ ≤ (C * r ^ σ * (A.card : ℝ)) * (D * r ^ τ * (B.card : ℝ)) :=
        mul_le_mul (hA (x 0) r hr) (hB (x 1) r hr) (Nat.cast_nonneg _) (by positivity)
      _ = (C * D) * r ^ (σ + τ) * (F.card : ℝ) := by
        rw [hFc, Nat.cast_mul, Real.rpow_add hrp]
        ring
      _ ≤ (C * D) * r * (F.card : ℝ) := by gcongr
  · have hCD : 1 ≤ C * D := by nlinarith
    have hCr : 1 ≤ C * D * r := by nlinarith [lt_of_not_ge hr1]
    have hc : ((F.filter (fun y => dist y x ≤ r)).card : ℝ) ≤ (F.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le F _
    exact hc.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hCr (Nat.cast_nonneg F.card))

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.energyConstant, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/TruncatedEnergy.lean:65-66, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric
open scoped BigOperators

noncomputable def energyConstant (γ : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ (-γ) / (1 - (1 / 2 : ℝ) ^ (1 - γ))

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.equalPairs, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Collision.lean:10-11, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric
open scoped BigOperators

noncomputable def equalPairs {X I : Type*} [Fintype X] (g : X → I) : Finset (X × X) := by
  classical
  exact Finset.univ.filter (fun p => g p.1 = g p.2)

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.card_sq_le_card_mul_equalPairs, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Collision.lean:13-41, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric
open scoped BigOperators

/-- Cauchy--Schwarz in the form that counts pairs in the same fiber. -/
theorem card_sq_le_card_mul_equalPairs {X I : Type*} [Fintype X] [Fintype I]
    (g : X → I) :
    (Fintype.card X : ℝ) ^ 2 ≤ (Fintype.card I : ℝ) * ((equalPairs g).card : ℝ) := by
  classical
  let A (i : I) := Finset.univ.filter (fun x : X => g x = i)
  have hN : ∑ i, (A i).card = Fintype.card X := by
    simpa only [A, Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
        (f := g) (fun _ _ => Finset.mem_univ _)).symm
  have hP : (equalPairs g).card = ∑ i, (A i).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (s := equalPairs g) (t := Finset.univ)
      (f := fun p => g p.1) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro i hi
    have hfilter : (equalPairs g).filter (fun p => g p.1 = i) = A i ×ˢ A i := by
      ext p
      simp only [equalPairs, A, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product]
      constructor
      · rintro ⟨h, hi⟩
        exact ⟨hi, h.symm.trans hi⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₁.trans h₂.symm, h₁⟩
    rw [hfilter, Finset.card_product, pow_two]
  have hN' : ∑ i, ((A i).card : ℝ) = (Fintype.card X : ℝ) := by exact_mod_cast hN
  have hP' : ((equalPairs g).card : ℝ) = ∑ i, ((A i).card : ℝ) ^ 2 := by exact_mod_cast hP
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ((A i).card : ℝ))
  simpa only [Finset.card_univ, hN', ← hP'] using h

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.closePairs, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Collision.lean:43-45, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric
open scoped BigOperators

noncomputable def closePairs {X Y : Type*} [Fintype X] [PseudoMetricSpace Y]
    (f : X → Y) (r : ℝ) : Finset (X × X) :=
  Finset.univ.filter (fun p => dist (f p.1) (f p.2) ≤ r)

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.card_sq_le_cover_mul_closePairs, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Collision.lean:47-73, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric
open scoped BigOperators

/-- Covering the image by m radius-r balls forces at least card(X)^2/m
pairs of source points whose images are within distance 2r. -/
theorem card_sq_le_cover_mul_closePairs {X Y : Type*} [Fintype X] [PseudoMetricSpace Y]
    (f : X → Y) (r : ℝ) {m : ℕ} {c : Fin m → Y}
    (hcover : Covers r (Set.range f) c) :
    (Fintype.card X : ℝ) ^ 2 ≤ (m : ℝ) * ((closePairs f (2 * r)).card : ℝ) := by
  classical
  have hchoice : ∀ x : X, ∃ i : Fin m, dist (f x) (c i) ≤ r := by
    intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover (Set.mem_range_self x))
    exact ⟨i, hi⟩
  choose g hg using hchoice
  have hsub : equalPairs g ⊆ closePairs f (2 * r) := by
    intro p hp
    have heq : g p.1 = g p.2 := by
      simpa only [equalPairs, Finset.mem_filter, Finset.mem_univ, true_and] using hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    calc dist (f p.1) (f p.2) ≤ dist (f p.1) (c (g p.1)) + dist (f p.2) (c (g p.1)) := by
          simpa only [dist_comm (c (g p.1)) (f p.2)] using dist_triangle (f p.1) (c (g p.1)) (f p.2)
      _ ≤ r + r := add_le_add (hg p.1) (by rw [heq]; exact hg p.2)
      _ = 2 * r := by ring
  have hcard : ((equalPairs g).card : ℝ) ≤ ((closePairs f (2 * r)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  calc (Fintype.card X : ℝ) ^ 2 ≤ (Fintype.card (Fin m) : ℝ) * ((equalPairs g).card : ℝ) :=
      card_sq_le_card_mul_equalPairs g
    _ ≤ (m : ℝ) * ((closePairs f (2 * r)).card : ℝ) := by simpa using mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg m)

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.closePairs_card_le_of_injective, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/FiberCover.lean:31-46, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric
open scoped BigOperators

theorem closePairs_card_le_of_injective {X X' Y : Type*} [Fintype X] [Fintype X']
    [PseudoMetricSpace Y] (j : X → X') (hj : Function.Injective j) (f : X' → Y) (r : ℝ) :
    (closePairs (fun x => f (j x)) r).card ≤ (closePairs f r).card := by
  classical
  let J : X × X → X' × X' := fun p => (j p.1, j p.2)
  have hJ : Function.Injective J := by
    intro p q hpq
    exact Prod.ext (hj (congrArg Prod.fst hpq)) (hj (congrArg Prod.snd hpq))
  have hsub : (closePairs (fun x => f (j x)) r).image J ⊆ closePairs f r := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hdist : dist (f (j q.1)) (f (j q.2)) ≤ r := by
      simpa only [closePairs, Finset.mem_filter, Finset.mem_univ, true_and] using hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist⟩
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hJ] at hc

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.projectionEnergy, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/ProjectionMoment.lean:10-11, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

noncomputable def projectionEnergy (F : Finset Plane) (θ : Plane) (δ : ℝ) : ℝ :=
  ∑ x : F, ∑ y : F, if |inner ℝ θ ((x : Plane) - y)| ≤ 2 * δ then 1 else 0

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.projectionEnergy_eq_closePairs, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/ProjectionMoment.lean:16-20, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

theorem projectionEnergy_eq_closePairs (F : Finset Plane) (θ : Plane) (δ : ℝ) :
    projectionEnergy F θ δ = ((closePairs (fun x : F => inner ℝ θ (x : Plane)) (2 * δ)).card : ℝ) := by
  simp only [projectionEnergy, closePairs, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fintype.sum_prod_type, Real.dist_eq, inner_sub_right, Nat.cast_sum,
    apply_ite, Nat.cast_one, Nat.cast_zero]

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.card_sq_le_cover_mul_projectionEnergy, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/FiberCover.lean:48-68, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric
open scoped BigOperators

theorem card_sq_le_cover_mul_projectionEnergy {F T : Finset Plane} (hTF : T ⊆ F)
    (θ : Plane) (δ : ℝ) {m : ℕ} {cc : Fin m → ℝ}
    (hc : Covers δ ((fun x => inner ℝ θ x) '' (↑T : Set Plane)) cc) :
    (T.card : ℝ) ^ 2 ≤ (m : ℝ) * projectionEnergy F θ δ := by
  let j : T → F := fun x => ⟨x.val, hTF x.property⟩
  have hj : Function.Injective j := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : F => (z : Plane)) hxy
  have hrange : Covers δ (Set.range (fun x : T => inner ℝ θ (x : Plane))) cc := by
    rintro z ⟨x, rfl⟩
    exact hc ⟨x, x.property, rfl⟩
  have h₁ := card_sq_le_cover_mul_closePairs (fun x : T => inner ℝ θ (x : Plane)) δ hrange
  have h₂ : ((closePairs (fun x : T => inner ℝ θ (x : Plane)) (2 * δ)).card : ℝ) ≤
      ((closePairs (fun x : F => inner ℝ θ (x : Plane)) (2 * δ)).card : ℝ) := by
    exact_mod_cast closePairs_card_le_of_injective j hj (fun x : F => inner ℝ θ (x : Plane)) (2 * δ)
  rw [projectionEnergy_eq_closePairs]
  have h₁' : (T.card : ℝ) ^ 2 ≤
      (m : ℝ) * ((closePairs (fun x : T => inner ℝ θ (x : Plane)) (2 * δ)).card : ℝ) := by
    simpa only [Fintype.card_coe] using h₁
  exact h₁'.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m))

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.exists_weighted_ratio, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/WeightedSelection.lean:7-26, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

/-- Some positive-weight term has no larger energy-to-weight ratio than
the ratio of the two totals. This form avoids dividing by zero. -/
theorem exists_weighted_ratio {I : Type*} (S : Finset I) (E w : I → ℝ)
    (hE : ∀ i ∈ S, 0 ≤ E i) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ S, w i) :
    ∃ i ∈ S, 0 < w i ∧ E i * (∑ j ∈ S, w j) ≤ (∑ j ∈ S, E j) * w i := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨i, hi, hwi⟩ := (Finset.sum_pos_iff_of_nonneg hw).mp hW
  have hle : ∀ j ∈ S, (∑ k ∈ S, E k) * w j ≤ E j * (∑ k ∈ S, w k) := by
    intro j hj
    by_cases hwj : 0 < w j
    · exact (h j hj hwj).le
    · have hz : w j = 0 := le_antisymm (le_of_not_gt hwj) (hw j hj)
      rw [hz, mul_zero]
      exact mul_nonneg (hE j hj) hW.le
  have hlt := Finset.sum_lt_sum hle ⟨i, hi, h i hi hwi⟩
  rw [← Finset.mul_sum, ← Finset.sum_mul] at hlt
  exact lt_irrefl _ hlt

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.projectionEnergy_nonneg, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/ProjectionMoment.lean:13-14, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

theorem projectionEnergy_nonneg (F : Finset Plane) (θ : Plane) (δ : ℝ) :
    0 ≤ projectionEnergy F θ δ := by unfold projectionEnergy; positivity

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.fiber_gain_of_moment, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/FamilyGain.lean:10-61, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric
open scoped BigOperators

theorem fiber_gain_of_moment {I : Type*} [Fintype I] (F : Finset Plane)
    (T : I → Finset Plane) (f : I → Plane) {δ d K : ℝ} (hd : 0 < d)
    (hT : ∀ i, T i ⊆ F) (hne : ∃ i, (T i).Nonempty)
    (hdensity : d * (Fintype.card I : ℝ) * (F.card : ℝ) ≤ ∑ i, ((T i).card : ℝ))
    (hmoment : ∑ i, projectionEnergy F (f i) δ ≤
      K * (Fintype.card I : ℝ) * (F.card : ℝ) ^ 2) :
    ∃ i, ∀ (m : ℕ) (cc : Fin m → ℝ),
      Covers δ ((fun x => inner ℝ (f i) x) '' (↑(T i) : Set Plane)) cc →
      d ^ 2 ≤ K * (m : ℝ) := by
  classical
  obtain ⟨i₀, x, hx⟩ := hne
  have hIpos : (0 : ℝ) < Fintype.card I := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i₀⟩)
  have hFpos : (0 : ℝ) < F.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, hT i₀ hx⟩
  let n (i : I) : ℝ := (T i).card
  let W : ℝ := ∑ i, (n i) ^ 2
  have hcauchy : (∑ i, n i) ^ 2 ≤ (Fintype.card I : ℝ) * W := by
    simpa only [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := n)
  have hsquare : (d * (Fintype.card I : ℝ) * (F.card : ℝ)) ^ 2 ≤ (∑ i, n i) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdensity 2
  have hWlower : d ^ 2 * (Fintype.card I : ℝ) * (F.card : ℝ) ^ 2 ≤ W := by
    apply (mul_le_mul_iff_right₀ hIpos).mp
    calc (Fintype.card I : ℝ) * (d ^ 2 * (Fintype.card I : ℝ) * (F.card : ℝ) ^ 2) =
          (d * (Fintype.card I : ℝ) * (F.card : ℝ)) ^ 2 := by ring
      _ ≤ (∑ i, n i) ^ 2 := hsquare
      _ ≤ (Fintype.card I : ℝ) * W := hcauchy
  have hWpos : 0 < W := (by positivity : 0 < d ^ 2 * (Fintype.card I : ℝ) * (F.card : ℝ) ^ 2).trans_le hWlower
  obtain ⟨i, hi, hn, hselect⟩ := exists_weighted_ratio Finset.univ
    (fun i => projectionEnergy F (f i) δ) (fun i => (n i) ^ 2)
    (fun i _ => projectionEnergy_nonneg F (f i) δ) (fun i _ => sq_nonneg _) hWpos
  have hscale : 0 < (Fintype.card I : ℝ) * (F.card : ℝ) ^ 2 := by positivity
  have hrow : projectionEnergy F (f i) δ * d ^ 2 ≤ K * (n i) ^ 2 := by
    apply (mul_le_mul_iff_left₀ hscale).mp
    calc (projectionEnergy F (f i) δ * d ^ 2) * ((Fintype.card I : ℝ) * (F.card : ℝ) ^ 2) =
          projectionEnergy F (f i) δ * (d ^ 2 * (Fintype.card I : ℝ) * (F.card : ℝ) ^ 2) := by ring
      _ ≤ projectionEnergy F (f i) δ * W :=
        mul_le_mul_of_nonneg_left hWlower (projectionEnergy_nonneg F (f i) δ)
      _ ≤ (∑ j, projectionEnergy F (f j) δ) * (n i) ^ 2 := hselect
      _ ≤ (K * (Fintype.card I : ℝ) * (F.card : ℝ) ^ 2) * (n i) ^ 2 :=
        mul_le_mul_of_nonneg_right hmoment (sq_nonneg _)
      _ = (K * (n i) ^ 2) * ((Fintype.card I : ℝ) * (F.card : ℝ) ^ 2) := by ring
  refine ⟨i, ?_⟩
  intro m cc hc
  have hcover : (n i) ^ 2 ≤ (m : ℝ) * projectionEnergy F (f i) δ :=
    card_sq_le_cover_mul_projectionEnergy (hT i) (f i) δ hc
  apply (mul_le_mul_iff_left₀ hn).mp
  calc d ^ 2 * (n i) ^ 2 ≤ d ^ 2 * ((m : ℝ) * projectionEnergy F (f i) δ) :=
        mul_le_mul_of_nonneg_left hcover (sq_nonneg d)
    _ = (m : ℝ) * (projectionEnergy F (f i) δ * d ^ 2) := by ring
    _ ≤ (m : ℝ) * (K * (n i) ^ 2) := mul_le_mul_of_nonneg_left hrow (Nat.cast_nonneg m)
    _ = (K * (m : ℝ)) * (n i) ^ 2 := by ring

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.ClosedFiniteFrostman.filter_closedBall, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/TruncatedEnergy.lean:17-26, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric
open scoped BigOperators

theorem ClosedFiniteFrostman.filter_closedBall {δ C : ℝ} {S : Finset Plane}
    (hF : ClosedFiniteFrostman δ C S) (x : Plane) (r : ℝ) (hr : δ ≤ r) :
    ((S.filter (fun y => dist y x ≤ r)).card : ℝ) ≤ C * r * (S.card : ℝ) := by
  have heq : (↑(S.filter (fun y => dist y x ≤ r)) : Set Plane) =
      (↑S : Set Plane) ∩ closedBall x r := by
    ext y
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, Metric.mem_closedBall]
  have h := hF x r hr
  rw [← heq, Set.ncard_coe_finset] at h
  exact h

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.truncatedDistance, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/TruncatedEnergy.lean:11-11, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric
open scoped BigOperators

noncomputable def truncatedDistance (δ : ℝ) (x y : Plane) : ℝ := max δ (min 1 (dist x y))

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.ClosedFiniteFrostman.truncated_count, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/TruncatedEnergy.lean:28-63, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric
open scoped BigOperators

theorem ClosedFiniteFrostman.truncated_count {δ C : ℝ} {S : Finset Plane}
    (hF : ClosedFiniteFrostman δ C S) (hC : 1 ≤ C) (x : Plane)
    (r : ℝ) (hr : 0 < r) :
    ((Finset.univ.filter (fun y : S => truncatedDistance δ x y ≤ r)).card : ℝ) ≤
      C * (S.card : ℝ) * r := by
  classical
  let B : Finset S := Finset.univ.filter (fun y => truncatedDistance δ x y ≤ r)
  by_cases hδr : δ ≤ r
  · by_cases hr1 : r < 1
    · have hsub : B.image Subtype.val ⊆ S.filter (fun y => dist y x ≤ r) := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        have hz' : max δ (min 1 (dist x z)) ≤ r := (Finset.mem_filter.mp hz).2
        have hmin := (max_le_iff.mp hz').2
        have hd : dist x z ≤ r := (min_le_iff.mp hmin).resolve_left (not_le.mpr hr1)
        exact Finset.mem_filter.mpr ⟨z.property, by rwa [dist_comm]⟩
      have hcard : (B.card : ℝ) ≤ ((S.filter (fun y => dist y x ≤ r)).card : ℝ) := by
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
        exact_mod_cast hc
      exact hcard.trans ((hF.filter_closedBall x r hδr).trans_eq (by ring))
    · have hcard : (B.card : ℝ) ≤ (S.card : ℝ) := by
        have hc := Finset.card_le_card (Finset.filter_subset (fun y : S => truncatedDistance δ x y ≤ r) Finset.univ)
        simpa only [Finset.card_univ, Fintype.card_coe] using (show (B.card : ℝ) ≤ (Fintype.card S : ℝ) by exact_mod_cast hc)
      have hCr : 1 ≤ C * r := by
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt hr1) (zero_le_one.trans hC)]
      calc (B.card : ℝ) ≤ (S.card : ℝ) := hcard
        _ ≤ C * (S.card : ℝ) * r := by nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  · have hB : B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hh := (Finset.mem_filter.mp hy).2
      exact hδr ((le_max_left δ (min 1 (dist x y))).trans hh)
    change (B.card : ℝ) ≤ _
    rw [hB, Finset.card_empty, Nat.cast_zero]
    positivity

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.dyadic_weight_identity, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/DiscreteEnergy.lean:9-27, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

theorem dyadic_weight_identity {A R γ : ℝ} (hR : 0 < R) (n : ℕ) :
    (A * (R * (1 / 2 : ℝ) ^ n)) * (R * (1 / 2 : ℝ) ^ (n + 1)) ^ (-γ) =
      (A * R * (R / 2) ^ (-γ)) * ((1 / 2 : ℝ) ^ (1 - γ)) ^ n := by
  have hn : 0 < (1 / 2 : ℝ) ^ n := by positivity
  have hscale : R * (1 / 2 : ℝ) ^ (n + 1) = (R / 2) * (1 / 2 : ℝ) ^ n := by
    rw [pow_succ]
    ring
  have hpow : (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ (-γ) =
      ((1 / 2 : ℝ) ^ (1 - γ)) ^ n := by
    calc (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ (-γ) =
          ((1 / 2 : ℝ) ^ n) ^ (1 - γ) := by
            rw [sub_eq_add_neg, Real.rpow_add hn, Real.rpow_one]
      _ = ((1 / 2 : ℝ) ^ (1 - γ)) ^ n := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_comm,
          Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hscale, Real.mul_rpow (by positivity : 0 ≤ R / 2) hn.le]
  calc _ = (A * R * (R / 2) ^ (-γ)) *
      ((1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ (-γ)) := by ring
    _ = _ := by rw [hpow]

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
