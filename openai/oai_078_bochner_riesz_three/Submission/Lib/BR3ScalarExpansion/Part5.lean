import Submission.Lib.BR3ScalarExpansion.Part4

/-! Allowed LOT-tree reuse. Each declaration below retains the attribution
returned by `lot search --global --use`; owned namespaces have been renamed. -/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.low_discretized_ring_growth, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/LowRingGrowth.lean:16-66, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- Uniform ring growth for every fixed range of positive exponents
below one half. Separation is not required. -/
theorem low_discretized_ring_growth (β : ℝ) (hβ : 0 < β) :
    ∃ η gain δ₀ : ℝ, 0 < η ∧ 0 < gain ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ σ C : ℝ, 0 < δ → δ ≤ δ₀ → β ≤ σ → σ ≤ 1 / 2 →
        1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A : Finset ℝ, A.Nonempty → (∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1) →
          RealFiniteFrostman δ C σ A →
          CoverLower δ (↑(A + fourProductDifference A) : Set ℝ) (δ ^ (-σ - gain)) := by
  classical
  let b := min β (1 / 2)
  let κ := b / 100000
  have hb : 0 < b := lt_min hβ (by norm_num)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hbκ : 100000 * κ = b := by dsimp [κ]; ring
  obtain ⟨dC, hdC, hdC1, hcut⟩ := exists_power_bound (max 128 (5120 * energyConstant (3 / 4))) hκ
  obtain ⟨dR, hdR, hdR1, hscale⟩ := exists_monomial_bound 16 (a := 499 / 500) (b := 0) (by norm_num)
  refine ⟨κ, 10 * κ, min dC (min dR (1 / 2)), hκ, by positivity,
    lt_min hdC (lt_min hdR (by norm_num)), (min_le_left _ _).trans hdC1, ?_⟩
  intro δ σ C hδ hδs hσ hσ1 hC hCb A hA hAb hAF m cc hcov
  have hδC : δ ≤ dC := hδs.trans (min_le_left _ _)
  have hδR : δ ≤ dR := (hδs.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδhalf : δ ≤ 1 / 2 := (hδs.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδ1 : δ ≤ 1 := by linarith
  have hδlt : δ < 1 := by linarith
  have hσb : 100000 * κ ≤ σ := by rw [hbκ]; exact (min_le_left _ _).trans hσ
  have hσp : 0 < σ := hβ.trans_le hσ
  have hconst := hcut δ hδ hδC
  have hδq : δ ≤ δ ^ (1 / 1000 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have hq1 : δ ^ (1 / 1000 : ℝ) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by norm_num)
  have hsmall : 16 * δ / (δ ^ (1 / 1000 : ℝ) * δ ^ (1 / 1000 : ℝ)) ≤ 1 := by
    rw [low_ring_ratio_scale hδ]
    simpa only [Real.rpow_zero] using hscale δ hδ hδR
  have hpairbudget : C * (δ ^ (1 / 1000 : ℝ)) ^ σ < 1 := by
    calc
      C * (δ ^ (1 / 1000 : ℝ)) ^ σ ≤ δ ^ (-κ) * (δ ^ (1 / 1000 : ℝ)) ^ σ := by gcongr
      _ = δ ^ (σ / 1000 - κ) := by rw [← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]; congr 1; ring
      _ ≤ δ ^ κ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      _ < 1 := Real.rpow_lt_one hδ.le hδlt hκ
  have hpair := hAF.exists_separated_pair hA hδq hpairbudget
  have hbounds := low_ring_power_bounds hδ hδ1 hκ hσb hσ1 (by linarith) hCb hconst
  have hh : 1 ≤ δ ^ (σ + 10 * κ) * (m : ℝ) := by
    rcases low_ring_cover_dichotomy hδ hδq hq1 hsmall hC hσp hσ1 A hA hAb hAF hpair m cc hcov with h | h
    · exact h.trans (mul_le_mul_of_nonneg_right hbounds.1 (Nat.cast_nonneg _))
    · exact h.trans (mul_le_mul_of_nonneg_right hbounds.2 (Nat.cast_nonneg _))
  calc
    δ ^ (-σ - 10 * κ) = δ ^ (-σ - 10 * κ) * 1 := (mul_one _).symm
    _ ≤ δ ^ (-σ - 10 * κ) * (δ ^ (σ + 10 * κ) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hδ.le _)
    _ = (m : ℝ) := by rw [← mul_assoc, ← Real.rpow_add hδ]; simp

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.general_discretized_ring_growth, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GeneralRingGrowth.lean:15-35, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- Ring growth for every compact range of exponents inside `(0,1)`. -/
theorem general_discretized_ring_growth (ε β : ℝ) (hε : 0 < ε) (hβ : 0 < β) :
    ∃ η gain δ₀ : ℝ, 0 < η ∧ 0 < gain ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ σ C : ℝ, 0 < δ → δ ≤ δ₀ → β ≤ σ → σ ≤ 1 - ε →
        1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A : Finset ℝ, A.Nonempty → (∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1) →
          RealFiniteFrostman δ C σ A →
          CoverLower δ (↑(A + fourProductDifference A) : Set ℝ) (δ ^ (-σ - gain)) := by
  obtain ⟨ηL, gL, dL, hηL, hgL, hdL, hdL1, hlow⟩ := low_discretized_ring_growth β hβ
  obtain ⟨ηH, gH, dH, hηH, hgH, hdH, hdH1, hhigh⟩ := discretized_ring_growth ε hε
  refine ⟨min ηL ηH, min gL gH, min dL dH, lt_min hηL hηH, lt_min hgL hgH,
    lt_min hdL hdH, (min_le_left _ _).trans hdL1, ?_⟩
  intro δ σ C hδ hδs hσ hσmax hC hCb A hA hAb hAF m cc hc
  have hδ1 : δ ≤ 1 := (hδs.trans (min_le_left _ _)).trans hdL1
  by_cases hs : σ ≤ 1 / 2
  · have hCe : C ≤ δ ^ (-ηL) := hCb.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith [min_le_left ηL ηH]))
    have hh := hlow δ σ C hδ (hδs.trans (min_le_left _ _)) hσ hs hC hCe A hA hAb hAF m cc hc
    exact (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith [min_le_left gL gH])).trans hh
  · have hCe : C ≤ δ ^ (-ηH) := hCb.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith [min_le_right ηL ηH]))
    have hh := hhigh δ σ C hδ (hδs.trans (min_le_right _ _)) (le_of_not_ge hs) hσmax hC hCe A hA hAb hAF m cc hc
    exact (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith [min_le_right gL gH])).trans hh

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.nine_scale_power_lower, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductSumNumerics.lean:33-49, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem nine_scale_power_lower {δ σ g : ℝ} (hδ : 0 < δ) (hσ : σ ≤ 1) (hg1 : g ≤ 1)
    (hbudget : 81 * δ ^ (g / 2) ≤ 1) :
    δ ^ (-σ - g / 2) ≤ (9 * δ) ^ (-σ - g) := by
  have hnine : (1 / 81 : ℝ) ≤ 9 ^ (-σ - g) := by
    calc (1 / 81 : ℝ) = 9 ^ (-2 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlow : 81 * δ ^ (-σ - g / 2) ≤ δ ^ (-σ - g) := by
    calc
      81 * δ ^ (-σ - g / 2) = (81 * δ ^ (g / 2)) * δ ^ (-σ - g) := by
        rw [mul_assoc, ← Real.rpow_add hδ]; congr 1; ring
      _ ≤ 1 * δ ^ (-σ - g) := mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg hδ.le _)
      _ = _ := one_mul _
  calc
    δ ^ (-σ - g / 2) ≤ (1 / 81) * δ ^ (-σ - g) := by linarith
    _ ≤ 9 ^ (-σ - g) * δ ^ (-σ - g) :=
      mul_le_mul_of_nonneg_right hnine (Real.rpow_nonneg hδ.le _)
    _ = _ := (Real.mul_rpow (by norm_num) hδ.le).symm

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.ninth_power_growth, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductSumNumerics.lean:51-89, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- A ninth-power Plunnecke bound transfers the long-expression gain to a
sum of two products, with fixed power reserves. -/
theorem ninth_power_growth {δ σ η g n G m : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hηg : η ≤ g / 100) (hg : 0 < g) (hm : 0 ≤ m) (hG : 0 ≤ G)
    (hn : δ ^ (-σ - g / 2) ≤ n) (hGlow : δ ^ (η - σ) ≤ G)
    (hP : n * G ^ 8 ≤ (6 * m) ^ 9)
    (hbudget : (6 : ℝ) ^ 9 * δ ^ (g / 4) ≤ 1) :
    δ ^ (-σ - g / 100) ≤ m := by
  let a := -9 * σ - g / 2 + 8 * η
  have htop : δ ^ a ≤ (6 * m) ^ 9 := by
    calc
      δ ^ a = δ ^ (-σ - g / 2) * (δ ^ (η - σ)) ^ 8 := by
        rw [← Real.rpow_mul_natCast hδ.le, ← Real.rpow_add hδ]
        congr 1
        dsimp [a]
        norm_num
        ring
      _ ≤ n * G ^ 8 := mul_le_mul hn (by gcongr) (by positivity)
        (le_trans (Real.rpow_nonneg hδ.le _) hn)
      _ ≤ _ := hP
  have hp : δ ^ (41 * g / 100 - 8 * η) ≤ δ ^ (g / 4) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hc : (6 : ℝ) ^ 9 * δ ^ (41 * g / 100 - 8 * η) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hp (by positivity)).trans hbudget
  have hlow : (6 : ℝ) ^ 9 * (δ ^ (-σ - g / 100)) ^ 9 ≤ δ ^ a := by
    calc
      (6 : ℝ) ^ 9 * (δ ^ (-σ - g / 100)) ^ 9 =
          ((6 : ℝ) ^ 9 * δ ^ (41 * g / 100 - 8 * η)) * δ ^ a := by
        rw [← Real.rpow_mul_natCast hδ.le, mul_assoc, ← Real.rpow_add hδ]
        congr 1
        dsimp [a]
        norm_num
        ring
      _ ≤ 1 * δ ^ a := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hδ.le a)
      _ = _ := one_mul _
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hδ.le _) hm (by decide : (9 : ℕ) ≠ 0)).mp
  have hh := hlow.trans htop
  rw [mul_pow] at hh
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 6 ^ 9)).mp hh

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.grid_sum_card_le, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealPlunnecke.lean:13-29, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

theorem grid_sum_card_le {δ : ℝ} (hδ : 0 < δ) (B : Finset ℝ)
    {m : ℕ} (cc : Fin m → ℝ) (hcov : Covers δ (↑(B + B) : Set ℝ) cc) :
    (((B.image (realGridIndex δ)) + (B.image (realGridIndex δ))).card : ℝ) ≤ 6 * (m : ℝ) := by
  classical
  have hcov' : Covers δ ((fun p : ℝ × ℝ => p.1 + p.2) '' (↑(B ×ˢ B) : Set (ℝ × ℝ))) cc := by
    rintro x ⟨p, hp, rfl⟩
    exact hcov (Finset.add_mem_add (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2)
  obtain ⟨S, hSc, hS⟩ := grid_sums_of_cover hδ (B ×ˢ B) cc hcov'
  have hsub : B.image (realGridIndex δ) + B.image (realGridIndex δ) ⊆ S := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact hS (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
  have hc : ((B.image (realGridIndex δ) + B.image (realGridIndex δ)).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hc.trans hSc

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_plunnecke_cover, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealPlunnecke.lean:31-55, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- Plunnecke's inequality for real covers. Its cardinality bound is at the
original grid scale, and the output radius grows linearly with the number
of summands. -/
theorem real_plunnecke_cover {δ : ℝ} (hδ : 0 < δ) (B : Finset ℝ) (hB : B.Nonempty)
    {m : ℕ} (cc : Fin m → ℝ) (hcov : Covers δ (↑(B + B) : Set ℝ) cc) (k l : ℕ) :
    ∃ (n : ℕ) (centers : Fin n → ℝ),
      Covers (((k + l : ℕ) : ℝ) * δ) (↑(k • B - l • B) : Set ℝ) centers ∧
      (n : ℝ) ≤ (6 * (m : ℝ) / (B.image (realGridIndex δ)).card) ^ (k + l) *
        (B.image (realGridIndex δ)).card := by
  classical
  let G := B.image (realGridIndex δ)
  have hG : G.Nonempty := hB.image _
  have hGc : (0 : ℝ) < G.card := by exact_mod_cast Finset.card_pos.mpr hG
  have hsum := grid_sum_card_le hδ B cc hcov
  obtain ⟨n, centers, hcover, hn⟩ := cover_of_grid_nsmul_sub_nsmul hδ B k l
  refine ⟨n, centers, hcover, ?_⟩
  rw [hn]
  have hp : ((k • G - l • G).card : ℝ) ≤
      (((G + G).card : ℝ) / (G.card : ℝ)) ^ (k + l) * (G.card : ℝ) := by
    have hh := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hG G k l
    have hh' := (NNRat.cast_le (K := ℝ)).mpr hh
    push_cast at hh'
    exact hh'
  apply hp.trans
  gcongr

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_plunnecke_nine, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealPlunnecke.lean:57-70, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- A denominator-free form for the nine-term expression used below. -/
theorem real_plunnecke_nine {δ : ℝ} (hδ : 0 < δ) (B : Finset ℝ) (hB : B.Nonempty)
    {m : ℕ} (cc : Fin m → ℝ) (hcov : Covers δ (↑(B + B) : Set ℝ) cc) :
    ∃ (n : ℕ) (centers : Fin n → ℝ), Covers (9 * δ) (↑((5 : ℕ) • B - (4 : ℕ) • B) : Set ℝ) centers ∧
      (n : ℝ) * ((B.image (realGridIndex δ)).card : ℝ) ^ 8 ≤ (6 * (m : ℝ)) ^ 9 := by
  obtain ⟨n, centers, hcover, hn⟩ := real_plunnecke_cover hδ B hB cc hcov 5 4
  norm_num only at hcover hn
  refine ⟨n, centers, hcover, ?_⟩
  have hG : (0 : ℝ) < (B.image (realGridIndex δ)).card := by
    exact_mod_cast Finset.card_pos.mpr (hB.image _)
  have hh := mul_le_mul_of_nonneg_right hn (by positivity :
    0 ≤ ((B.image (realGridIndex δ)).card : ℝ) ^ 8)
  convert hh using 1
  field_simp

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.four_product_difference_eq, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductSumContainment.lean:12-19, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

theorem four_product_difference_eq (A : Finset ℝ) :
    fourProductDifference A = (4 : ℕ) • (A * A) - (4 : ℕ) • (A * A) := by
  let B := A * A
  change ((B - B) + (B - B)) + ((B - B) + (B - B)) = (4 : ℕ) • B - (4 : ℕ) • B
  calc
    ((B - B) + (B - B)) + ((B - B) + (B - B)) = (4 : ℕ) • (B - B) := by
      rw [show (4 : ℕ) = 2 + 2 by decide, add_nsmul, two_nsmul]
    _ = _ := nsmul_sub B B 4

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.ring_expression_subset_nine_products, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductSumContainment.lean:21-36, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- If `1` is among the factors, the ring expression is contained in nine
signed summands from the product set. -/
theorem ring_expression_subset_nine_products (A : Finset ℝ) (h1 : (1 : ℝ) ∈ A) :
    A + fourProductDifference A ⊆ (5 : ℕ) • (A * A) - (4 : ℕ) • (A * A) := by
  classical
  rw [four_product_difference_eq]
  intro x hx
  obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_add.mp hx
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_sub.mp hy
  have haB : a ∈ A * A := by simpa only [one_mul] using Finset.mul_mem_mul h1 ha
  have hab : a + b ∈ (5 : ℕ) • (A * A) := by
    have haa : a ∈ (1 : ℕ) • (A * A) := by simpa only [one_nsmul] using haB
    have hh := Finset.add_mem_add haa hb
    simpa only [← add_nsmul] using hh
  have hh := Finset.sub_mem_sub hab hc
  convert hh using 1 <;> ring

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.scaled_error_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductSumNumerics.lean:10-20, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem scaled_error_budget {δ η ξ : ℝ} (hδ : 0 < δ)
    (hbudget : (9 : ℝ) ^ ξ * δ ^ (ξ - η) ≤ 1) :
    δ ^ (-η) ≤ (9 * δ) ^ (-ξ) := by
  rw [Real.rpow_neg (by positivity : 0 ≤ 9 * δ), inv_eq_one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity : 0 < 9 * δ) ξ)).mpr
  calc
    δ ^ (-η) * (9 * δ) ^ ξ = (9 : ℝ) ^ ξ * δ ^ (ξ - η) := by
      rw [Real.mul_rpow (by norm_num) hδ.le]
      calc δ ^ (-η) * (9 ^ ξ * δ ^ ξ) = 9 ^ ξ * (δ ^ (-η) * δ ^ ξ) := by ring
        _ = _ := by rw [← Real.rpow_add hδ]; congr 2; ring
    _ ≤ 1 := hbudget

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.general_unit_product_sum_growth, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GeneralUnitProductGrowth.lean:18-76, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- A sum of two products expands a nonconcentrated set containing one.
No separation assumption on `A` is required. -/
theorem general_unit_product_sum_growth (ε β : ℝ) (hε : 0 < ε) (hβ : 0 < β) :
    ∃ η gain δ₀ : ℝ, 0 < η ∧ 0 < gain ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ σ C : ℝ, 0 < δ → δ ≤ δ₀ → β ≤ σ → σ ≤ 1 - ε →
        1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A : Finset ℝ, (1 : ℝ) ∈ A → (∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1) →
          RealFiniteFrostman δ C σ A →
          CoverLower δ (↑(A * A + A * A) : Set ℝ) (δ ^ (-σ - gain)) := by
  classical
  obtain ⟨ξ, gainR, r₀, hξ, hgainR, hr₀, hr₀1, hring⟩ := general_discretized_ring_growth ε β hε hβ
  let g := min gainR 1
  have hg : 0 < g := lt_min hgainR (by norm_num)
  have hg1 : g ≤ 1 := min_le_right _ _
  let η := min (ξ / 2) (g / 100)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηξ : η ≤ ξ / 2 := min_le_left _ _
  have hηg : η ≤ g / 100 := min_le_right _ _
  obtain ⟨dC, hdC, hdC1, hbudgetC⟩ := exists_monomial_bound ((9 : ℝ) ^ ξ)
    (a := ξ - η) (b := 0) (by linarith)
  obtain ⟨dN, hdN, hdN1, hbudgetN⟩ := exists_monomial_bound 81 (a := g / 2) (b := 0) (by positivity)
  obtain ⟨dP, hdP, hdP1, hbudgetP⟩ := exists_monomial_bound ((6 : ℝ) ^ (9 : ℕ))
    (a := g / 4) (b := 0) (by positivity)
  refine ⟨η, g / 100, min (r₀ / 9) (min dC (min dN dP)), hη, by positivity,
    lt_min (by positivity) (lt_min hdC (lt_min hdN hdP)), ?_, ?_⟩
  · apply le_trans (min_le_left _ _)
    linarith
  intro δ σ C hδ hδs hσ hσmax hC hCb A hA1 hA hAF m cc hcov
  have hsR : δ ≤ r₀ / 9 := hδs.trans (min_le_left _ _)
  have hsC : δ ≤ dC := (hδs.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hsN : δ ≤ dN := ((hδs.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hsP : δ ≤ dP := ((hδs.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hρ : 0 < 9 * δ := by positivity
  have hρR : 9 * δ ≤ r₀ := by linarith
  have hρ1 : 9 * δ ≤ 1 := hρR.trans hr₀1
  have hδ1 : δ ≤ 1 := by linarith
  have hCρ : C ≤ (9 * δ) ^ (-ξ) := hCb.trans (scaled_error_budget hδ
    (by simpa only [Real.rpow_zero] using hbudgetC δ hδ hsC))
  have hAFρ : RealFiniteFrostman (9 * δ) C σ A := fun x r hr => hAF x r (by linarith)
  have hAne : A.Nonempty := ⟨1, hA1⟩
  have hBne : (A * A).Nonempty := hAne.mul hAne
  obtain ⟨n, centers, hcover, hPlun⟩ := real_plunnecke_nine hδ (A * A) hBne cc hcov
  have hcover' := hcover.mono_set (ring_expression_subset_nine_products A hA1)
  have hlong := hring (9 * δ) σ C hρ hρR hσ hσmax hC hCρ A hAne hA hAFρ n centers hcover'
  have hlong' : (9 * δ) ^ (-σ - g) ≤ (n : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by have := min_le_left gainR (1 : ℝ); dsimp [g]; linarith)).trans hlong
  have hn : δ ^ (-σ - g / 2) ≤ (n : ℝ) :=
    (nine_scale_power_lower hδ (by linarith) hg1
      (by simpa only [Real.rpow_zero] using hbudgetN δ hδ hsN)).trans hlong'
  have hAsub : A ⊆ A * A := by
    intro a ha
    simpa only [one_mul] using Finset.mul_mem_mul hA1 ha
  have hgrid : ((A.image (realGridIndex δ)).card : ℝ) ≤ ((A * A).image (realGridIndex δ)).card := by
    exact_mod_cast Finset.card_le_card (Finset.image_subset_image hAsub)
  have hGcount : 1 ≤ (((A * A).image (realGridIndex δ)).card : ℝ) * C * δ ^ σ :=
    (hAF.grid_card_lower hδ hAne).trans (by gcongr)
  have hGlow := grid_power_lower hδ (Nat.cast_nonneg _) hCb hGcount
  exact ninth_power_growth hδ hδ1 hηg hg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hn hGlow hPlun (by simpa only [Real.rpow_zero] using hbudgetP δ hδ hsP)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_normalized_error, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductNormalizationNumerics.lean:22-31, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem product_normalized_error {δ ρ κ η : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hρ : 0 < ρ) (hupper : ρ ≤ δ ^ (1 - 200 * κ))
    (hη : 0 < η) (hκ1 : κ ≤ 1 / 10000) (hκη : κ ≤ η / 100) :
    δ ^ (-κ) ≤ ρ ^ (-η) := by
  have he : κ ≤ (1 - 200 * κ) * η := by nlinarith
  calc
    δ ^ (-κ) ≤ δ ^ ((1 - 200 * κ) * (-η)) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by nlinarith)
    _ = (δ ^ (1 - 200 * κ)) ^ (-η) := Real.rpow_mul hδ.le _ _
    _ ≤ ρ ^ (-η) := Real.rpow_le_rpow_of_nonpos hρ hupper (by linarith)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_normalized_gain, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductNormalizationNumerics.lean:33-46, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem product_normalized_gain {δ ρ κ σ g : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hρ : 0 < ρ) (hupper : ρ ≤ δ ^ (1 - 200 * κ))
    (hκ : 0 < κ) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hg : 0 < g) (hg1 : g ≤ 1) (hκg : κ ≤ g / 1000) :
    δ ^ (-σ - g / 2) ≤ ρ ^ (-σ - g) := by
  have hexp : (1 - 200 * κ) * (-σ - g) ≤ -σ - g / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hσ1 hκ.le
    have h2 := mul_le_mul_of_nonneg_left hg1 hκ.le
    nlinarith
  calc
    δ ^ (-σ - g / 2) ≤ δ ^ ((1 - 200 * κ) * (-σ - g)) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hexp
    _ = (δ ^ (1 - 200 * κ)) ^ (-σ - g) := Real.rpow_mul hδ.le _ _
    _ ≤ ρ ^ (-σ - g) := Real.rpow_le_rpow_of_nonpos hρ hupper (by linarith)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.general_product_sum_growth, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GeneralProductSumGrowth.lean:16-101, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- A sum of two products expands every compact range of positive
Frostman exponents below one, with no separation assumption. -/
theorem general_product_sum_growth (ε β : ℝ) (hε : 0 < ε) (hβ : 0 < β) :
    ∃ η gain δ₀ : ℝ, 0 < η ∧ 0 < gain ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ σ C : ℝ, 0 < δ → δ ≤ δ₀ → β ≤ σ → σ ≤ 1 - ε →
        1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A : Finset ℝ, A.Nonempty → (∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1) →
          RealFiniteFrostman δ C σ A →
          CoverLower δ (↑(A * A + A * A) : Set ℝ) (δ ^ (-σ - gain)) := by
  classical
  obtain ⟨ηU, gainU, rU, hηU, hgainU, hrU, hrU1, hunit⟩ := general_unit_product_sum_growth ε β hε hβ
  let g := min gainU 1
  have hg : 0 < g := lt_min hgainU (by norm_num)
  have hg1 : g ≤ 1 := min_le_right _ _
  let κ := min (ηU / 100) (min (g / 1000) (1 / 10000))
  have hκ : 0 < κ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hκη : κ ≤ ηU / 100 := min_le_left _ _
  have hκg : κ ≤ g / 1000 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ1 : κ ≤ 1 / 10000 := (min_le_right _ _).trans (min_le_right _ _)
  let b := min β 1
  let η := κ * b
  have hb : 0 < b := lt_min hβ (by norm_num)
  have hb1 : b ≤ 1 := min_le_right _ _
  have hbβ : b ≤ β := min_le_left _ _
  have hη : 0 < η := mul_pos hκ hb
  have hηκ : η ≤ κ := by dsimp [η]; nlinarith
  obtain ⟨dC, hdC, hdC1, hcut⟩ := exists_monomial_bound 128 (a := κ) (b := 0) hκ
  obtain ⟨dR, hdR, hdR1, hscale⟩ := exists_monomial_bound (1 / rU)
    (a := 1 - 200 * κ) (b := 0) (by linarith)
  refine ⟨η, g / 2, min dC (min dR (1 / 2)), hη, by positivity,
    lt_min hdC (lt_min hdR (by norm_num)), (min_le_left _ _).trans hdC1, ?_⟩
  intro δ σ C hδ hδs hσ hσmax hC hCb A hAne hA hAF m cc hcov
  have hδ1 : δ ≤ 1 := (hδs.trans (min_le_left _ _)).trans hdC1
  have hδlt : δ < 1 := by
    have hh := (hδs.trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith
  have hCbκ : C ≤ δ ^ (-κ) := hCb.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hδq : δ ≤ δ ^ (100 * κ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : 100 * κ ≤ 1)
  have hpairbudget : C * (δ ^ (100 * κ)) ^ σ < 1 := by
    have hκσ := mul_le_mul_of_nonneg_left (hbβ.trans hσ) hκ.le
    calc
      C * (δ ^ (100 * κ)) ^ σ ≤ δ ^ (-η) * (δ ^ (100 * κ)) ^ σ := by gcongr
      _ = δ ^ (100 * κ * σ - η) := by rw [← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]; congr 1; ring
      _ ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by dsimp [η] at *; nlinarith)
      _ < 1 := Real.rpow_lt_one hδ.le hδlt hη
  obtain ⟨c, hc, d, hd, hcd⟩ := hAF.exists_separated_pair hAne hδq hpairbudget
  let t := A.max' hAne
  have htA : t ∈ A := Finset.max'_mem A hAne
  have hmax (a : ℝ) (ha : a ∈ A) : a ≤ t := Finset.le_max' A a ha
  have hsize : δ ^ (100 * κ) ≤ t := hcd.trans (abs_le.mpr
    ⟨by linarith [(hA c hc).1, hmax d hd], by linarith [(hA d hd).1, hmax c hc]⟩)
  have ht : 0 < t := (Real.rpow_pos_of_pos hδ _).trans_le hsize
  have ht1 : t ≤ 1 := (hA t htA).2
  let B := A.image (fun a => a / t)
  have hB1 : (1 : ℝ) ∈ B := by
    exact Finset.mem_image.mpr ⟨t, htA, div_self ht.ne'⟩
  have hB (b : ℝ) (hb : b ∈ B) : b ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨div_nonneg (hA a ha).1 ht.le, (div_le_one ht).mpr (hmax a ha)⟩
  let ρ := δ / t ^ 2
  have hρ : 0 < ρ := div_pos hδ (by positivity)
  have hρbound : ρ ≤ δ ^ (1 - 200 * κ) := product_normalized_mesh_upper hδ ht hsize
  have hρU : ρ ≤ rU := by
    apply hρbound.trans
    have hh := hscale δ hδ ((hδs.trans (min_le_right _ _)).trans (min_le_left _ _))
    rw [Real.rpow_zero] at hh
    have hh' : δ ^ (1 - 200 * κ) / rU ≤ 1 := by convert hh using 1 <;> ring
    have hh'' := (div_le_iff₀ hrU).mp hh'
    simpa only [one_mul] using hh''
  have hρ1 : ρ ≤ 1 := hρU.trans hrU1
  have hscale' : δ ≤ t * ρ := by
    have hid : t * ρ = δ / t := by dsimp [ρ]; field_simp
    rw [hid]
    apply (le_div_iff₀ ht).mpr
    nlinarith
  have hBF : RealFiniteFrostman ρ C σ B := hAF.div_image hδ ht ht1 (by linarith) (by linarith) hscale'
  have hCρ : C ≤ ρ ^ (-ηU) := hCbκ.trans
    (product_normalized_error hδ hδ1 hρ hρbound hηU hκ1 hκη)
  have hcoverB := Covers.div_product_sum ht hcov
  have hcount := hunit ρ σ C hρ hρU hσ hσmax hC hCρ B hB1 hB hBF m _ hcoverB
  have hcount' : ρ ^ (-σ - g) ≤ (m : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_ge hρ hρ1
      (by have := min_le_left gainU (1 : ℝ); dsimp [g]; linarith)).trans hcount
  exact (product_normalized_gain hδ hδ1 hρ hρbound hκ (by linarith) (by linarith)
    hg hg1 hκg).trans hcount'

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.local_sum_packing_power, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/LocalSumPacking.lean:60-70, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- Entropy of a summand bounds the local density of the other summand. -/
theorem local_sum_packing_power {δ r s x : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (A R : Finset ℝ) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (hR : CoverLower (8 * r) (↑R : Set ℝ) ((8 * r) ^ (-s)))
    {m : ℕ} (cc : Fin m → ℝ) (hcov : Covers (3 * δ) (↑(A + R) : Set ℝ) cc) :
    ((A.filter (fun a => dist a x ≤ r)).card : ℝ) ≤ 18 * (m : ℝ) * (8 * r) ^ s := by
  have hh := local_sum_packing_count (x := x) hδ hδr A R hsep hR cc hcov
  have hr : 0 < 8 * r := by have := hδ.trans_le hδr; positivity
  have hm := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hr.le s)
  have hid : (8 * r) ^ (-s) * (8 * r) ^ s = 1 := by rw [← Real.rpow_add hr]; simp
  simpa only [mul_assoc, hid, mul_one] using hm

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_frostman_large_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductFrostmanNumerics.lean:25-47, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem product_frostman_large_budget {δ η ν p r s : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hp : 0 < p) (hpν : p ≤ ν / 10) (hην : η ≤ ν / 100)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hr : δ ^ p / 8 ≤ r)
    (hconst : 248832 ≤ δ ^ (-η)) : 1 ≤ δ ^ (-ν) * r ^ s := by
  have ht : 0 < δ ^ p / 8 := by positivity
  have ht1 : δ ^ p / 8 ≤ 1 := by have hh := Real.rpow_le_one hδ.le hδ1 hp.le; linarith
  have hpow : (δ ^ p / 8) ^ (2 : ℕ) ≤ r ^ s := by
    calc
      (δ ^ p / 8) ^ (2 : ℕ) = (δ ^ p / 8) ^ (2 : ℝ) := by norm_num
      _ ≤ (δ ^ p / 8) ^ s := Real.rpow_le_rpow_of_exponent_ge ht ht1 hs2
      _ ≤ _ := Real.rpow_le_rpow ht.le hr hs
  have h64 : (64 : ℝ) ≤ δ ^ (2 * p - ν) :=
    ((by norm_num : (64 : ℝ) ≤ 248832).trans hconst).trans
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  calc
    (1 : ℝ) ≤ δ ^ (2 * p - ν) / 64 := by linarith
    _ = δ ^ (-ν) * (δ ^ p / 8) ^ (2 : ℕ) := by
      rw [div_pow, ← Real.rpow_mul_natCast hδ.le]
      have hid : δ ^ (-ν) * (δ ^ (p * (2 : ℕ)) / 8 ^ (2 : ℕ)) =
          (δ ^ (-ν) * δ ^ (p * (2 : ℕ))) / 64 := by norm_num; ring
      rw [hid, ← Real.rpow_add hδ]
      congr 1; norm_num; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hδ.le _)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_frostman_small_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductFrostmanNumerics.lean:12-23, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem product_frostman_small_budget {δ η ν s : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hην : 4 * η ≤ ν) (hs : s ≤ 2) (hconst : 248832 ≤ δ ^ (-η)) :
    18 * 216 * (δ ^ (-η)) ^ 3 * (8 : ℝ) ^ s ≤ δ ^ (-ν) := by
  have h8 : (8 : ℝ) ^ s ≤ 64 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hs
    norm_num at hh
    exact hh
  calc
    18 * 216 * (δ ^ (-η)) ^ 3 * (8 : ℝ) ^ s ≤ 248832 * (δ ^ (-η)) ^ 3 := by nlinarith [pow_nonneg (Real.rpow_nonneg hδ.le (-η)) 3]
    _ ≤ δ ^ (-η) * (δ ^ (-η)) ^ 3 := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = δ ^ (-4 * η) := by rw [← Real.rpow_mul_natCast hδ.le, ← Real.rpow_add hδ]; congr 1; norm_num; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_triple_cover, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductTripleCover.lean:14-50, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- Small product doubling controls the sum of the original set and two
product sets, at three times the original radius. -/
theorem product_triple_cover {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (A : Finset ℝ) (hA1 : (1 : ℝ) ∈ A)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (hsmall : RealCoverBound δ (A * A + A * A) (K * (A.card : ℝ))) :
    RealCoverBound (3 * δ) (A + (A * A + A * A)) (216 * K ^ 3 * (A.card : ℝ)) := by
  classical
  obtain ⟨m, cc, hc, hm⟩ := hsmall
  have hAne : A.Nonempty := ⟨1, hA1⟩
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hAne
  obtain ⟨n, centers, hcover, hn⟩ := real_plunnecke_cover hδ (A * A) (hAne.mul hAne) cc hc 3 0
  norm_num only [Nat.add_zero, Nat.cast_ofNat, zero_nsmul, sub_zero] at hcover hn
  have hsub : A ⊆ A * A := by
    intro a ha
    simpa only [one_mul] using Finset.mul_mem_mul hA1 ha
  have hG : (A.card : ℝ) ≤ (((A * A).image (realGridIndex δ)).card : ℝ) := by
    have hh := Finset.card_le_card (Finset.image_subset_image (f := realGridIndex δ) hsub)
    rw [Finset.card_image_iff.mpr (realGridIndex_injective hδ hsep)] at hh
    exact_mod_cast hh
  have hGp : (0 : ℝ) < ((A * A).image (realGridIndex δ)).card := hAp.trans_le hG
  have hlong : A + (A * A + A * A) ⊆ (3 : ℕ) • (A * A) := by
    have hs := Finset.add_subset_add hsub (Finset.Subset.rfl : A * A + A * A ⊆ A * A + A * A)
    have hid : (3 : ℕ) • (A * A) = A * A + (A * A + A * A) := by
      rw [show (3 : ℕ) = 1 + 2 by decide, add_nsmul, one_nsmul, two_nsmul]
    rwa [hid]
  refine ⟨n, centers, hcover.mono_set hlong, ?_⟩
  have hden : (n : ℝ) * (((A * A).image (realGridIndex δ)).card : ℝ) ^ 2 ≤ (6 * (m : ℝ)) ^ 3 := by
    have hh := mul_le_mul_of_nonneg_right hn (sq_nonneg (((A * A).image (realGridIndex δ)).card : ℝ))
    convert hh using 1 <;> field_simp
  have hmul : (n : ℝ) * (A.card : ℝ) ^ 2 ≤ (216 * K ^ 3 * (A.card : ℝ)) * (A.card : ℝ) ^ 2 := by
    calc
      (n : ℝ) * (A.card : ℝ) ^ 2 ≤ (n : ℝ) * (((A * A).image (realGridIndex δ)).card : ℝ) ^ 2 := by gcongr
      _ ≤ (6 * (m : ℝ)) ^ 3 := hden
      _ ≤ (6 * (K * (A.card : ℝ))) ^ 3 := by gcongr
      _ = _ := by ring
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hAp)).mp hmul

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_frostman_improvement, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductFrostmanImprovement.lean:17-90, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- If a separated set containing one has small product doubling, its
Frostman exponent improves. Coarse-scale product growth supplies the
packing estimates at each scale. -/
theorem product_frostman_improvement (ε β : ℝ) (hε : 0 < ε) (hβ : 0 < β) :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧ ∀ ν : ℝ, 0 < ν →
      ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
        ∀ δ σ : ℝ, 0 < δ → δ ≤ δ₀ → β ≤ σ → σ ≤ 1 - ε →
          ∀ A : Finset ℝ, (1 : ℝ) ∈ A → (∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1) →
            RealFiniteFrostman δ (δ ^ (-η)) σ A →
            (∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b) →
            RealCoverBound δ (A * A + A * A) (δ ^ (-η) * (A.card : ℝ)) →
            RealFiniteFrostman δ (δ ^ (-ν)) (σ + g) A := by
  classical
  obtain ⟨ηS, gS, rS, hηS, hgS, hrS, hrS1, hprod⟩ := general_product_sum_growth ε β hε hβ
  let g := min gS 1
  have hg : 0 < g := lt_min hgS (by norm_num)
  have hg1 : g ≤ 1 := min_le_right _ _
  have hgg : g ≤ gS := min_le_left _ _
  refine ⟨g, hg, hg1, ?_⟩
  intro ν hν
  let p := min ν 1 / 10
  let η := min (ν / 100) (p * ηS / 2)
  have hp : 0 < p := by dsimp [p]; exact div_pos (lt_min hν (by norm_num)) (by norm_num)
  have hpν : p ≤ ν / 10 := by dsimp [p]; linarith [min_le_left ν (1 : ℝ)]
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hην : η ≤ ν / 100 := min_le_left _ _
  have hηp : η ≤ p * ηS / 2 := min_le_right _ _
  obtain ⟨dC, hdC, hdC1, hcut⟩ := exists_power_bound 248832 hη
  obtain ⟨dR, hdR, hdR1, hscale⟩ := exists_monomial_bound (1 / rS) (a := p) (b := 0) hp
  refine ⟨η, min dC dR, hη, lt_min hdC hdR, (min_le_left _ _).trans hdC1, ?_⟩
  intro δ σ hδ hδs hσ hσmax A hA1 hAb hAF hsep hsmall
  have hδ1 : δ ≤ 1 := (hδs.trans (min_le_left _ _)).trans hdC1
  have hconst := hcut δ hδ (hδs.trans (min_le_left _ _))
  have hC : 1 ≤ δ ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hAne : A.Nonempty := ⟨1, hA1⟩
  have hsig : 0 ≤ σ + g := by linarith
  have hsig2 : σ + g ≤ 2 := by linarith
  obtain ⟨n, centers, hc, hn⟩ := product_triple_cover hδ (Real.rpow_nonneg hδ.le _) A hA1 hsep hsmall
  intro x r hδr
  have hr : 0 < r := hδ.trans_le hδr
  by_cases hsmallr : 8 * r ≤ δ ^ p
  · have hρ : 0 < 8 * r := by positivity
    have hρS : 8 * r ≤ rS := by
      apply hsmallr.trans
      have hh := hscale δ hδ (hδs.trans (min_le_right _ _))
      rw [Real.rpow_zero] at hh
      have hh' : δ ^ p / rS ≤ 1 := by convert hh using 1 <;> ring
      have hh'' := (div_le_iff₀ hrS).mp hh'
      simpa only [one_mul] using hh''
    have hρ1 : 8 * r ≤ 1 := hρS.trans hrS1
    have hCF : δ ^ (-η) ≤ (8 * r) ^ (-ηS) := by
      calc
        δ ^ (-η) ≤ δ ^ (p * (-ηS)) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by nlinarith)
        _ = (δ ^ p) ^ (-ηS) := Real.rpow_mul hδ.le _ _
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos hρ hsmallr (by linarith)
    have hAFρ : RealFiniteFrostman (8 * r) (δ ^ (-η)) σ A := fun y s hs => hAF y s (by linarith)
    have hgrowth := hprod (8 * r) σ (δ ^ (-η)) hρ hρS hσ hσmax hC hCF A hAne hAb hAFρ
    have hgrowth' : CoverLower (8 * r) (↑(A * A + A * A) : Set ℝ) ((8 * r) ^ (-(σ + g))) := by
      intro m cc hcov
      have hh := hgrowth m cc hcov
      exact (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)).trans hh
    have hlocal := local_sum_packing_power (x := x) hδ hδr A (A * A + A * A) hsep hgrowth' centers hc
    have hbudget := product_frostman_small_budget (ν := ν) (s := σ + g) hδ hδ1 (by linarith) hsig2 hconst
    calc
      ((A.filter (fun a => dist a x ≤ r)).card : ℝ) ≤ 18 * (n : ℝ) * (8 * r) ^ (σ + g) := hlocal
      _ ≤ 18 * (216 * (δ ^ (-η)) ^ 3 * (A.card : ℝ)) * (8 * r) ^ (σ + g) := by gcongr
      _ = (18 * 216 * (δ ^ (-η)) ^ 3 * (8 : ℝ) ^ (σ + g)) * r ^ (σ + g) * (A.card : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hr.le]; ring
      _ ≤ _ := by gcongr
  · have hlarge : δ ^ p / 8 ≤ r := by linarith
    have hbudget := product_frostman_large_budget hδ hδ1 hp hpν hην hsig hsig2 hlarge hconst
    have hcA : ((A.filter (fun a => dist a x ≤ r)).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le A _
    exact hcA.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card))

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_frostman_iteration, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductFrostmanIteration.lean:15-58, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- A finite number of improvements can be made while reserving an
arbitrarily prescribed error in the final Frostman constant. -/
theorem product_frostman_iteration (ε β : ℝ) (hε : 0 < ε) (hβ : 0 < β) :
    ∃ g : ℝ, 0 < g ∧ ∀ N : ℕ, β + (N : ℝ) * g ≤ 1 - ε + g →
      ∀ ν : ℝ, 0 < ν → ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
          ∀ A : Finset ℝ, (1 : ℝ) ∈ A → (∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1) →
            RealFiniteFrostman δ (δ ^ (-η)) β A →
            (∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b) →
            RealCoverBound δ (A * A + A * A) (δ ^ (-η) * (A.card : ℝ)) →
            RealFiniteFrostman δ (δ ^ (-ν)) (β + (N : ℝ) * g) A := by
  classical
  obtain ⟨g, hg, hg1, hstep⟩ := product_frostman_improvement ε β hε hβ
  refine ⟨g, hg, ?_⟩
  intro N
  induction N with
  | zero =>
      intro hN ν hν
      refine ⟨ν, 1, hν, by norm_num, le_rfl, ?_⟩
      intro δ hδ hδ1 A hA1 hAb hAF hsep hsmall
      simpa only [Nat.cast_zero, zero_mul, add_zero] using hAF
  | succ N ih =>
      intro hN ν hν
      obtain ⟨ηS, dS, hηS, hdS, hdS1, hboost⟩ := hstep ν hν
      have hprev : β + (N : ℝ) * g ≤ 1 - ε := by
        push_cast at hN
        nlinarith
      have hprev' : β + (N : ℝ) * g ≤ 1 - ε + g := by linarith
      obtain ⟨ηP, dP, hηP, hdP, hdP1, hprevboost⟩ := ih hprev' ηS hηS
      refine ⟨min ηS ηP, min dS dP, lt_min hηS hηP, lt_min hdS hdP,
        (min_le_left _ _).trans hdS1, ?_⟩
      intro δ hδ hδs A hA1 hAb hAF hsep hsmall
      have hδ1 : δ ≤ 1 := (hδs.trans (min_le_left _ _)).trans hdS1
      have herrorS : δ ^ (-(min ηS ηP)) ≤ δ ^ (-ηS) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith [min_le_left ηS ηP])
      have herrorP : δ ^ (-(min ηS ηP)) ≤ δ ^ (-ηP) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith [min_le_right ηS ηP])
      have hFprev := hprevboost δ hδ (hδs.trans (min_le_right _ _)) A hA1 hAb
        (hAF.weaken hδ herrorP) hsep
        (hsmall.mono Finset.Subset.rfl (mul_le_mul_of_nonneg_right herrorP (Nat.cast_nonneg _)))
      have hh := hboost δ (β + (N : ℝ) * g) hδ (hδs.trans (min_le_left _ _))
        (by have hh := mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hg.le; linarith) hprev A hA1 hAb hFprev hsep
        (hsmall.mono Finset.Subset.rfl (mul_le_mul_of_nonneg_right herrorS (Nat.cast_nonneg _)))
      convert hh using 1 <;> push_cast <;> ring

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
