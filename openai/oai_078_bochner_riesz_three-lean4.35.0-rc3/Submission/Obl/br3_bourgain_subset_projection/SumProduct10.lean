import Submission.Obl.br3_bourgain_subset_projection.SumProduct09

noncomputable section

set_option linter.unusedVariables false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_normalized_error, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductNormalizationNumerics.lean:22-31, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_normalized_gain, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductNormalizationNumerics.lean:33-46, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.general_product_sum_growth, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GeneralProductSumGrowth.lean:16-101, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.local_sum_packing_power, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/LocalSumPacking.lean:60-70, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_frostman_large_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductFrostmanNumerics.lean:25-47, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting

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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_frostman_small_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductFrostmanNumerics.lean:12-23, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting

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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_triple_cover, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductTripleCover.lean:14-50, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_frostman_improvement, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductFrostmanImprovement.lean:17-90, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_frostman_iteration, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductFrostmanIteration.lean:15-58, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.weak_unit_product_growth, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/WeakUnitProductGrowth.lean:16-77, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- Product sums grow relative to cardinality under any fixed positive
Frostman exponent and any entropy upper exponent bounded away from one.
This normalized version retains one as an element. -/
theorem weak_unit_product_growth (ε β : ℝ) (hε : 0 < ε) (hβ : 0 < β) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ τ α C : ℝ, 0 < δ → δ ≤ δ₀ → β ≤ τ → α ≤ 1 - ε →
        1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A : Finset ℝ, (1 : ℝ) ∈ A → (∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1) →
          RealFiniteFrostman δ C τ A →
          (∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b) →
          (A.card : ℝ) ≤ δ ^ (-α - η) →
          CoverLower δ (↑(A * A + A * A) : Set ℝ) (δ ^ (-η) * (A.card : ℝ)) := by
  classical
  let e := min ε (1 / 4)
  let b := min β (1 / 4)
  have he : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 1 / 4 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  have hb : 0 < b := lt_min hβ (by norm_num)
  have hb1 : b ≤ 1 / 4 := min_le_right _ _
  have hbβ : b ≤ β := min_le_left _ _
  obtain ⟨g, hg, hiter⟩ := product_frostman_iteration (e / 2) b (by positivity) hb
  have hex : ∃ N : ℕ, 1 - e / 2 < b + (N : ℝ) * g := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 - e / 2 - b) / g)
    have hh := (div_lt_iff₀ hg).mp hN
    exact ⟨N, by linarith⟩
  let N := Nat.find hex
  have hNlow : 1 - e / 2 < b + (N : ℝ) * g := Nat.find_spec hex
  have hNhigh : b + (N : ℝ) * g ≤ 1 - e / 2 + g := by
    by_cases hN0 : N = 0
    · simp only [hN0, Nat.cast_zero, zero_mul, add_zero]
      linarith
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hN0
      have hbefore : ¬ (1 - e / 2 < b + (k : ℝ) * g) := Nat.find_min hex (by change k < N; omega)
      have hbefore' : b + (k : ℝ) * g ≤ 1 - e / 2 := le_of_not_gt hbefore
      rw [hk]
      push_cast
      nlinarith
  obtain ⟨ηI, dI, hηI, hdI, hdI1, hfinal⟩ := hiter N hNhigh (e / 8) (by positivity)
  let η := min ηI (e / 8)
  have hη : 0 < η := lt_min hηI (by positivity)
  have hηI' : η ≤ ηI := min_le_left _ _
  have hηe : η ≤ e / 8 := min_le_right _ _
  refine ⟨η, min dI (1 / 2), hη, lt_min hdI (by norm_num),
    (min_le_left _ _).trans hdI1, ?_⟩
  intro δ τ α C hδ hδs hτ hα hC hCb A hA1 hAb hAF hsep hAc
  have hδ1 : δ ≤ 1 := (hδs.trans (min_le_left _ _)).trans hdI1
  have hδlt : δ < 1 := by have hh := hδs.trans (min_le_right _ _); linarith
  have herr : δ ^ (-η) ≤ δ ^ (-ηI) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hAFb := hAF.lower_exponent hδ hC hb.le (hbβ.trans hτ)
  by_contra hbad
  unfold CoverLower at hbad
  push_neg at hbad
  obtain ⟨m, cc, hc, hm⟩ := hbad
  have hsmall : RealCoverBound δ (A * A + A * A) (δ ^ (-ηI) * (A.card : ℝ)) :=
    ⟨m, cc, hc, hm.le.trans (mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg _))⟩
  have hFend := hfinal δ hδ (hδs.trans (min_le_left _ _)) A hA1 hAb
    (hAFb.weaken hδ (hCb.trans herr)) hsep hsmall
  have hlower := hFend.card_power_lower hδ (show A.Nonempty from ⟨1, hA1⟩) le_rfl
  have hstrict : δ ^ (-α - η) < δ ^ (e / 8 - (b + (N : ℝ) * g)) :=
    Real.rpow_lt_rpow_of_exponent_gt hδ hδlt (by linarith)
  exact (not_le_of_gt hstrict) (hlower.trans hAc)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.weak_product_growth, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/WeakProductGrowth.lean:18-162, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

set_option maxHeartbeats 400000 in
/-- Relative two-product growth under any fixed positive nonconcentration
exponent and an independent entropy upper exponent below one. -/
theorem weak_product_growth (ε β : ℝ) (hε : 0 < ε) (hβ : 0 < β) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ τ α C : ℝ, 0 < δ → δ ≤ δ₀ → β ≤ τ →
        0 ≤ α → α ≤ 1 - ε → 1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A : Finset ℝ, A.Nonempty → (∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1) →
          RealFiniteFrostman δ C τ A →
          (∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b) →
          (A.card : ℝ) ≤ δ ^ (-α - η) →
          CoverLower δ (↑(A * A + A * A) : Set ℝ) (δ ^ (-η) * (A.card : ℝ)) := by
  classical
  obtain ⟨ηU, rU, hηU, hrU, hrU1, hunit⟩ := weak_unit_product_growth ε β hε hβ
  let g := min ηU 1
  have hg : 0 < g := lt_min hηU (by norm_num)
  have hg1 : g ≤ 1 := min_le_right _ _
  have hgη : g ≤ ηU := min_le_left _ _
  let κ := g / 100000
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκg : κ ≤ g / 10000 := by dsimp [κ]; linarith
  have hκ1 : κ ≤ 1 / 10000 := by dsimp [κ]; linarith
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
  refine ⟨η, min dC dR, hη, lt_min hdC hdR, (min_le_left _ _).trans hdC1, ?_⟩
  intro δ τ α C hδ hδs hτ hα0 hα hC hCb A hAne hAb hAF hsep hAc m cc hcov
  have hδ1 : δ ≤ 1 := (hδs.trans (min_le_left _ _)).trans hdC1
  have hsmall : 128 * δ ^ κ ≤ 1 := by
    simpa only [Real.rpow_zero] using hcut δ hδ (hδs.trans (min_le_left _ _))
  have hδlt : δ < 1 := by
    by_contra hh
    have heq : δ = 1 := le_antisymm hδ1 (le_of_not_gt hh)
    simp only [heq, Real.one_rpow] at hsmall
    norm_num at hsmall
  have hCbκ : C ≤ δ ^ (-κ) := hCb.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hAcκ : (A.card : ℝ) ≤ δ ^ (-α - κ) := hAc.trans
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hδq : δ ≤ δ ^ (100 * κ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : 100 * κ ≤ 1)
  have hpairbudget : C * (δ ^ (100 * κ)) ^ τ < 1 := by
    have hκτ := mul_le_mul_of_nonneg_left (hbβ.trans hτ) hκ.le
    calc
      C * (δ ^ (100 * κ)) ^ τ ≤ δ ^ (-η) * (δ ^ (100 * κ)) ^ τ := by gcongr
      _ = δ ^ (100 * κ * τ - η) := by rw [← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]; congr 1; ring
      _ ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by dsimp [η] at *; nlinarith)
      _ < 1 := Real.rpow_lt_one hδ.le hδlt hη
  obtain ⟨c, hc, d, hd, hcd⟩ := hAF.exists_separated_pair hAne hδq hpairbudget
  let t := A.max' hAne
  have htA : t ∈ A := Finset.max'_mem A hAne
  have hmax (a : ℝ) (ha : a ∈ A) : a ≤ t := Finset.le_max' A a ha
  have hsize : δ ^ (100 * κ) ≤ t := hcd.trans (abs_le.mpr
    ⟨by linarith [(hAb c hc).1, hmax d hd], by linarith [(hAb d hd).1, hmax c hc]⟩)
  have ht : 0 < t := (Real.rpow_pos_of_pos hδ _).trans_le hsize
  have ht1 : t ≤ 1 := (hAb t htA).2
  obtain ⟨B, hBA, htB, hBsep, hBcount⟩ := real_pinned_coarse_subset A hδ
    (div_pos hδ ht) htA hsep
  have hBN : t * (A.card : ℝ) ≤ 4 * (B.card : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hBcount ht.le
    have hid : t * (2 * (δ / t) / δ + 2) = 2 + 2 * t := by field_simp <;> ring
    rw [← mul_assoc, hid] at hh
    have hh' := mul_le_mul_of_nonneg_right ht1 (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card)
    nlinarith
  let d₀ := δ ^ (101 * κ)
  have hd₀ : 0 < d₀ := Real.rpow_pos_of_pos hδ _
  have hretain : d₀ * (A.card : ℝ) ≤ (B.card : ℝ) := by
    have hq : 4 * d₀ ≤ t := by
      calc
        4 * d₀ = (4 * δ ^ κ) * δ ^ (100 * κ) := by
          rw [mul_assoc, ← Real.rpow_add hδ]; dsimp [d₀]; congr 1; ring
        _ ≤ 1 * δ ^ (100 * κ) := mul_le_mul_of_nonneg_right (by nlinarith [Real.rpow_pos_of_pos hδ κ])
          (Real.rpow_nonneg hδ.le _)
        _ ≤ t := by simpa only [one_mul] using hsize
    have hh := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card)
    nlinarith
  have hd₀1 : d₀ ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by positivity)
  have hBF := hAF.subset hδ (by linarith) hd₀ hBA hretain
  let S := B.image (fun a => a / t)
  have hinj : Function.Injective (fun a : ℝ => a / t) := fun _ _ hab => (div_left_inj' ht.ne').mp hab
  have hScard : S.card = B.card := Finset.card_image_of_injective _ hinj
  have hS1 : (1 : ℝ) ∈ S := Finset.mem_image.mpr ⟨t, htB, div_self ht.ne'⟩
  have hSb (b : ℝ) (hb : b ∈ S) : b ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨div_nonneg (hAb a (hBA ha)).1 ht.le, (div_le_one ht).mpr (hmax a (hBA ha))⟩
  let ρ := δ / t ^ 2
  have hρ : 0 < ρ := div_pos hδ (by positivity)
  have hρbound : ρ ≤ δ ^ (1 - 200 * κ) := product_normalized_mesh_upper hδ ht hsize
  have hρU : ρ ≤ rU := by
    apply hρbound.trans
    have hh := hscale δ hδ (hδs.trans (min_le_right _ _))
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
  have hSF : RealFiniteFrostman ρ (C / d₀) τ S :=
    hBF.div_image hδ ht ht1 (by positivity) (by linarith) hscale'
  have hSsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ρ ≤ dist a b := by
    intro a ha b hb hne
    change a ∈ B.image (fun a => a / t) at ha
    change b ∈ B.image (fun a => a / t) at hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    have hh := hBsep u hu v hv (fun huv => hne (huv ▸ rfl))
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos ht]
    have hdiv := div_le_div_of_nonneg_right hh ht.le
    convert hdiv using 1 <;> dsimp [ρ] <;> field_simp <;> ring
  have hnum := relative_normalized_bounds hδ hδ1 hρ hρbound hκ hg hg1 hκg hα0 (by linarith : α ≤ 1)
  have hCρ : C / d₀ ≤ ρ ^ (-ηU) := by
    calc
      C / d₀ ≤ δ ^ (-κ) / δ ^ (101 * κ) := div_le_div_of_nonneg_right hCbκ hd₀.le
      _ = δ ^ (-(102 * κ)) := by rw [← Real.rpow_sub hδ]; congr 1; ring
      _ ≤ ρ ^ (-g) := hnum.1
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  have hSupper : (S.card : ℝ) ≤ ρ ^ (-α - ηU) := by
    calc
      (S.card : ℝ) = (B.card : ℝ) := by rw [hScard]
      _ ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card hBA
      _ ≤ δ ^ (-α - κ) := hAcκ
      _ ≤ ρ ^ (-α - g) := hnum.2.1
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  have hCS : 1 ≤ C / d₀ := (le_div_iff₀ hd₀).mpr (by linarith)
  have hcoverB := Covers.div_product_sum ht (hcov.mono_set (Finset.add_subset_add
    (Finset.mul_subset_mul hBA hBA) (Finset.mul_subset_mul hBA hBA)))
  have hcount := hunit ρ τ α (C / d₀) hρ hρU hτ hα hCS hCρ S hS1 hSb hSF hSsep hSupper m _ hcoverB
  calc
    δ ^ (-η) * (A.card : ℝ) ≤ δ ^ (-κ) * (A.card : ℝ) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)) (Nat.cast_nonneg _)
    _ ≤ (ρ ^ (-g) * d₀) * (A.card : ℝ) :=
      mul_le_mul_of_nonneg_right hnum.2.2 (Nat.cast_nonneg _)
    _ ≤ ρ ^ (-g) * (S.card : ℝ) := by rw [hScard, mul_assoc]; gcongr
    _ ≤ ρ ^ (-ηU) * (S.card : ℝ) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)) (Nat.cast_nonneg _)
    _ ≤ _ := hcount

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.scalar_enlargement_grows, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarGrowth.lean:14-71, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- A net covering both additive and product enlargements must grow. The
Frostman hypothesis on the original summand is enough; none is assumed
on the set being enlarged. -/
theorem scalar_enlargement_grows (ε β : ℝ) (hε : 0 < ε) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ η g δ₀ : ℝ, 0 < η ∧ 0 < g ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ α : ℝ, 0 < δ → δ ≤ δ₀ → 0 ≤ α → α ≤ 1 - ε →
        ∀ R S U : Finset ℝ, R.Nonempty → S.Nonempty →
          (∀ r ∈ R, r ∈ Set.Icc (0 : ℝ) 1) →
          (∀ a ∈ R, ∀ b ∈ R, a ≠ b → δ ≤ dist a b) →
          (R.card : ℝ) ≤ δ ^ (-α - η) →
          RealFiniteFrostman δ (δ ^ (-g)) β S →
          RealCoverBound (2 * δ) (R + S) (U.card : ℝ) →
          RealCoverBound (2 * δ) (R * R + R * R) (U.card : ℝ) →
          δ ^ (-g) * (R.card : ℝ) ≤ (U.card : ℝ) := by
  obtain ⟨η, r₀, hη, hr₀, hr₀1, hprod⟩ := weak_product_growth ε β hε hβ
  let g := η / 4
  have hg : 0 < g := by dsimp [g]; positivity
  obtain ⟨d, hd, hd1, hcut⟩ := exists_power_bound 144 hg
  refine ⟨η, g, min r₀ (min d (1 / 2)), hη, hg, by positivity,
    (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num)), ?_⟩
  intro δ α hδ hδs hα0 hα R S U hR hS hRb hRsep hRcard hSF hsum hmul
  have hδr : δ ≤ r₀ := hδs.trans (min_le_left _ _)
  have hδd : δ ≤ d := hδs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδlt : δ < 1 := lt_of_le_of_lt
    (hδs.trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
  have hδ1 : δ ≤ 1 := hδlt.le
  have hconst : 144 ≤ δ ^ (-g) := hcut δ hδ hδd
  have hp : 0 < δ ^ (-g) := Real.rpow_pos_of_pos hδ _
  by_contra hfail
  have hUc : (U.card : ℝ) ≤ δ ^ (-g) * (R.card : ℝ) := le_of_lt (lt_of_not_ge hfail)
  have hsum' : RealCoverBound (2 * δ) (R + S) (δ ^ (-g) * (R.card : ℝ)) :=
    hsum.mono Finset.Subset.rfl hUc
  have hRF := frostman_of_small_sum R S hδ hp hβ.le hβ1 hp.le hS hSF hRsep hsum'
  have hcoeff : 144 * δ ^ (-g) * δ ^ (-g) ≤ δ ^ (-η) := by
    calc
      _ ≤ δ ^ (-g) * δ ^ (-g) * δ ^ (-g) := by gcongr
      _ = δ ^ (-(3 * g)) := by rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by dsimp [g]; linarith)
  have hRF' : RealFiniteFrostman δ (δ ^ (-η)) β R := hRF.weaken hδ hcoeff
  have hC : 1 ≤ δ ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hlower := hprod δ β α (δ ^ (-η)) hδ hδr le_rfl hα0 hα hC le_rfl R hR hRb hRF' hRsep hRcard
  obtain ⟨m, cc, hc, hm⟩ := hmul
  obtain ⟨n, centers, hcov, hn⟩ := hc.refine_radius hδ (by linarith : δ ≤ 2 * δ)
  have hn' : (n : ℝ) ≤ 6 * (U.card : ℝ) := by
    have hid : 2 * δ / δ = 2 := by field_simp
    rw [hid] at hn
    nlinarith
  have hlow := hlower n centers hcov
  have hupper : (n : ℝ) ≤ δ ^ (-(2 * g)) * (R.card : ℝ) := by
    calc
      (n : ℝ) ≤ 6 * (U.card : ℝ) := hn'
      _ ≤ δ ^ (-g) * (δ ^ (-g) * (R.card : ℝ)) := by gcongr; linarith
      _ = _ := by rw [← mul_assoc, ← Real.rpow_add hδ]; congr 2; ring
  have hRc : (0 : ℝ) < R.card := by exact_mod_cast Finset.card_pos.mpr hR
  have hstrict : δ ^ (-(2 * g)) * (R.card : ℝ) < δ ^ (-η) * (R.card : ℝ) := by
    apply mul_lt_mul_of_pos_right _ hRc
    exact Real.rpow_lt_rpow_of_exponent_gt hδ hδlt (by dsimp [g]; linarith)
  exact (not_le_of_gt hstrict) (hlow.trans hupper)

end Submission.Obl.br3_bourgain_subset_projection.SP

