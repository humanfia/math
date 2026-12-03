import Submission.Lib.BR3ScalarExpansion.Part3

/-! Allowed LOT-tree reuse. Each declaration below retains the attribution
returned by `lot search --global --use`; owned namespaces have been renamed. -/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.ratio_gap_frostman_count, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RatioGapFrostman.lean:18-56, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- A slope outside the truncated ratio family expands the Cartesian
product, with both local Frostman losses recorded. -/
theorem ratio_gap_frostman_count {δ ρ q C σ t : ℝ} (hδ : 0 < δ)
    (hδρ : δ ≤ ρ) (hδq : δ ≤ q) (hC : 0 ≤ C) (A : Finset ℝ) (hA : A.Nonempty)
    (hAF : RealFiniteFrostman δ C σ A)
    (hgap : ∀ s ∈ LargeDenominatorRatios q A, 2 * ρ / q < dist t s)
    {m : ℕ} (cc : Fin m → ℝ)
    (hcov : Covers ρ ((fun p : ℝ × ℝ => p.1 + t * p.2) ''
      (↑(A ×ˢ A) : Set (ℝ × ℝ))) cc) :
    1 ≤ (m : ℝ) * C ^ 2 * (ρ * q) ^ σ := by
  classical
  have hρ : 0 < ρ := hδ.trans_le hδρ
  have hq : 0 < q := hδ.trans_le hδq
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hlocal (s : ℝ) (hs : δ ≤ s) (z : ℝ) :
      ((Finset.univ.filter (fun x : A => |(x : ℝ) - z| ≤ s)).card : ℝ) ≤
        C * s ^ σ * (A.card : ℝ) := by
    rw [finset_subtype_filter_card A (fun x : ℝ => |x - z| ≤ s)]
    simpa only [Real.dist_eq] using hAF z s hs
  have hgap' (i i' j j' : A) (hjj : q ≤ |(j : ℝ) - j'|) :
      2 * ρ / q < |t - ((i : ℝ) - i') / ((j' : ℝ) - j)| := by
    have hratio : ((i : ℝ) - i') / ((j' : ℝ) - j) ∈ LargeDenominatorRatios q A :=
      ⟨i, i.property, i', i'.property, j', j'.property, j, j.property,
        by simpa only [abs_sub_comm] using hjj, rfl⟩
    simpa only [Real.dist_eq] using hgap _ hratio
  have hcov' : Covers ρ (Set.range (fun p : A × A => (p.1 : ℝ) + t * (p.2 : ℝ))) cc := by
    rintro z ⟨p, rfl⟩
    exact hcov ⟨((p.1 : ℝ), (p.2 : ℝ)), Finset.mem_product.mpr ⟨p.1.property, p.2.property⟩, rfl⟩
  have hc := ratio_gap_cover_bound (fun x : A => (x : ℝ)) (fun x : A => (x : ℝ))
    hρ.le hq (by positivity : 0 ≤ C * ρ ^ σ * (A.card : ℝ))
    (by positivity : 0 ≤ C * q ^ σ * (A.card : ℝ))
    (hlocal ρ hδρ) (hlocal q hδq) hgap' m cc hcov'
  simp only [Fintype.card_coe] at hc
  apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (A.card : ℝ) ^ 2)).mp
  calc 1 * (A.card : ℝ) ^ 2 = (A.card : ℝ) * (A.card : ℝ) := by ring
    _ ≤ (m : ℝ) * ((C * ρ ^ σ * (A.card : ℝ)) * (C * q ^ σ * (A.card : ℝ))) := hc
    _ = ((m : ℝ) * C ^ 2 * (ρ * q) ^ σ) * (A.card : ℝ) ^ 2 := by
      rw [Real.mul_rpow hρ.le hq.le]
      ring

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.localized_half_escape_sum_count, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/LocalizedRatioExpansion.lean:14-80, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- Localizing the numerator projection removes the small-denominator loss.
An escaping ratio forces growth in a fixed additive expression in products. -/
theorem localized_half_escape_sum_count {δ q C σ r e : ℝ}
    (hδ : 0 < δ) (hδq : δ ≤ q) (hC : 0 ≤ C)
    (A : Finset ℝ) (hAne : A.Nonempty)
    (hA : ∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1) (hAF : RealFiniteFrostman δ C σ A)
    (hr : r ∈ LargeDenominatorRatios q A) (hrI : r ∈ Set.Icc (0 : ℝ) 1)
    (he : e = 0 ∨ e = 1)
    (hgap : ∀ s ∈ LargeDenominatorRatios q A, 8 * δ / (q * q) < dist ((r + e) / 2) s)
    {m : ℕ} (cc : Fin m → ℝ)
    (hcov : Covers δ (↑(A + fourProductDifference A) : Set ℝ) cc) :
    1 ≤ C ^ 3 * (128 * δ * q) ^ σ * (m : ℝ) := by
  classical
  have hq : 0 < q := hδ.trans_le hδq
  obtain ⟨c, hc, d, hd, hden, T, hTS, hTbound, hTmem⟩ :=
    half_ratio_numerator hq A hA hr hrI he
  have hD : 0 < |c - d| := hq.trans_le hden
  have hne : c - d ≠ 0 := abs_pos.mp hD
  have hD1 : |c - d| ≤ 1 := abs_le.mpr ⟨by linarith [(hA c hc).1, (hA d hd).2],
    by linarith [(hA c hc).2, (hA d hd).1]⟩
  have hcovT : Covers δ (↑(A + T) : Set ℝ) cc := by
    apply hcov.mono_set
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    exact Finset.add_mem_add ha (hTS hb)
  obtain ⟨n, centers, hcover, hn⟩ := local_cover_of_sum_cover A T hδ
    (by linarith : δ ≤ 4 * |c - d|) hC hAne hAF
    (z := 0) (fun x hx => by simpa only [dist_zero_right, Real.norm_eq_abs] using hTbound x hx)
    cc hcovT
  let ρ := 4 * δ / |c - d|
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hδρ : δ ≤ ρ := by
    apply (le_div_iff₀ hD).mpr
    nlinarith
  have hcovP : Covers ρ ((fun p : ℝ × ℝ => p.1 + ((r + e) / 2) * p.2) ''
      (↑(A ×ˢ A) : Set (ℝ × ℝ))) (fun j => centers j / (2 * (c - d))) := by
    rintro x ⟨p, hp, rfl⟩
    have hp' := Finset.mem_product.mp hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover (hTmem p.1 hp'.1 p.2 hp'.2))
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    change dist (p.1 + ((r + e) / 2) * p.2) (centers j / (2 * (c - d))) ≤ ρ
    have hid : p.1 + ((r + e) / 2) * p.2 - centers j / (2 * (c - d)) =
        (2 * (c - d) * (p.1 + ((r + e) / 2) * p.2) - centers j) / (2 * (c - d)) := by
      field_simp
    rw [Real.dist_eq, hid, abs_div]
    have hj' : |2 * (c - d) * (p.1 + ((r + e) / 2) * p.2) - centers j| ≤ 4 * δ := by
      simpa only [Metric.mem_closedBall, Real.dist_eq] using hj
    have hD2 : |c - d| ≤ |2 * (c - d)| := by rw [abs_mul]; norm_num; linarith
    exact (div_le_div_of_nonneg_right hj' (abs_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hD hD2)
  have hthreshold : 2 * ρ / q ≤ 8 * δ / (q * q) := by
    have hh := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * δ) hq hden
    calc 2 * ρ / q ≤ 2 * (4 * δ / q) / q :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) hq.le
      _ = _ := by ring
  have hg := ratio_gap_frostman_count hδ hδρ hδq hC A hAne hAF
    (fun s hs => hthreshold.trans_lt (hgap s hs)) _ hcovP
  calc
    1 ≤ (n : ℝ) * C ^ 2 * (ρ * q) ^ σ := hg
    _ ≤ (C * (8 * (4 * |c - d|)) ^ σ * (m : ℝ)) * C ^ 2 * (ρ * q) ^ σ := by
      gcongr
    _ = C ^ 3 * (128 * δ * q) ^ σ * (m : ℝ) := by
      have hid : (8 * (4 * |c - d|)) * (ρ * q) = 128 * δ * q := by dsimp [ρ]; field_simp; ring
      calc
        (C * (8 * (4 * |c - d|)) ^ σ * (m : ℝ)) * C ^ 2 * (ρ * q) ^ σ =
            C ^ 3 * ((8 * (4 * |c - d|)) ^ σ * (ρ * q) ^ σ) * (m : ℝ) := by ring
        _ = _ := by rw [← Real.mul_rpow (by positivity) (by positivity), hid]

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.ring_cover_dichotomy, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RingCoverDichotomy.lean:22-74, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- Either density of ratios or an escaping bounded ratio gives a lower bound
for a cover of one fixed expression formed from sums and products of `A`. -/
theorem ring_cover_dichotomy (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ δ q C σ : ℝ,
      0 < δ → δ ≤ q → q ≤ 1 → 16 * δ / (q * q) ≤ ρ₀ →
      1 ≤ C → 1 / 2 ≤ σ →
      ∀ A : Finset ℝ, A.Nonempty → (∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1) →
        RealFiniteFrostman δ C σ A →
        (∃ c ∈ A, ∃ d ∈ A, q ≤ |c - d|) →
        ∀ (m : ℕ) (cc : Fin m → ℝ),
          Covers δ (↑(A + fourProductDifference A) : Set ℝ) cc →
          (16 * δ / (q * q)) ^ (ε - 1) ≤ (max (C * C) 40) ^ 2 * (m : ℝ) ∨
            1 ≤ C ^ 3 * (128 * δ * q) ^ σ * (m : ℝ) := by
  classical
  obtain ⟨ρ₀, hρ₀, hcore⟩ := dense_slope_projection_count ε hε
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro δ q C σ hδ hδq hq1 hsmall hC hσ A hAne hA hAF hpair m cc hcov
  have hq : 0 < q := hδ.trans_le hδq
  have hq2 : q * q ≤ 1 := by nlinarith
  have hδρ : δ ≤ 16 * δ / (q * q) := by
    apply (le_div_iff₀ (mul_pos hq hq)).mpr
    nlinarith
  rcases bounded_large_ratio_dichotomy (h := 8 * δ / (q * q)) hq A hpair with hdense | hescape
  · left
    have hdense' : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ LargeDenominatorRatios q A,
        t ∈ Set.Icc (0 : ℝ) 1 ∧ dist t x ≤ 16 * δ / (q * q) := by
      intro x hx
      obtain ⟨t, ht, htI, htx⟩ := hdense x hx
      refine ⟨t, ht, htI, ?_⟩
      convert htx using 1 <;> ring
    have hAF' : RealFiniteFrostman (16 * δ / (q * q)) C σ A :=
      fun x ρ hρ => hAF x ρ (hδρ.trans hρ)
    obtain ⟨t, ht, htI, hprojection⟩ := hcore (16 * δ / (q * q)) C C σ σ
      (by positivity) hsmall hC hC (by linarith) A A hAne hAne hAF' hAF'
      (LargeDenominatorRatios q A) hdense'
    obtain ⟨a, ha⟩ := hAne
    have hS := Covers.of_real_sum_left ha hcov
    have hzero : (0 : ℝ) ∈ A * A - A * A := by
      simpa only [sub_self, zero_mul] using product_difference_mem ha ha ha
    have hsub : (A * A - A * A) + (A * A - A * A) ⊆ fourProductDifference A := by
      intro x hx
      have hh := Finset.add_mem_add hx (Finset.add_mem_add hzero hzero)
      simpa only [fourProductDifference, add_zero, zero_add] using hh
    obtain ⟨centers, hcenters⟩ := Covers.ratio_projection hδ.le hq ht (hS.mono_set hsub)
    have hscale : δ / q ≤ 16 * δ / (q * q) := by
      have h1 : δ / q * (q * q) = δ * q := by field_simp
      apply (le_div_iff₀ (mul_pos hq hq)).mpr
      rw [h1]
      nlinarith
    exact hprojection m centers (hcenters.mono_radius hscale)
  · obtain ⟨r, hr, hrI, e, he, hgap⟩ := hescape
    exact Or.inr (localized_half_escape_sum_count hδ hδq (by linarith) A hAne hA hAF
      hr hrI he hgap cc hcov)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.ring_ratio_scale, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RingNumerics.lean:10-15, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem ring_ratio_scale {δ κ : ℝ} (hδ : 0 < δ) :
    16 * δ / (δ ^ (100 * κ) * δ ^ (100 * κ)) = 16 * δ ^ (1 - 200 * κ) := by
  rw [← Real.rpow_add hδ, Real.rpow_sub hδ, Real.rpow_one]
  congr 2
  congr 1
  ring

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.ring_dense_power_gain, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RingNumerics.lean:71-120, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- The dense-ratio branch gives a strict exponent gain, uniformly in
`σ ≤ 1 - 10000κ`. -/
theorem ring_dense_power_gain {δ κ σ C N : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 10000) (hσmax : σ ≤ 1 - 10000 * κ)
    (hC : 0 ≤ C) (hCb : C ≤ δ ^ (-κ)) (hN : 0 ≤ N)
    (hsmall : 128 * δ ^ κ ≤ 1)
    (hcount : (16 * δ / (δ ^ (100 * κ) * δ ^ (100 * κ))) ^ (2500 * κ - 1) ≤
      (max (C * C) 40) ^ 2 * N) :
    δ ^ (-σ - 10 * κ) ≤ N := by
  let a := (1 - 200 * κ) * (2500 * κ - 1) + 4 * κ
  have hforty : 40 ≤ δ ^ (-2 * κ) := by
    have hp : δ ^ (2 * κ) ≤ δ ^ κ :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
    rw [show (-2 : ℝ) * κ = -(2 * κ) by ring, Real.rpow_neg hδ.le, inv_eq_one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hδ _)).mpr
    have := Real.rpow_pos_of_pos hδ κ
    nlinarith
  have hCC : C * C ≤ δ ^ (-2 * κ) := by
    calc C * C ≤ δ ^ (-κ) * δ ^ (-κ) := mul_le_mul hCb hCb hC (by positivity)
      _ = _ := by rw [← Real.rpow_add hδ]; congr 1; ring
  have hcoeff : (max (C * C) 40) ^ 2 ≤ δ ^ (-4 * κ) := by
    calc (max (C * C) 40) ^ 2 ≤ (δ ^ (-2 * κ)) ^ 2 := by gcongr; exact max_le hCC hforty
      _ = _ := by rw [pow_two, ← Real.rpow_add hδ]; congr 1; ring
  have h16 : (1 / 16 : ℝ) ≤ 16 ^ (2500 * κ - 1) := by
    calc (1 / 16 : ℝ) = 16 ^ (-1 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlower : δ ^ ((1 - 200 * κ) * (2500 * κ - 1)) / 16 ≤
      (16 * δ / (δ ^ (100 * κ) * δ ^ (100 * κ))) ^ (2500 * κ - 1) := by
    rw [ring_ratio_scale hδ, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hδ.le]
    nlinarith [mul_le_mul_of_nonneg_right h16
      (Real.rpow_nonneg hδ.le ((1 - 200 * κ) * (2500 * κ - 1)))]
  have hcount' : δ ^ a ≤ 16 * N := by
    have hh := hlower.trans (hcount.trans (mul_le_mul_of_nonneg_right hcoeff hN))
    have hm := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hδ.le (4 * κ))
    have hid : δ ^ (-4 * κ) * δ ^ (4 * κ) = 1 := by rw [← Real.rpow_add hδ]; simp
    have hid' : δ ^ ((1 - 200 * κ) * (2500 * κ - 1)) * δ ^ (4 * κ) = δ ^ a := by
      rw [← Real.rpow_add hδ]
    nlinarith [hm]
  have hpower : δ ^ (-σ - 10 * κ - a) ≤ δ ^ κ :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by dsimp [a]; nlinarith [sq_nonneg κ])
  have hc : 16 * δ ^ (-σ - 10 * κ - a) ≤ 1 := by
    have := Real.rpow_pos_of_pos hδ κ
    nlinarith
  have hlow : 16 * δ ^ (-σ - 10 * κ) ≤ δ ^ a := by
    calc
      16 * δ ^ (-σ - 10 * κ) = (16 * δ ^ (-σ - 10 * κ - a)) * δ ^ a := by
        rw [mul_assoc, ← Real.rpow_add hδ]; congr 1; ring
      _ ≤ 1 * δ ^ a := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hδ.le a)
      _ = _ := one_mul _
  linarith

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.ring_scale_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RingNumerics.lean:17-34, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- Parameter bounds for the truncated ratio family. -/
theorem ring_scale_budget {δ κ σ C : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 10000) (hσ : 1 / 2 ≤ σ)
    (hC : C ≤ δ ^ (-κ)) (hsmall : 128 * δ ^ κ ≤ 1) :
    δ ≤ δ ^ (100 * κ) ∧ δ ^ (100 * κ) ≤ 1 ∧
      C * (δ ^ (100 * κ)) ^ σ < 1 := by
  refine ⟨?_, Real.rpow_le_one hδ.le hδ1 (by positivity), ?_⟩
  · simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : 100 * κ ≤ 1)
  · have hp : δ ^ (100 * κ * σ - κ) ≤ δ ^ κ :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by nlinarith)
    calc
      C * (δ ^ (100 * κ)) ^ σ ≤ δ ^ (-κ) * (δ ^ (100 * κ)) ^ σ :=
        mul_le_mul_of_nonneg_right hC (by positivity)
      _ = δ ^ (100 * κ * σ - κ) := by
        rw [← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]; congr 1; ring
      _ ≤ δ ^ κ := hp
      _ < 1 := by have := Real.rpow_pos_of_pos hδ κ; nlinarith

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.ring_sparse_power_gain, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RingNumerics.lean:36-69, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- The escaping-ratio branch gives a strict exponent gain. -/
theorem ring_sparse_power_gain {δ κ σ C N : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ : 0 < κ) (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (hC : 0 ≤ C)
    (hCb : C ≤ δ ^ (-κ)) (hN : 0 ≤ N) (hsmall : 128 * δ ^ κ ≤ 1)
    (hcount : 1 ≤ C ^ 3 * (128 * δ * δ ^ (100 * κ)) ^ σ * N) :
    δ ^ (-σ - 10 * κ) ≤ N := by
  let a := σ + 100 * κ * σ - 3 * κ
  have hC3 : C ^ 3 ≤ δ ^ (-3 * κ) := by
    calc C ^ 3 ≤ (δ ^ (-κ)) ^ 3 := by gcongr
      _ = δ ^ (-3 * κ) := by rw [← Real.rpow_mul_natCast hδ.le]; congr 1; norm_num; ring
  have h128 : (128 : ℝ) ^ σ ≤ 128 := by
    calc (128 : ℝ) ^ σ ≤ 128 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ1
      _ = _ := Real.rpow_one _
  have hcoeff : C ^ 3 * (128 * δ * δ ^ (100 * κ)) ^ σ ≤ 128 * δ ^ a := by
    calc
      C ^ 3 * (128 * δ * δ ^ (100 * κ)) ^ σ ≤
          δ ^ (-3 * κ) * (128 * δ * δ ^ (100 * κ)) ^ σ := by gcongr
      _ = (128 : ℝ) ^ σ * δ ^ a := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) hδ.le, ← Real.rpow_mul hδ.le]
        calc
          δ ^ (-3 * κ) * (128 ^ σ * δ ^ σ * δ ^ (100 * κ * σ)) =
              128 ^ σ * ((δ ^ (-3 * κ) * δ ^ σ) * δ ^ (100 * κ * σ)) := by ring
          _ = _ := by rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 2; dsimp [a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h128 (Real.rpow_nonneg hδ.le a)
  have hlow : (128 * δ ^ a) * δ ^ (-σ - 10 * κ) ≤ 1 := by
    calc
      (128 * δ ^ a) * δ ^ (-σ - 10 * κ) = 128 * δ ^ (100 * κ * σ - 13 * κ) := by
        rw [mul_assoc, ← Real.rpow_add hδ]; congr 1; dsimp [a]; ring
      _ ≤ 128 * δ ^ κ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by nlinarith)) (by norm_num)
      _ ≤ 1 := hsmall
  have hupper := hcount.trans (mul_le_mul_of_nonneg_right hcoeff hN)
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 128 * δ ^ a)).mp (hlow.trans hupper)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.discretized_ring_growth, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/DiscretizedRingGrowth.lean:14-53, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- A fixed expression consisting of `A` plus four differences of products
has a power gain over a nonconcentrated one-dimensional set. This statement
concerns the full expression, not just the two sets `A + A` and `A * A`. -/
theorem discretized_ring_growth (ε : ℝ) (hε : 0 < ε) :
    ∃ η gain δ₀ : ℝ, 0 < η ∧ 0 < gain ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ σ C : ℝ, 0 < δ → δ ≤ δ₀ → 1 / 2 ≤ σ → σ ≤ 1 - ε →
        1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A : Finset ℝ, A.Nonempty → (∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1) →
          RealFiniteFrostman δ C σ A →
          CoverLower δ (↑(A + fourProductDifference A) : Set ℝ) (δ ^ (-σ - gain)) := by
  classical
  let κ := min ε 1 / 10000
  have hκ : 0 < κ := by dsimp [κ]; exact div_pos (lt_min hε (by norm_num)) (by norm_num)
  have hκ1 : κ ≤ 1 / 10000 := by dsimp [κ]; linarith [min_le_right ε (1 : ℝ)]
  obtain ⟨ρ₀, hρ₀, hcore⟩ := ring_cover_dichotomy (2500 * κ) (by positivity)
  obtain ⟨d₁, hd₁, hd₁1, hcut⟩ := exists_monomial_bound 128 (a := κ) (b := 0) hκ
  obtain ⟨d₂, hd₂, hd₂1, hscale⟩ := exists_monomial_bound (16 / ρ₀)
    (a := 1 - 200 * κ) (b := 0) (by linarith)
  refine ⟨κ, 10 * κ, min d₁ d₂, hκ, by positivity, lt_min hd₁ hd₂,
    (min_le_left _ _).trans hd₁1, ?_⟩
  intro δ σ C hδ hδs hσ hσmax hC hCb A hAne hA hAF m cc hcov
  have hδ1 : δ ≤ 1 := (hδs.trans (min_le_left _ _)).trans hd₁1
  have hsmall : 128 * δ ^ κ ≤ 1 := by
    simpa only [Real.rpow_zero] using hcut δ hδ (hδs.trans (min_le_left _ _))
  have hb := ring_scale_budget hδ hδ1 hκ hκ1 hσ hCb hsmall
  have hσmax' : σ ≤ 1 - 10000 * κ := by dsimp [κ]; linarith [min_le_left ε (1 : ℝ)]
  have hscaled : 16 * δ / (δ ^ (100 * κ) * δ ^ (100 * κ)) ≤ ρ₀ := by
    rw [ring_ratio_scale hδ]
    have hh := hscale δ hδ (hδs.trans (min_le_right _ _))
    rw [Real.rpow_zero] at hh
    have hh' : (16 * δ ^ (1 - 200 * κ)) / ρ₀ ≤ 1 := by convert hh using 1 <;> ring
    have := (div_le_iff₀ hρ₀).mp hh'
    simpa only [one_mul] using this
  have hpair := hAF.exists_separated_pair hAne hb.1 hb.2.2
  rcases hcore δ (δ ^ (100 * κ)) C σ hδ hb.1 hb.2.1 hscaled hC hσ A hAne hA hAF
      hpair m cc hcov with hdense | hsparse
  · exact ring_dense_power_gain hδ hδ1 hκ hκ1 hσmax' (by linarith) hCb
      (Nat.cast_nonneg _) hsmall hdense
  · exact ring_sparse_power_gain hδ hδ1 hκ hσ (by linarith : σ ≤ 1) (by linarith) hCb
      (Nat.cast_nonneg _) hsmall hsparse

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.ClosedFinitePowerFrostman, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PowerFrostman.lean:14-17, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

/-- Finite normalized Frostman counting at an arbitrary positive exponent. -/
def ClosedFinitePowerFrostman (δ C s : ℝ) (S : Finset Plane) : Prop :=
  ∀ (x : Plane) (r : ℝ), δ ≤ r →
    ((S.filter (fun y => dist y x ≤ r)).card : ℝ) ≤ C * r ^ s * (S.card : ℝ)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.cartesian_power_frostman, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/CartesianPowerFrostman.lean:13-56, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- Cartesian Frostman exponents add, with arbitrary smaller target exponent. -/
theorem cartesian_power_frostman {δ C D σ τ s : ℝ} {A B : Finset ℝ}
    (hδ : 0 < δ) (hC : 1 ≤ C) (hD : 1 ≤ D) (hs0 : 0 ≤ s) (hs : s ≤ σ + τ)
    (hA : RealFiniteFrostman δ C σ A) (hB : RealFiniteFrostman δ D τ B) :
    ClosedFinitePowerFrostman δ (C * D) s ((A ×ˢ B).image cartesianPoint) := by
  classical
  let F := (A ×ˢ B).image cartesianPoint
  have hFc : F.card = A.card * B.card := by
    rw [Finset.card_image_of_injective _ cartesianPoint_injective, Finset.card_product]
  intro x r hr
  have hrp : 0 < r := hδ.trans_le hr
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
    have hpow : r ^ (σ + τ) ≤ r ^ s := Real.rpow_le_rpow_of_exponent_ge hrp hr1 hs
    calc ((F.filter (fun y => dist y x ≤ r)).card : ℝ) ≤
        (SA.card : ℝ) * (SB.card : ℝ) := hc
      _ ≤ (C * r ^ σ * (A.card : ℝ)) * (D * r ^ τ * (B.card : ℝ)) :=
        mul_le_mul (hA (x 0) r hr) (hB (x 1) r hr) (Nat.cast_nonneg _) (by positivity)
      _ = (C * D) * r ^ (σ + τ) * (F.card : ℝ) := by
        rw [hFc, Nat.cast_mul, Real.rpow_add hrp]
        ring
      _ ≤ (C * D) * r ^ s * (F.card : ℝ) := by gcongr
  · have hCD : 1 ≤ C * D := by nlinarith
    have hCr : 1 ≤ C * D * r ^ s := by
      have hh := Real.one_le_rpow (le_of_not_ge hr1) hs0
      nlinarith
    have hc : ((F.filter (fun y => dist y x ≤ r)).card : ℝ) ≤ (F.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le F _
    exact hc.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hCr (Nat.cast_nonneg F.card))

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.ClosedFinitePowerFrostman.truncated_count, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PowerFrostman.lean:19-55, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

theorem ClosedFinitePowerFrostman.truncated_count {δ C s : ℝ} {S : Finset Plane}
    (hF : ClosedFinitePowerFrostman δ C s S) (hC : 1 ≤ C) (hs : 0 ≤ s) (x : Plane)
    (r : ℝ) (hr : 0 < r) :
    ((Finset.univ.filter (fun y : S => truncatedDistance δ x y ≤ r)).card : ℝ) ≤
      C * (S.card : ℝ) * r ^ s := by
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
      exact hcard.trans ((hF x r hδr).trans_eq (by ring))
    · have hcard : (B.card : ℝ) ≤ (S.card : ℝ) := by
        have hc := Finset.card_le_card (Finset.filter_subset (fun y : S => truncatedDistance δ x y ≤ r) Finset.univ)
        simpa only [Finset.card_univ, Fintype.card_coe] using (show (B.card : ℝ) ≤ (Fintype.card S : ℝ) by exact_mod_cast hc)
      have hCr : 1 ≤ C * r ^ s := by
        have hh : 1 ≤ r ^ s := Real.one_le_rpow (le_of_not_gt hr1) hs
        nlinarith
      calc (B.card : ℝ) ≤ (S.card : ℝ) := hcard
        _ ≤ C * (S.card : ℝ) * r ^ s := by nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  · have hB : B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hh := (Finset.mem_filter.mp hy).2
      exact hδr ((le_max_left δ (min 1 (dist x y))).trans hh)
    change (B.card : ℝ) ≤ _
    rw [hB, Finset.card_empty, Nat.cast_zero]
    positivity

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.sum_rpow_neg_mul_le_of_power_count, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PowerCountingEnergy.lean:14-42, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

/-- Snowflaking converts a power counting estimate into the linear
counting estimate used by the geometric-annulus energy lemma. -/
theorem sum_rpow_neg_mul_le_of_power_count {X : Type*} [Fintype X] (f : X → ℝ)
    {C s γ : ℝ} (hC : 0 ≤ C) (hs : 0 < s) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (hf : ∀ x, 0 < f x ∧ f x ≤ 1)
    (hcount : ∀ r : ℝ, 0 < r →
      ((Finset.univ.filter (fun x => f x ≤ r)).card : ℝ) ≤ C * r ^ s) :
    ∑ x, (f x) ^ (-(s * γ)) ≤ C * energyConstant γ := by
  classical
  have htrans : ∀ r : ℝ, 0 < r →
      ((Finset.univ.filter (fun x => (f x) ^ s ≤ r)).card : ℝ) ≤ C * r := by
    intro r hr
    have hsub : Finset.univ.filter (fun x => (f x) ^ s ≤ r) ⊆
        Finset.univ.filter (fun x => f x ≤ r ^ s⁻¹) := by
      intro x hx
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg (hf x).1.le s)
        (Finset.mem_filter.mp hx).2 (inv_nonneg.mpr hs.le)
      have hid : ((f x) ^ s) ^ s⁻¹ = f x := by
        rw [← Real.rpow_mul (hf x).1.le, mul_inv_cancel₀ hs.ne', Real.rpow_one]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hid] at hh⟩
    have hh := (show ((Finset.univ.filter (fun x => (f x) ^ s ≤ r)).card : ℝ) ≤
        ((Finset.univ.filter (fun x => f x ≤ r ^ s⁻¹)).card : ℝ) by exact_mod_cast Finset.card_le_card hsub).trans
      (hcount _ (Real.rpow_pos_of_pos hr _))
    rwa [← Real.rpow_mul hr.le, inv_mul_cancel₀ hs.ne', Real.rpow_one] at hh
  have hh := sum_rpow_neg_le_of_count (fun x => (f x) ^ s) (R := 1) hC (by norm_num) hγ hγ1
    (fun x => ⟨Real.rpow_pos_of_pos (hf x).1 s, Real.rpow_le_one (hf x).1.le (hf x).2 hs.le⟩) htrans
  have heq (x : X) : ((f x) ^ s) ^ (-γ) = (f x) ^ (-(s * γ)) := by
    rw [← Real.rpow_mul (hf x).1.le]; congr 1; ring
  simpa only [heq, one_div, mul_one, energyConstant, div_eq_mul_inv, mul_assoc] using hh

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.ClosedFinitePowerFrostman.truncated_energy, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PowerFrostman.lean:57-66, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

theorem ClosedFinitePowerFrostman.truncated_energy {δ C s γ : ℝ} {S : Finset Plane}
    (hF : ClosedFinitePowerFrostman δ C s S) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C)
    (hs : 0 < s) (hγ : 0 ≤ γ) (hγ1 : γ < 1) (x : Plane) :
    ∑ y : S, (truncatedDistance δ x y) ^ (-(s * γ)) ≤
      C * (S.card : ℝ) * energyConstant γ := by
  exact sum_rpow_neg_mul_le_of_power_count (fun y : S => truncatedDistance δ x y)
    (by positivity) hs hγ hγ1
    (fun y => ⟨hδ.trans_le (truncatedDistance_bounds hδ1 x y).1,
      (truncatedDistance_bounds hδ1 x y).2⟩)
    (hF.truncated_count hC hs.le x)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.sum_indexed_power_projectionEnergy_le, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PowerProjectionMoment.lean:18-60, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

theorem sum_indexed_power_projectionEnergy_le {I : Type*} [Fintype I] {f : I → Plane}
    {δ C D s γ : ℝ} {F : Finset Plane}
    (hF : ClosedFinitePowerFrostman δ C s F) (hf : IndexedFrostman δ D f)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C) (hD : 1 ≤ D) (hs : 0 < s)
    (hunit : ∀ i, ‖f i‖ = 1) (hγ : 0 ≤ γ) (hγ1 : γ < 1) (hprod : s * γ ≤ 1) :
    ∑ i, projectionEnergy F (f i) δ ≤
      8 * C * D * energyConstant γ * δ ^ (s * γ) * (Fintype.card I : ℝ) * (F.card : ℝ) ^ 2 := by
  have heq : ∑ i, projectionEnergy F (f i) δ =
      ∑ x : F, ∑ y : F,
        ((Finset.univ.filter (fun i => |inner ℝ (f i) ((x : Plane) - y)| ≤ 2 * δ)).card : ℝ) := by
    unfold projectionEnergy
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
      apply_ite, Nat.cast_one, Nat.cast_zero]
  rw [heq]
  calc ∑ x : F, ∑ y : F,
        ((Finset.univ.filter (fun i => |inner ℝ (f i) ((x : Plane) - y)| ≤ 2 * δ)).card : ℝ) ≤
        ∑ x : F, ∑ y : F,
          8 * D * δ ^ (s * γ) * (truncatedDistance δ x y) ^ (-(s * γ)) * (Fintype.card I : ℝ) := by
            apply Finset.sum_le_sum
            intro x hx
            apply Finset.sum_le_sum
            intro y hy
            exact hf.direction_collision_power hδ hδ1 hD hunit hprod x y
    _ = ∑ x : F, (8 * D * δ ^ (s * γ) * (Fintype.card I : ℝ)) *
        ∑ y : F, (truncatedDistance δ x y) ^ (-(s * γ)) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          apply Finset.sum_congr rfl
          intro y hy
          ring
    _ ≤ ∑ _x : F, (8 * D * δ ^ (s * γ) * (Fintype.card I : ℝ)) *
        (C * (F.card : ℝ) * energyConstant γ) := by
          apply Finset.sum_le_sum
          intro x hx
          exact mul_le_mul_of_nonneg_left (hF.truncated_energy hδ hδ1 hC hs hγ hγ1 x) (by positivity)
    _ = _ := by simp; ring

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.cartesian_power_projection, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PowerSlopeProjection.lean:16-53, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- A power-counting Cartesian set has a large projection in any
one-dimensional indexed family of slopes. -/
theorem cartesian_power_projection {δ C D E σ τ s γ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C) (hD : 1 ≤ D) (hE : 1 ≤ E)
    (hs : 0 < s) (hsexp : s ≤ σ + τ) (hγ : 0 ≤ γ) (hγ1 : γ < 1) (hprod : s * γ ≤ 1)
    (A B : Finset ℝ) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAF : RealFiniteFrostman δ C σ A) (hBF : RealFiniteFrostman δ D τ B)
    (I : Type) [Fintype I] [Nonempty I] (t : I → ℝ)
    (ht : IndexedRealFrostman δ E t) (htrange : ∀ i, |t i| ≤ 1) :
    ∃ i, ∀ (m : ℕ) (cc : Fin m → ℝ),
      Covers δ ((fun p : ℝ × ℝ => p.1 + t i * p.2) ''
        (↑(A ×ˢ B) : Set (ℝ × ℝ))) cc →
      1 ≤ (64 * C * D * E * energyConstant γ * δ ^ (s * γ)) * (m : ℝ) := by
  classical
  let F := (A ×ˢ B).image cartesianPoint
  have hFne : F.Nonempty := (hA.product hB).image _
  have hF : ClosedFinitePowerFrostman δ (C * D) s F := cartesian_power_frostman hδ hC hD hs.le hsexp hAF hBF
  have hdir := indexedFrostman_unitSlope hδ (by linarith : 0 ≤ E) htrange ht
  have hCD : 1 ≤ C * D := by nlinarith
  have hm := sum_indexed_power_projectionEnergy_le hF hdir hδ hδ1 hCD (by linarith : 1 ≤ 8 * E)
    hs (fun i => unitSlope_norm (t i)) hγ hγ1 hprod
  obtain ⟨i, hi⟩ := fiber_gain_of_moment F (fun _ : I => F) (fun i => unitSlope (t i))
    (by norm_num : (0 : ℝ) < 1) (fun _ => Finset.Subset.rfl)
    ⟨Classical.arbitrary I, hFne⟩ (by simp) hm
  refine ⟨i, ?_⟩
  intro m cc hcov
  have hc := Covers.unitSlope_linear hδ.le hcov
  have hc' : Covers δ ((fun x => inner ℝ (unitSlope (t i)) x) '' (↑F : Set Plane))
      (fun j => ‖cartesianPoint (1, t i)‖⁻¹ * cc j) := by
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    apply hc
    refine ⟨p, hp, ?_⟩
    simp [plane_inner, cartesianPoint]
  have hh := hi m _ hc'
  change (1 : ℝ) ^ 2 ≤
    8 * (C * D) * (8 * E) * energyConstant γ * δ ^ (s * γ) * (m : ℝ) at hh
  convert hh using 1 <;> ring

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.dense_slope_low_projection, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PowerSlopeProjection.lean:55-75, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- Below one half, dense slopes detect a Cartesian projection of
exponent three halves of the one-dimensional exponent. -/
theorem dense_slope_low_projection {δ C σ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (A : Finset ℝ) (hA : A.Nonempty) (hAF : RealFiniteFrostman δ C σ A)
    (T : Set ℝ)
    (hdense : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ T, t ∈ Set.Icc (0 : ℝ) 1 ∧ dist t x ≤ δ) :
    ∃ t ∈ T, t ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ (m : ℕ) (cc : Fin m → ℝ),
      Covers δ ((fun p : ℝ × ℝ => p.1 + t * p.2) ''
        (↑(A ×ˢ A) : Set (ℝ × ℝ))) cc →
      1 ≤ (320 * C ^ 2 * energyConstant (3 / 4) * δ ^ (3 * σ / 2)) * (m : ℝ) := by
  classical
  obtain ⟨N, t, hN, ht, hf⟩ := exists_frostman_slopes_of_dense hδ T hdense
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i, hi⟩ := cartesian_power_projection (s := 2 * σ) (γ := 3 / 4)
    hδ hδ1 hC hC (by norm_num : (1 : ℝ) ≤ 5) (by positivity) (by linarith)
    (by norm_num) (by norm_num) (by linarith) A A hA hA hAF hAF (Fin N) t hf
    (fun i => by rw [abs_of_nonneg (ht i).2.1]; exact (ht i).2.2)
  refine ⟨t i, (ht i).1, (ht i).2, ?_⟩
  intro m cc hc
  convert hi m cc hc using 1 <;> ring_nf

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.low_ring_cover_dichotomy, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/LowRingDichotomy.lean:15-60, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- The bounded ratio alternative, with a low-dimensional dense branch. -/
theorem low_ring_cover_dichotomy {δ q C σ : ℝ}
    (hδ : 0 < δ) (hδq : δ ≤ q) (hq1 : q ≤ 1) (hsmall : 16 * δ / (q * q) ≤ 1)
    (hC : 1 ≤ C) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (A : Finset ℝ) (hAne : A.Nonempty) (hA : ∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1)
    (hAF : RealFiniteFrostman δ C σ A) (hpair : ∃ c ∈ A, ∃ d ∈ A, q ≤ |c - d|)
    (m : ℕ) (cc : Fin m → ℝ) (hcov : Covers δ (↑(A + fourProductDifference A) : Set ℝ) cc) :
    1 ≤ (320 * C ^ 2 * energyConstant (3 / 4) * (16 * δ / (q * q)) ^ (3 * σ / 2)) * (m : ℝ) ∨
      1 ≤ C ^ 3 * (128 * δ * q) ^ σ * (m : ℝ) := by
  classical
  have hq : 0 < q := hδ.trans_le hδq
  have hq2 : q * q ≤ 1 := by nlinarith
  have hδρ : δ ≤ 16 * δ / (q * q) := by
    apply (le_div_iff₀ (mul_pos hq hq)).mpr
    nlinarith
  rcases bounded_large_ratio_dichotomy (h := 8 * δ / (q * q)) hq A hpair with hdense | hescape
  · left
    have hdense' : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ LargeDenominatorRatios q A,
        t ∈ Set.Icc (0 : ℝ) 1 ∧ dist t x ≤ 16 * δ / (q * q) := by
      intro x hx
      obtain ⟨t, ht, htI, htx⟩ := hdense x hx
      refine ⟨t, ht, htI, ?_⟩
      convert htx using 1 <;> ring
    have hAF' : RealFiniteFrostman (16 * δ / (q * q)) C σ A :=
      fun x ρ hρ => hAF x ρ (hδρ.trans hρ)
    obtain ⟨t, ht, htI, hprojection⟩ := dense_slope_low_projection
      (by positivity : 0 < 16 * δ / (q * q)) hsmall hC hσ hσ1 A hAne hAF'
      (LargeDenominatorRatios q A) hdense'
    obtain ⟨a, ha⟩ := hAne
    have hS := Covers.of_real_sum_left ha hcov
    have hzero : (0 : ℝ) ∈ A * A - A * A := by
      simpa only [sub_self, zero_mul] using product_difference_mem ha ha ha
    have hsub : (A * A - A * A) + (A * A - A * A) ⊆ fourProductDifference A := by
      intro x hx
      have hh := Finset.add_mem_add hx (Finset.add_mem_add hzero hzero)
      simpa only [fourProductDifference, add_zero, zero_add] using hh
    obtain ⟨centers, hcenters⟩ := Covers.ratio_projection hδ.le hq ht (hS.mono_set hsub)
    have hscale : δ / q ≤ 16 * δ / (q * q) := by
      have h1 : δ / q * (q * q) = δ * q := by field_simp
      apply (le_div_iff₀ (mul_pos hq hq)).mpr
      rw [h1]
      nlinarith
    exact hprojection m centers (hcenters.mono_radius hscale)
  · obtain ⟨r, hr, hrI, e, he, hgap⟩ := hescape
    exact Or.inr (localized_half_escape_sum_count hδ hδq (by linarith) A hAne hA hAF
      hr hrI he hgap cc hcov)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.energyConstant_pos, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/TruncatedEnergy.lean:68-71, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Classical
open Set Metric
open scoped BigOperators

theorem energyConstant_pos {γ : ℝ} (hγ : γ < 1) : 0 < energyConstant γ := by
  have hq : (1 / 2 : ℝ) ^ (1 - γ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  exact div_pos (by positivity) (sub_pos.mpr hq)

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.low_ring_ratio_scale, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/LowRingNumerics.lean:13-18, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem low_ring_ratio_scale {δ : ℝ} (hδ : 0 < δ) :
    16 * δ / (δ ^ (1 / 1000 : ℝ) * δ ^ (1 / 1000 : ℝ)) = 16 * δ ^ (499 / 500 : ℝ) := by
  rw [← Real.rpow_add hδ]
  calc
    16 * δ / δ ^ (1 / 1000 + 1 / 1000 : ℝ) = 16 * (δ ^ (1 : ℝ) / δ ^ (1 / 500 : ℝ)) := by norm_num; ring
    _ = _ := by rw [← Real.rpow_sub hδ]; norm_num

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.low_ring_power_bounds, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/LowRingNumerics.lean:20-68, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem low_ring_power_bounds {δ C σ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ : 0 < κ) (hσ : 100000 * κ ≤ σ) (hσ1 : σ ≤ 1 / 2)
    (hC : 0 ≤ C) (hCb : C ≤ δ ^ (-κ))
    (hconst : max 128 (5120 * energyConstant (3 / 4)) ≤ δ ^ (-κ)) :
    320 * C ^ 2 * energyConstant (3 / 4) *
        (16 * δ / (δ ^ (1 / 1000 : ℝ) * δ ^ (1 / 1000 : ℝ))) ^ (3 * σ / 2) ≤ δ ^ (σ + 10 * κ) ∧
      C ^ 3 * (128 * δ * δ ^ (1 / 1000 : ℝ)) ^ σ ≤ δ ^ (σ + 10 * κ) := by
  have hσ0 : 0 ≤ σ := by linarith
  have hE : 0 < energyConstant (3 / 4) := energyConstant_pos (by norm_num)
  have h128 : (128 : ℝ) ≤ δ ^ (-κ) := (le_max_left _ _).trans hconst
  have h5120 : 5120 * energyConstant (3 / 4) ≤ δ ^ (-κ) := (le_max_right _ _).trans hconst
  constructor
  · rw [low_ring_ratio_scale hδ, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδ.le _),
      ← Real.rpow_mul hδ.le]
    have h16 : (16 : ℝ) ^ (3 * σ / 2) ≤ 16 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16)
        (show 3 * σ / 2 ≤ 1 by linarith)
    calc
      320 * C ^ 2 * energyConstant (3 / 4) *
          ((16 : ℝ) ^ (3 * σ / 2) * δ ^ ((499 / 500) * (3 * σ / 2))) ≤
          (5120 * energyConstant (3 / 4)) * C ^ 2 * δ ^ ((499 / 500) * (3 * σ / 2)) := by
        have hh := mul_le_mul_of_nonneg_left h16 (show 0 ≤ 320 * C ^ 2 * energyConstant (3 / 4) *
            δ ^ ((499 / 500) * (3 * σ / 2)) by positivity)
        convert hh using 1 <;> ring
      _ ≤ δ ^ (-κ) * (δ ^ (-κ)) ^ 2 * δ ^ ((499 / 500) * (3 * σ / 2)) := by gcongr
      _ = δ ^ ((499 / 500) * (3 * σ / 2) - 3 * κ) := by
        rw [← Real.rpow_mul_natCast hδ.le, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
        congr 1; norm_num; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  · have h128σ : (128 : ℝ) ^ σ ≤ 128 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 128)
        (show σ ≤ 1 by linarith)
    have heq : (128 * δ * δ ^ (1 / 1000 : ℝ)) ^ σ =
        (128 : ℝ) ^ σ * δ ^ ((1001 / 1000) * σ) := by
      have hid : 128 * δ * δ ^ (1 / 1000 : ℝ) = 128 * δ ^ (1001 / 1000 : ℝ) := by
        calc
          128 * δ * δ ^ (1 / 1000 : ℝ) = 128 * (δ ^ (1 : ℝ) * δ ^ (1 / 1000 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = _ := by rw [← Real.rpow_add hδ]; norm_num
      rw [hid, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le]
    rw [heq]
    calc
      C ^ 3 * ((128 : ℝ) ^ σ * δ ^ ((1001 / 1000) * σ)) ≤
          (δ ^ (-κ)) ^ 3 * (δ ^ (-κ) * δ ^ ((1001 / 1000) * σ)) := by
        gcongr
        exact h128σ.trans h128
      _ = δ ^ ((1001 / 1000) * σ - 4 * κ) := by
        rw [← Real.rpow_mul_natCast hδ.le, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
        congr 1; norm_num; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
