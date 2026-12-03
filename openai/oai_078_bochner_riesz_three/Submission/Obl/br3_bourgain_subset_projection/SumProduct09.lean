import Submission.Obl.br3_bourgain_subset_projection.SumProduct08

noncomputable section

set_option linter.unusedVariables false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.ClosedFinitePowerFrostman.truncated_energy, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PowerFrostman.lean:57-66, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.sum_indexed_power_projectionEnergy_le, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PowerProjectionMoment.lean:18-60, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.cartesian_power_projection, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PowerSlopeProjection.lean:16-53, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting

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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.dense_slope_low_projection, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PowerSlopeProjection.lean:55-75, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting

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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.low_ring_cover_dichotomy, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/LowRingDichotomy.lean:15-60, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.energyConstant_pos, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/TruncatedEnergy.lean:68-71, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Counting
attribute [local instance] Classical.propDecidable
open Set Metric
open scoped BigOperators

theorem energyConstant_pos {γ : ℝ} (hγ : γ < 1) : 0 < energyConstant γ :=
  Submission.Lib.BR3Incidence.energyConstant_pos hγ

end Submission.Obl.br3_bourgain_subset_projection.Counting

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.low_ring_ratio_scale, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/LowRingNumerics.lean:13-18, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting

theorem low_ring_ratio_scale {δ : ℝ} (hδ : 0 < δ) :
    16 * δ / (δ ^ (1 / 1000 : ℝ) * δ ^ (1 / 1000 : ℝ)) = 16 * δ ^ (499 / 500 : ℝ) := by
  rw [← Real.rpow_add hδ]
  calc
    16 * δ / δ ^ (1 / 1000 + 1 / 1000 : ℝ) = 16 * (δ ^ (1 : ℝ) / δ ^ (1 / 500 : ℝ)) := by norm_num; ring
    _ = _ := by rw [← Real.rpow_sub hδ]; norm_num

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.low_ring_power_bounds, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/LowRingNumerics.lean:20-68, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting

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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.low_discretized_ring_growth, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/LowRingGrowth.lean:16-66, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.general_discretized_ring_growth, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GeneralRingGrowth.lean:15-35, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.nine_scale_power_lower, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductSumNumerics.lean:33-49, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.ninth_power_growth, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductSumNumerics.lean:51-89, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.grid_sum_card_le, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealPlunnecke.lean:13-29, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_plunnecke_cover, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealPlunnecke.lean:31-55, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_plunnecke_nine, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealPlunnecke.lean:57-70, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.four_product_difference_eq, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductSumContainment.lean:12-19, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem four_product_difference_eq (A : Finset ℝ) :
    fourProductDifference A = (4 : ℕ) • (A * A) - (4 : ℕ) • (A * A) := by
  let B := A * A
  change ((B - B) + (B - B)) + ((B - B) + (B - B)) = (4 : ℕ) • B - (4 : ℕ) • B
  calc
    ((B - B) + (B - B)) + ((B - B) + (B - B)) = (4 : ℕ) • (B - B) := by
      rw [show (4 : ℕ) = 2 + 2 by decide, add_nsmul, two_nsmul]
    _ = _ := nsmul_sub B B 4

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.ring_expression_subset_nine_products, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductSumContainment.lean:21-36, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.scaled_error_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductSumNumerics.lean:10-20, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.general_unit_product_sum_growth, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GeneralUnitProductGrowth.lean:18-76, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

