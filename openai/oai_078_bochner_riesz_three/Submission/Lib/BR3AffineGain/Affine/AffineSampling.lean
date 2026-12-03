-- Packaged from this workspace: origin/x0093-affine_lib, commit 24b3c6c64b85, Submission/Lib/BR3AffineFurstenberg/AffineSampling.lean.
-- Adapted from this tree, o005 branches x0093/x0114.
import Submission.Lib.BR3AffineGain.Affine.SamplingGeometry
import Submission.Lib.BR3AffineGain.SamplingCore

attribute [local simp]
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_one
  Submission.Lib.BR3AffineGain.Affine.NormalChart.norm_normal
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_one

namespace Submission.Lib.BR3AffineGain.Affine.Sampling

open Submission.Lib.BR3AffineGain.SamplingCore hiding Plane

open Submission.Lib.BR3Incidence

/-- An explicit power reserve absorbs the fixed chart and sampling constants. -/
theorem absorb_chart_constants {ρ s η h : ℝ} (hρ : 0 < ρ)
    (hsmall : 64 * ρ ^ (h - η) ≤ 1) :
    64 * ρ ^ (-s - η) ≤ ρ ^ (-s - h) := by
  calc
    64 * ρ ^ (-s - η) = (64 * ρ ^ (h - η)) * ρ ^ (-s - h) := by
      rw [mul_assoc, ← Real.rpow_add hρ]
      congr 1
      congr 1
      ring
    _ ≤ 1 * ρ ^ (-s - h) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := one_mul _

/-- In the large-fiber regime, a single global sample gives absolute slope
Frostman counts while retaining the original union/fiber ratio. -/
theorem sample_large_affine_fibers {s h : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hh : 0 < h) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ η d M : ℝ, 0 < ρ → ρ < D → 0 ≤ η →
      64 * ρ ^ (h - η) ≤ 1 → ρ ^ (-s) < M →
      ∀ (P : Finset Plane) (T : Plane → Finset Plane), Configuration ρ η s d M P T →
        ∃ W ⊆ P.biUnion T,
          (W.card : ℝ) ≤ (4 * ρ ^ (-s) / M) * (P.biUnion T).card ∧
          (∀ x ∈ P, ρ ^ (-s) / 4 ≤ ((W ∩ T x).card : ℝ)) ∧
          ∀ x ∈ P, ∀ z r : ℝ, ρ ≤ r →
            (((W ∩ T x).filter (fun l => |l 0 - z| ≤ r)).card : ℝ) ≤
              ρ ^ (-s - h) * r ^ s := by
  classical
  obtain ⟨D, hD, hbudget⟩ := exists_sampling_budget hs hh
  refine ⟨min 1 D, lt_min zero_lt_one hD, ?_⟩
  intro ρ η d M hρ hρD hη hsmall hM P T hc
  have hρ1 : ρ ≤ 1 := (hρD.trans_le (min_le_left _ _)).le
  have hMpos : 0 < M := (Real.rpow_pos_of_pos hρ _).trans hM
  let G := P.biUnion T
  let p := ρ ^ (-s) / M
  let H := ρ ^ (-s - h) / 2
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := (div_le_one hMpos).mpr hM.le
  have hpM : p * M = ρ ^ (-s) := by dsimp [p]; field_simp
  have hT : ∀ x ∈ P, T x ⊆ G := fun x hx => Finset.subset_biUnion_of_mem T hx
  have hC : 1 ≤ ρ ^ (-η) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_nonpos.mpr hη)
  have hfactor := absorb_chart_constants (s := s) hρ hsmall
  have h32 : 32 * ρ ^ (-s - η) ≤ H := by dsimp [H]; linarith
  have h4 : (4 : ℝ) ^ s ≤ 4 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hs1
  have hend : ∀ x ∈ P, ∀ u ∈ G, ∀ v ∈ G,
      4 * p * (((T x).filter (fun l => u 0 ≤ l 0 ∧ l 0 ≤ v 0)).card : ℝ) ≤
        H * (max ρ |v 0 - u 0|) ^ s := by
    intro x hx u hu v hv
    let q := max ρ |v 0 - u 0|
    have hq : 0 < q := hρ.trans_le (le_max_left _ _)
    have hcount := slope_interval_count_le hρ hs.le hC (hc.point_bound x hx).1
      (hc.incident x hx) (hc.line_nc x hx) (u 0) (v 0)
    have hid : ρ ^ (-s - η) = ρ ^ (-s) * ρ ^ (-η) := by
      rw [← Real.rpow_add hρ]
      congr 1
    calc
      _ ≤ (4 * p) * (ρ ^ (-η) * (4 * q) ^ s * (2 * M)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hcount.trans (mul_le_mul_of_nonneg_left (hc.card_upper x hx) (by positivity))
      _ = (8 * (4 : ℝ) ^ s * ρ ^ (-s - η)) * q ^ s := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hq.le, hid]
        dsimp [p]
        field_simp
        ring
      _ ≤ (32 * ρ ^ (-s - η)) * q ^ s := by
        gcongr
        linarith
      _ ≤ H * q ^ s := mul_le_mul_of_nonneg_right h32 (by positivity)
  have hP : (P.card : ℝ) ≤ 64 * ρ ^ (-2 : ℝ) := by
    simpa [Real.rpow_neg hρ.le, Real.rpow_ofNat, div_eq_mul_inv] using
      plane_card_le hρ hρ1 P hc.point_bound hc.point_sep
  have hG : (G.card : ℝ) ≤ 4096 * ρ ^ (-4 : ℝ) := by
    simpa [G, Real.rpow_neg hρ.le, Real.rpow_ofNat, div_eq_mul_inv] using
      line_union_card_le hρ hρ1 hc.point_bound hc.point_sep hc.line_bound hc.line_sep
  have hGM : M ≤ (G.card : ℝ) := card_le_biUnion hc.nonempty hc.card_lower
  have hpG : ρ ^ (-s) ≤ p * G.card := by
    rw [← hpM]
    exact mul_le_mul_of_nonneg_left hGM hp
  have hHpow : H * ρ ^ s = ρ ^ (-h) / 2 := by
    dsimp [H]
    have hid : ρ ^ (-s - h) * ρ ^ s = ρ ^ (-h) := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    nlinarith [hid]
  have hb : (P.card : ℝ) * Real.exp (-(p * M) / 4) +
      (P.card : ℝ) * (G.card : ℝ) ^ 2 * Real.exp (-(H * ρ ^ s) / 2) +
        Real.exp (-2 * p * G.card) < 1 := by
    rw [hpM, hHpow]
    have hbase := hbudget ρ hρ (hρD.trans_le (min_le_right _ _))
      P.card G.card (by positivity) (by positivity) hP hG
    have he : Real.exp (-2 * p * G.card) ≤ Real.exp (-2 * ρ ^ (-s)) := by
      exact Real.exp_le_exp.mpr (by linarith)
    have hid : -(ρ ^ (-h) / 2) / 2 = -(ρ ^ (-h)) / 4 := by ring
    rw [hid]
    linarith
  obtain ⟨W, hWG, hsize, hlow, hupp⟩ :=
    exists_interval_sample G P T (fun l => l 0) hρ hs.le (by dsimp [H]; positivity)
      hp hp1 hT hc.card_lower hend hb
  refine ⟨W, hWG, ?_, ?_, ?_⟩
  · convert hsize using 1
    dsimp [p]
    ring
  · simpa only [hpM] using hlow
  · intro x hx z r hr
    have h2 : (2 : ℝ) ^ s ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs1
    calc
      _ ≤ H * (2 * r) ^ s := hupp x hx z r hr
      _ = H * (2 : ℝ) ^ s * r ^ s := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (hρ.trans_le hr).le, mul_assoc]
      _ ≤ H * 2 * r ^ s := by
        have hrp : 0 < r := hρ.trans_le hr
        gcongr
      _ = _ := by dsimp [H]; ring

/-- Global normalization of arbitrary affine fiber masses. The upper ball
counts are absolute, and the global union size retains its factor `1/M`. -/
theorem sample_affine_fibers {s h : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hh : 0 < h) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ η d M : ℝ, 0 < ρ → ρ < D → 0 ≤ η → η ≤ h / 2 → 0 < M →
      ∀ (P : Finset Plane) (T : Plane → Finset Plane), Configuration ρ η s d M P T →
        ∃ W ⊆ P.biUnion T,
          (W.card : ℝ) ≤ (4 * ρ ^ (-s) / M) * (P.biUnion T).card ∧
          (∀ x ∈ P, ρ ^ (η - s) / 8 ≤ ((W ∩ T x).card : ℝ)) ∧
          ∀ x ∈ P, ∀ z r : ℝ, ρ ≤ r →
            (((W ∩ T x).filter (fun l => |l 0 - z| ≤ r)).card : ℝ) ≤
              ρ ^ (-s - h) * r ^ s := by
  classical
  obtain ⟨D₁, hD₁, hlarge⟩ := sample_large_affine_fibers hs hs1 hh
  obtain ⟨D₂, hD₂, hpower⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := h / 2) (C := 64) (by positivity) (by norm_num)
  refine ⟨min 1 (min D₁ D₂), lt_min zero_lt_one (lt_min hD₁ hD₂), ?_⟩
  intro ρ η d M hρ hρD hη hηh hM P T hc
  have hρ1 : ρ ≤ 1 := (hρD.trans_le (min_le_left _ _)).le
  have hρD₁ : ρ < D₁ := hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρD₂ : ρ < D₂ := hρD.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : 64 * ρ ^ (h - η) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith : h / 2 ≤ h - η))
      (by norm_num : (0 : ℝ) ≤ 64)).trans (hpower ρ hρ hρD₂)
  have hpow : ρ ^ (η - s) ≤ ρ ^ (-s) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  by_cases hsmallM : M ≤ ρ ^ (-s)
  · let G := P.biUnion T
    refine ⟨G, Finset.Subset.refl _, ?_, ?_, ?_⟩
    · apply le_mul_of_one_le_left (Nat.cast_nonneg _)
      apply (le_div_iff₀ hM).mpr
      nlinarith [Real.rpow_pos_of_pos hρ (-s)]
    · intro x hx
      have hsub : T x ⊆ G := Finset.subset_biUnion_of_mem T hx
      rw [Finset.inter_eq_right.mpr hsub]
      have hcard := hc.card_lower_line hρ hρ1 hM hx
      nlinarith [Real.rpow_pos_of_pos hρ (η - s)]
    · intro x hx z r hr
      have hrpos : 0 < r := hρ.trans_le hr
      have hsub : T x ⊆ G := Finset.subset_biUnion_of_mem T hx
      rw [Finset.inter_eq_right.mpr hsub]
      have hC : 1 ≤ ρ ^ (-η) := by
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_nonpos.mpr hη)
      have hcount := slope_interval_count_le hρ hs.le hC (hc.point_bound x hx).1
        (hc.incident x hx) (hc.line_nc x hx) (z - r) (z + r)
      have hwidth : max ρ |(z + r) - (z - r)| = 2 * r := by
        rw [show (z + r) - (z - r) = 2 * r by ring, abs_of_pos (by positivity : 0 < 2 * r)]
        exact max_eq_right (by linarith)
      rw [hwidth] at hcount
      have h8 : (8 : ℝ) ^ s ≤ 8 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hs1
      have hid : ρ ^ (-s - η) = ρ ^ (-s) * ρ ^ (-η) := by
        rw [← Real.rpow_add hρ]
        congr 1
      have hfilter : (T x).filter (fun l => |l 0 - z| ≤ r) ⊆
          (T x).filter (fun l => z - r ≤ l 0 ∧ l 0 ≤ z + r) := by
        intro l hl
        obtain ⟨hlT, hlo, hhi⟩ := Finset.mem_filter.mp hl |>.imp_right abs_le.mp
        exact Finset.mem_filter.mpr ⟨hlT, by constructor <;> linarith⟩
      have hfactor := absorb_chart_constants (s := s) hρ hsmall
      calc
        _ ≤ (((T x).filter (fun l => z - r ≤ l 0 ∧ l 0 ≤ z + r)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hfilter
        _ ≤ ρ ^ (-η) * (4 * (2 * r)) ^ s * (T x).card := hcount
        _ ≤ ρ ^ (-η) * (8 * r) ^ s * (2 * ρ ^ (-s)) := by
          rw [show 4 * (2 * r) = 8 * r by ring]
          exact mul_le_mul_of_nonneg_left
            ((hc.card_upper x hx).trans (by linarith)) (by positivity)
        _ = (2 * (8 : ℝ) ^ s * ρ ^ (-s - η)) * r ^ s := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hrpos.le, hid]
          ring
        _ ≤ (16 * ρ ^ (-s - η)) * r ^ s := by gcongr; linarith
        _ ≤ ρ ^ (-s - h) * r ^ s := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith [Real.rpow_pos_of_pos hρ (-s - η)]
  · obtain ⟨W, hWG, hsize, hlow, hupp⟩ :=
      hlarge ρ η d M hρ hρD₁ hη hsmall (lt_of_not_ge hsmallM) P T hc
    refine ⟨W, hWG, hsize, ?_, hupp⟩
    intro x hx
    exact (show ρ ^ (η - s) / 8 ≤ ρ ^ (-s) / 4 by
      nlinarith [Real.rpow_pos_of_pos hρ (-s)]).trans (hlow x hx)

end Submission.Lib.BR3AffineGain.Affine.Sampling
