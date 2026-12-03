-- Packaged from this workspace: origin/x0093-affine_lib, commit 24b3c6c64b85, Submission/Lib/BR3AffineFurstenberg/NormalPreparation.lean.
-- Adapted from this tree, o005 branches x0093/x0114.
import Submission.Lib.BR3AffineGain.Affine.NormalBush

attribute [local simp]
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_one
  Submission.Lib.BR3AffineGain.Affine.NormalChart.norm_normal
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_one

namespace Submission.Lib.BR3AffineGain.Affine.NormalChart

open Submission.Lib.BR3Incidence

/-- A global sample and its separated normal bushes in the exact scale and
counting normalization used by the epsilon-improved bush theorem. -/
structure NormalBushData (ρ κ s M : ℝ) (P : Finset Plane)
    (T : Plane → Finset Plane) where
  sample : Finset Plane
  sample_subset : sample ⊆ P.biUnion T
  sample_card : (sample.card : ℝ) ≤ (4 * ρ ^ (-s) / M) * (P.biUnion T).card
  directions : P → Finset Plane
  represented : ∀ x : P, ∀ e ∈ directions x,
    ∃ l ∈ sample ∩ T x, e = normal (l 0)
  unit : ∀ x : P, ∀ e ∈ directions x, ‖e‖ = 1
  separated : ∀ x : P, ∀ e ∈ directions x, ∀ e' ∈ directions x, e ≠ e' →
    4 * ρ ≤ dist e e'
  mass : ∀ x : P, (4 * ρ) ^ (κ - s) ≤ ((directions x).card : ℝ)
  count : ∀ x : P, ∀ (z : Plane) (r : ℝ), 4 * ρ ≤ r →
    (((directions x).filter (fun e => dist e z ≤ r)).card : ℝ) ≤
      (4 * ρ) ^ (-κ) * (r / (4 * ρ)) ^ s
  point_count : ∀ (z : Plane) (r : ℝ), 4 * ρ ≤ r →
    ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
      (4 * ρ) ^ (-κ) * r * P.card

/-- Global sampling and a finite directional net transfer arbitrary normalized
affine configurations at point dimension one into normalized unit-normal
bushes. The chosen input loss may be any `η ≤ κ/16`. -/
theorem prepare_normal_bush {s κ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hκ : 0 < κ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ η M : ℝ, 0 < ρ → ρ < D →
      0 ≤ η → η ≤ κ / 16 → 0 < M →
      ∀ (P : Finset Plane) (T : Plane → Finset Plane),
        Configuration ρ η s 1 M P T → Nonempty (NormalBushData ρ κ s M P T) := by
  classical
  obtain ⟨D₁, hD₁, hsample⟩ := Sampling.sample_affine_fibers hs hs1
    (show 0 < κ / 8 by positivity)
  let C := 128 * (4 : ℝ) ^ (κ + 1)
  obtain ⟨D₂, hD₂, hpower⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := κ / 2) (C := C) (by positivity) (by dsimp [C]; positivity)
  refine ⟨min 1 (min D₁ D₂), lt_min zero_lt_one (lt_min hD₁ hD₂), ?_⟩
  intro ρ η M hρ hρD hη hηκ hM P T hc
  have hρ1 : ρ ≤ 1 := (hρD.trans_le (min_le_left _ _)).le
  have hρD₁ : ρ < D₁ := hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρD₂ : ρ < D₂ := hρD.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hreserve (B a : ℝ) (hB : 0 ≤ B) (hBC : B ≤ C) (ha : κ / 2 ≤ a) :
      B * ρ ^ a ≤ 1 := by
    exact (mul_le_mul hBC (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 ha)
      (by positivity) (by dsimp [C]; positivity)).trans (hpower ρ hρ hρD₂)
  have hlowReserve : 128 * (4 : ℝ) ^ (κ - s) * ρ ^ (κ - η - κ / 8) ≤ 1 := by
    apply hreserve _ _ (by positivity) _ (by linarith)
    dsimp [C]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by norm_num)
  have hhighReserve : 8 * (4 : ℝ) ^ (κ + s) * ρ ^ (κ - κ / 8) ≤ 1 := by
    apply hreserve _ _ (by positivity) _ (by linarith)
    dsimp [C]
    exact mul_le_mul (by norm_num : (8 : ℝ) ≤ 128)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : κ + s ≤ κ + 1))
      (by positivity) (by norm_num)
  have hpointReserve : (4 : ℝ) ^ κ * ρ ^ (κ - η) ≤ 1 := by
    apply hreserve _ _ (by positivity) _ (by linarith)
    dsimp [C]
    have hpow : (4 : ℝ) ^ κ ≤ (4 : ℝ) ^ (κ + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (κ + 1)]
  obtain ⟨W, hWG, hWsize, hWmass, hWcount⟩ :=
    hsample ρ η 1 M hρ hρD₁ hη (by linarith) hM P T hc
  have hnet (x : P) := exists_absolute_normal_net (T := W ∩ T x) (R := 4 * ρ)
    hρ (by linarith) (by positivity : 0 ≤ ρ ^ (-s - κ / 8))
    (fun l hl => (hc.line_bound x x.property l (Finset.mem_inter.mp hl).2).1)
    (hWcount x x.property)
  choose U hUT hUsep hUmass hUcount using hnet
  let V (x : P) := (U x).image (fun l => normal (l 0))
  have hmass (x : P) : (4 * ρ) ^ (κ - s) ≤ ((V x).card : ℝ) := by
    have h16 : (16 : ℝ) ^ s ≤ 16 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) hs1
    have hcoef : ρ ^ (-s - κ / 8) * (4 * (4 * ρ)) ^ s ≤ 16 * ρ ^ (-κ / 8) := by
      have hid : ρ ^ (-s - κ / 8) * ρ ^ s = ρ ^ (-κ / 8) := by
        rw [← Real.rpow_add hρ]
        congr 1
        ring
      rw [show 4 * (4 * ρ) = 16 * ρ by ring,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) hρ.le]
      calc
        _ = (16 : ℝ) ^ s * (ρ ^ (-s - κ / 8) * ρ ^ s) := by ring
        _ = (16 : ℝ) ^ s * ρ ^ (-κ / 8) := by rw [hid]
        _ ≤ _ := mul_le_mul_of_nonneg_right h16 (by positivity)
    have hcover : ρ ^ (η - s) / 8 ≤ (16 * ρ ^ (-κ / 8)) * (V x).card := by
      exact (hWmass x x.property).trans
        ((hUmass x).trans (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)))
    have hlow : (16 * ρ ^ (-κ / 8)) * (4 * ρ) ^ (κ - s) ≤ ρ ^ (η - s) / 8 := by
      have hid : ρ ^ (-κ / 8) * ρ ^ (κ - s) =
          ρ ^ (κ - η - κ / 8) * ρ ^ (η - s) := by
        rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
        congr 1
        ring
      calc
        _ = 16 * (4 : ℝ) ^ (κ - s) * (ρ ^ (-κ / 8) * ρ ^ (κ - s)) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hρ.le]
          ring
        _ = (128 * (4 : ℝ) ^ (κ - s) * ρ ^ (κ - η - κ / 8)) * (ρ ^ (η - s) / 8) := by
          rw [hid]
          ring
        _ ≤ 1 * (ρ ^ (η - s) / 8) := mul_le_mul_of_nonneg_right hlowReserve (by positivity)
        _ = _ := one_mul _
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < 16 * ρ ^ (-κ / 8))).mp (hlow.trans hcover)
  have hcount (x : P) (z : Plane) (r : ℝ) (hr : 4 * ρ ≤ r) :
      (((V x).filter (fun e => dist e z ≤ r)).card : ℝ) ≤
        (4 * ρ) ^ (-κ) * (r / (4 * ρ)) ^ s := by
    have hrpos : 0 < r := (show 0 < 4 * ρ by positivity).trans_le hr
    have h8 : (8 : ℝ) ^ s ≤ 8 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hs1
    have hcoef : 8 * ρ ^ (-s - κ / 8) ≤ (4 * ρ) ^ (-κ - s) := by
      have hid : ρ ^ (-s - κ / 8) = ρ ^ (κ - κ / 8) * ρ ^ (-κ - s) := by
        rw [← Real.rpow_add hρ]
        congr 1
        ring
      have hf : 8 * ρ ^ (κ - κ / 8) ≤ (4 : ℝ) ^ (-κ - s) := by
        have hpos : 0 < (4 : ℝ) ^ (κ + s) := by positivity
        apply (mul_le_mul_iff_left₀ hpos).mp
        have hcancel : (4 : ℝ) ^ (-κ - s) * (4 : ℝ) ^ (κ + s) = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
          convert Real.rpow_zero 4 using 1
          congr 1
          ring
        rw [hcancel]
        nlinarith [hhighReserve]
      calc
        _ = (8 * ρ ^ (κ - κ / 8)) * ρ ^ (-κ - s) := by rw [hid]; ring
        _ ≤ (4 : ℝ) ^ (-κ - s) * ρ ^ (-κ - s) :=
          mul_le_mul_of_nonneg_right hf (by positivity)
        _ = _ := (Real.mul_rpow (by norm_num) hρ.le).symm
    calc
      _ ≤ ρ ^ (-s - κ / 8) * (8 * r) ^ s := hUcount x z r hr
      _ ≤ (8 * ρ ^ (-s - κ / 8)) * r ^ s := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hrpos.le]
        have := mul_le_mul_of_nonneg_left h8 (Real.rpow_nonneg hρ.le (-s - κ / 8))
        nlinarith [mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hrpos.le s)]
      _ ≤ (4 * ρ) ^ (-κ - s) * r ^ s := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (4 * ρ) ^ (-κ) * (r / (4 * ρ)) ^ s := by
        rw [Real.div_rpow hrpos.le (by positivity : 0 ≤ 4 * ρ),
          Real.rpow_sub (by positivity : 0 < 4 * ρ)]
        ring
  refine ⟨{
    sample := W
    sample_subset := hWG
    sample_card := hWsize
    directions := V
    represented := ?_
    unit := ?_
    separated := ?_
    mass := hmass
    count := hcount
    point_count := ?_ }⟩
  · intro x e he
    obtain ⟨l, hl, heq⟩ := Finset.mem_image.mp he
    exact ⟨l, hUT x hl, heq.symm⟩
  · intro x e he
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
    exact norm_normal _
  · intro x e he e' he' hne
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp he'
    exact hUsep x l hl l' hl' (fun heq => hne (by rw [heq]))
  · intro z r hr
    have hC : 1 ≤ ρ ^ (-η) := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_nonpos.mpr hη)
    have hf : ρ ^ (-η) ≤ (4 * ρ) ^ (-κ) := by
      have hid : ρ ^ (-η) = ρ ^ (κ - η) * ρ ^ (-κ) := by
        rw [← Real.rpow_add hρ]
        congr 1
        ring
      have hfour : ρ ^ (κ - η) ≤ (4 : ℝ) ^ (-κ) := by
        have hpos : 0 < (4 : ℝ) ^ κ := by positivity
        apply (mul_le_mul_iff_left₀ hpos).mp
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), neg_add_cancel, Real.rpow_zero]
        nlinarith [hpointReserve]
      rw [hid, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hρ.le]
      exact mul_le_mul_of_nonneg_right hfour (by positivity)
    have hc' := hc.point_nc.count_le hC (by norm_num : (0 : ℝ) ≤ 1) z r (by linarith)
    simp only [Real.rpow_one] at hc'
    have hrpos : 0 < r := (show 0 < 4 * ρ by positivity).trans_le hr
    exact hc'.trans (by gcongr)

end Submission.Lib.BR3AffineGain.Affine.NormalChart
