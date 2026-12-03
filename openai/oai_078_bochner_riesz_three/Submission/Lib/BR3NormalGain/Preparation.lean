/-
Adapted from: here:o144
Own proofs by x0527: NormalPreparation.lean (1e2738e) and NormalGain.lean
(c660bc9). Uses accepted sampling, normal-net, pair-count and line-assignment
lemmas by importing BR3AffineGain; those proofs are not copied here.
-/

import Submission.Lib.BR3Incidence
import Submission.Lib.BR3AffineGain.Affine.NormalBush

namespace Submission.Lib.BR3NormalGain

open Submission.Lib.BR3Incidence
open Submission.Lib.BR3AffineGain.Affine.NormalChart

/-- General-point-dimension normal preparation. Powers are measured at the
original mesh, leaving an explicit factor-four separation reserve. -/
structure GeneralNormalBushData (ρ κ s d M : ℝ) (P : Finset Plane)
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
  mass : ∀ x : P, ρ ^ (κ - s) ≤ ((directions x).card : ℝ)
  count : ∀ x : P, ∀ (z : Plane) (r : ℝ), 4 * ρ ≤ r →
    (((directions x).filter (fun e => dist e z ≤ r)).card : ℝ) ≤
      ρ ^ (-κ) * (r / ρ) ^ s
  point_count : ∀ (z : Plane) (r : ℝ), ρ ≤ r →
    ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-κ) * r ^ d * P.card

/-- The sampling and normal-net construction is uniform in the point
dimension. It preserves the global union/fiber ratio of the actual sample. -/
theorem prepare_general_normal_bush {s κ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hκ : 0 < κ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ η d M : ℝ, 0 < ρ → ρ < D →
      0 ≤ η → η ≤ κ / 64 → 0 ≤ d → 0 < M →
      ∀ (P : Finset Plane) (T : Plane → Finset Plane), Configuration ρ η s d M P T →
        Nonempty (GeneralNormalBushData ρ κ s d M P T) := by
  classical
  obtain ⟨D1, hD1, Hsample⟩ :=
    Submission.Lib.BR3AffineGain.Affine.Sampling.sample_affine_fibers hs hs1
      (show 0 < κ / 32 by positivity)
  obtain ⟨D2, hD2, Hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (show 0 < κ / 2 by positivity) (show (0 : ℝ) < 128 by norm_num)
  refine ⟨min 1 (min D1 D2), lt_min zero_lt_one (lt_min hD1 hD2), ?_⟩
  intro ρ η d M hρ hρD hη hηκ hd hM P T cfg
  have hρ1 : ρ ≤ 1 := (hρD.trans_le (min_le_left _ _)).le
  have hsmall := Hsmall ρ hρ
    (hρD.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hreserve {C t : ℝ} (hC : 0 ≤ C) (hC128 : C ≤ 128) (ht : κ / 2 ≤ t) :
      C * ρ ^ t ≤ 1 := by
    exact (mul_le_mul hC128
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 ht) (by positivity) (by norm_num)).trans hsmall
  obtain ⟨W, hWsub, hWcard, hWmass, hWcount⟩ := Hsample ρ η d M hρ
    (hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hη
    (by linarith) hM P T cfg
  let A : ℝ := ρ ^ (-s - κ / 32)
  have hnet (x : P) := exists_absolute_normal_net (T := W ∩ T x) (R := 4 * ρ)
    hρ (by linarith) (show 0 ≤ A by dsimp [A]; positivity)
    (fun l hl => (cfg.line_bound x x.property l (Finset.mem_inter.mp hl).2).1)
    (hWcount x x.property)
  choose U hUsub hUsep hUmass hUcount using hnet
  let V (x : P) : Finset Plane := (U x).image (fun l => normal (l 0))
  have h16 : (16 : ℝ) ^ s ≤ 16 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) hs1
  have h8 : (8 : ℝ) ^ s ≤ 8 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hs1
  have hA16 : A * (16 * ρ) ^ s ≤ 16 * ρ ^ (-(κ / 32)) := by
    dsimp [A]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) hρ.le]
    have hp : ρ ^ (-s - κ / 32) * ρ ^ s = ρ ^ (-(κ / 32)) := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    calc
      _ = (16 : ℝ) ^ s * (ρ ^ (-s - κ / 32) * ρ ^ s) := by ring
      _ = (16 : ℝ) ^ s * ρ ^ (-(κ / 32)) := by rw [hp]
      _ ≤ _ := mul_le_mul_of_nonneg_right h16 (by positivity)
  have hlower (x : P) : ρ ^ (κ - s) ≤ ((V x).card : ℝ) := by
    have hcoef := hreserve (C := 128) (by norm_num) le_rfl
      (show κ / 2 ≤ κ - η - κ / 32 by linarith)
    have hproduct : ρ ^ (κ - s) * (A * (16 * ρ) ^ s) ≤ ρ ^ (η - s) / 8 := by
      calc
        _ ≤ ρ ^ (κ - s) * (16 * ρ ^ (-(κ / 32))) :=
          mul_le_mul_of_nonneg_left hA16 (by positivity)
        _ = (128 * ρ ^ (κ - η - κ / 32)) * (ρ ^ (η - s) / 8) := by
          have hp : ρ ^ (κ - s) * ρ ^ (-(κ / 32)) =
              ρ ^ (κ - η - κ / 32) * ρ ^ (η - s) := by
            rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
            congr 1
            ring
          calc
            _ = 16 * (ρ ^ (κ - s) * ρ ^ (-(κ / 32))) := by ring
            _ = 16 * (ρ ^ (κ - η - κ / 32) * ρ ^ (η - s)) := by rw [hp]
            _ = _ := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hcoef
    apply (mul_le_mul_iff_right₀ (show 0 < A * (16 * ρ) ^ s by dsimp [A]; positivity)).mp
    have hnetmass := hUmass x
    rw [show 4 * (4 * ρ) = 16 * ρ by ring] at hnetmass
    have hh := hproduct.trans ((hWmass x x.property).trans hnetmass)
    simpa only [mul_comm, V] using hh
  refine ⟨{
    sample := W
    sample_subset := hWsub
    sample_card := hWcard
    directions := V
    represented := ?_
    unit := ?_
    separated := ?_
    mass := hlower
    count := ?_
    point_count := ?_ }⟩
  · intro x e he
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
    exact ⟨l, hUsub x hl, rfl⟩
  · intro x e he
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
    exact norm_normal _
  · intro x e he e' he' hne
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp he'
    exact hUsep x l hl l' hl' (fun h => hne (congrArg (fun l : Plane => normal (l 0)) h))
  · intro x z r hr
    have hr0 : 0 < r := (by positivity : 0 < 4 * ρ).trans_le hr
    have hcoef := hreserve (C := 8) (by norm_num) (by norm_num)
      (show κ / 2 ≤ κ - κ / 32 by linarith)
    calc
      _ ≤ A * (8 * r) ^ s := hUcount x z r hr
      _ ≤ (8 * ρ ^ (-s - κ / 32)) * r ^ s := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hr0.le]
        dsimp [A]
        nlinarith [mul_le_mul_of_nonneg_left h8
          (show 0 ≤ ρ ^ (-s - κ / 32) * r ^ s by positivity)]
      _ = (8 * ρ ^ (κ - κ / 32)) * (ρ ^ (-κ) * (r / ρ) ^ s) := by
        have hratio : (r / ρ) ^ s = r ^ s * ρ ^ (-s) := by
          rw [Real.div_rpow hr0.le hρ.le, Real.rpow_neg hρ.le, div_eq_mul_inv]
        rw [hratio]
        have hp : ρ ^ (κ - κ / 32) * ρ ^ (-κ) * ρ ^ (-s) = ρ ^ (-s - κ / 32) := by
          rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
          congr 1
          ring
        calc
          _ = 8 * ρ ^ (-s - κ / 32) * r ^ s := by ring
          _ = _ := by rw [← hp]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hcoef
  · intro z r hr
    have hr0 : 0 < r := hρ.trans_le hr
    have hconstant : ρ ^ (-η) ≤ ρ ^ (-κ) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
    by_cases hr1 : r ≤ 1
    · exact (cfg.point_nc z r hr hr1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hconstant (by positivity : 0 ≤ r ^ d))
          (Nat.cast_nonneg _))
    · have hC : 1 ≤ ρ ^ (-κ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
      have hrpow : 1 ≤ r ^ d := Real.one_le_rpow (by linarith) hd
      exact (Nat.cast_le.mpr (Finset.card_filter_le P _)).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg P.card)
          (one_le_mul_of_one_le_of_one_le hC hrpow))

end Submission.Lib.BR3NormalGain
