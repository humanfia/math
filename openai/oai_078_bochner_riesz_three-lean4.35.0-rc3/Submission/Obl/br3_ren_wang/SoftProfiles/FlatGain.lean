-- Adapted from this LOT tree, o202/x0750, commite0d6f57c254b5c3f829255b64cef2d898182a32d,
-- Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/FlatGain.lean. Original source attributions are retained below.
import Submission.Obl.br3_ren_wang.SoftProfiles.FlatLower
import Submission.Lib.BR3TwoSided.Basic

/-!
# The actual-count flat alternative

This uses the lower-ball argument adapted in `FlatLower`. The actual prefix
counts appear in both alternatives. In particular a failed Ahlfors gain forces
a fixed fibre excess, even if the excess in the original input was smaller.
-/

namespace Submission.Obl.br3_ren_wang.SoftProfiles.FlatCounts

open Finset
open Submission.Obl.br3_rw_multiscale_of_expansion (Plane cell mesh)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Lib.BR3TwoSided (Configuration Lower FixedGain)

/-- The coefficient form of the assumed two-sided Ahlfors estimate. -/
def AhlforsBound (s d b : ℝ) : Prop :=
  ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Configuration ρ η s d P m T → Lower ρ η d P →
      (∀ x ∈ P, Lower ρ η s (T x)) →
      c * ρ ^ (-b) * m ≤ ((P.biUnion T).card : ℝ)

/-- A strict Ahlfors improvement has the coefficient-one form after a
fixed scale reduction. -/
theorem AhlforsBound.fixedGain {s d b t : ℝ} (H : AhlforsBound s d b)
    (hbt : t < b) : FixedGain s d t := by
  obtain ⟨η, D, c, hη, hD, hc, hbound⟩ := H
  let e := (b - t) / 2
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨D₀, hD₀, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power he
      (show 0 < 1 / c by positivity)
  refine ⟨e, η, min D D₀, he, hη, lt_min hD hD₀, ?_⟩
  intro ρ hρ hρD hρ1 P m T hcfg hLP hLT
  have hcoef : ρ ^ e ≤ c := by
    have h := hsmall ρ hρ (hρD.trans_le (min_le_right _ _))
    exact (div_le_one hc).mp (by convert h using 1; ring)
  have hpow : ρ ^ (-(t + e)) ≤ c * ρ ^ (-b) := by
    calc
      _ = ρ ^ e * ρ ^ (-b) := by
        rw [← Real.rpow_add hρ]
        congr 1
        dsimp [e]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)
  exact (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans
    (hbound ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1 P m T hcfg hLP hLT)

/-- With controlled point prefixes, a failure of the fixed gain forces a
fibre-prefix excess at a fixed tolerance chosen from the Ahlfors estimate.
Every exponent is fixed before the block length `N`. -/
theorem fixedGain_flat_alternative {s d t : ℝ} (H : FixedGain s d t)
    (hs : 0 ≤ s) (hd : 0 ≤ d) :
    ∃ e η ψ : ℝ, 0 < e ∧ 0 < η ∧ 0 < ψ ∧
      ∀ N : ℕ, ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, 2 * mesh N n ≤ ρ →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Configuration ρ η s d P m T →
      (∀ k, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
        (cell P (blockGrid N k) x).card = (cell P (blockGrid N k) y).card) →
      (∀ k, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
        (cell (T x) (blockGrid N k) l).card = (cell (T y) (blockGrid N k) l').card) →
      (∀ k, k ≤ n → ((P.image (blockGrid N k)).card : ℝ) ≤
        ρ ^ (-ψ) * (mesh N k) ^ (-d)) →
      ρ ^ (-(t + e)) * m ≤ ((P.biUnion T).card : ℝ) ∨
        ∃ x ∈ P, ∃ k, k ≤ n ∧
          ρ ^ (-ψ) * (mesh N k) ^ (-s) < (((T x).image (blockGrid N k)).card : ℝ) := by
  classical
  obtain ⟨e, ηA, D₀, he, hηA, hD₀, hbound⟩ := H
  let ψ := ηA / 2
  have hψ : 0 < ψ := by dsimp [ψ]; positivity
  refine ⟨e, ηA / 2, ψ, he, by positivity, hψ, ?_⟩
  intro N
  obtain ⟨DP, hDP, hcostP⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (show 0 < ηA - ψ by dsimp [ψ]; linarith)
      (show 0 < (2 * (2 : ℝ) ^ N) ^ d by positivity)
  obtain ⟨DF, hDF, hcostF⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (show 0 < ηA - ψ by dsimp [ψ]; linarith)
      (show 0 < (2 * (2 : ℝ) ^ N) ^ s by positivity)
  refine ⟨min D₀ (min DP DF), by positivity, ?_⟩
  intro ρ hρ hρD hρ1 n hscale P m T hcfg hregP hregT hprefix
  by_cases hflat : ∀ x ∈ P, ∀ k, k ≤ n →
      (((T x).image (blockGrid N k)).card : ℝ) ≤ ρ ^ (-ψ) * (mesh N k) ^ (-s)
  · left
    apply hbound ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1 P m T
      (hcfg.weaken hρ hρ1.le (by linarith))
    · exact FlatLower.lower_of_prefix_counts hρ hd hscale
        (hcostP ρ hρ (hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _)))) hregP hprefix
    · intro x hx
      exact FlatLower.lower_of_prefix_counts hρ hs hscale
        (hcostF ρ hρ (hρD.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
        (fun k hk l hl l' hl' => hregT k hk x hx x hx l hl l' hl') (hflat x hx)
  · right
    push Not at hflat
    exact hflat

end Submission.Obl.br3_ren_wang.SoftProfiles.FlatCounts
