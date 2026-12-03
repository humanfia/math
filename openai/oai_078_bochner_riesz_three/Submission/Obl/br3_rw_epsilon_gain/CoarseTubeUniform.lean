-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/CoarseTubeUniform.lean.
-- Original source attributions are retained below.
import Submission.Lib.BR3AffineGain.Moments.Coarse
import Submission.Obl.br3_rw_epsilon_gain.CompactStripPacking

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralPointMoments

open Finset
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped Classical

/-- A uniform moment estimate at every coarse resolution. Compact packing
handles the largest scales; fine-fiber spread handles the remaining scales.
The cutoff is independent of the number of scales. -/
theorem coarsened_cell_moment_uniform {A D ν β : ℝ}
    (hA : 1 ≤ A) (hD : 0 < D) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ {α L B : Type*} [DecidableEq α] [DecidableEq L] [DecidableEq B],
      ∀ δ r w C K e : ℝ,
        0 < δ → δ ≤ δ₀ → 0 < r → δ ≤ w → r ≤ w → w ≤ 1 / 2 → w ≤ A * r →
        0 ≤ C → 0 ≤ K → 0 ≤ e → e ≤ w → K * C ≤ δ ^ (-(ν * β / 32)) →
      ∀ (S : Finset α) (fine : α → L) (coarse : L → E2 × E2)
        (point : α → E2) (cell : α → B) (rep : B → E2),
        (S.card : ℝ) ≤ δ ^ (-D) →
        (∀ a ∈ S, ∀ ρ : ℝ, δ ≤ ρ →
          (((S.filter (fun b => fine b = fine a)).filter
            (fun b => dist (point b) (point a) ≤ ρ)).card : ℝ) ≤
              C * ρ ^ β * (S.filter (fun b => fine b = fine a)).card) →
        Balanced S (fun a => (cell a, coarse (fine a))) K →
        (∀ a ∈ S, dist (point a) (rep (cell a)) ≤ e) →
        Set.InjOn rep (↑(S.image cell) : Set B) →
        (∀ b ∈ S.image cell, ‖rep b‖ ≤ 4) →
        (∀ j ∈ S.image (fun a => coarse (fine a)), ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1) →
        (↑(S.image (fun a => coarse (fine a))) : Set (E2 × E2)).Pairwise (StripSep r) →
        (∀ a ∈ S,
          |inner ℝ (point a - (coarse (fine a)).1) (coarse (fine a)).2| < w - e) →
      (∑ j ∈ S.image (fun a => coarse (fine a)),
        (((S.filter (fun a => coarse (fine a) = j)).image cell).card : ℝ) ^ 2) ≤
          δ ^ (-ν) * ((S.image cell).card : ℝ) ^ 2 := by
  obtain ⟨dM, hdM, hdM1, hm⟩ :=
    Submission.Lib.BR3AffineGain.Moments.coarsened_cell_moment_power hA hD hν
  obtain ⟨dW, hdW, hW⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
      (show 0 < ν / 16 by positivity) (show 0 < 1 / (4 * A) by positivity)
  obtain ⟨dN, hdN, hN⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
      (show 0 < ν * β / 32 by positivity) (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨dC, hdC, _, hC⟩ :=
    Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound
      16777216 (show 0 < ν / 2 by positivity)
  let d₀ := min dM (min dW (min dN dC))
  refine ⟨d₀, by dsimp [d₀]; positivity, (min_le_left _ _).trans hdM1, ?_⟩
  intro α L B _ _ _ δ r w C K e hδ hsmall hr hδw hrw hw2 hwA hC0 hK0 he hew hKC
    S fine coarse point cell rep hScard hcount hbal hclose hinj hrep4 hJ hsep hinc
  have hδM : δ ≤ dM := hsmall.trans (min_le_left _ _)
  have hδW : δ ≤ dW := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδN : δ ≤ dN := hsmall.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδC : δ ≤ dC := hsmall.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ1 : δ ≤ 1 := hδM.trans hdM1
  by_cases hlarge : δ ^ (ν / 8) ≤ r
  · have hp : (δ ^ (ν / 8)) ^ (4 : ℕ) = δ ^ (ν / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
      congr 1
      ring
    have hp' : δ ^ (ν / 2) ≤ r ^ (4 : ℕ) := by
      rw [← hp]
      exact pow_le_pow_left₀ (by positivity) hlarge 4
    have hcoef : 16777216 / r ^ (4 : ℕ) ≤ δ ^ (-ν) := by
      calc
        _ ≤ 16777216 / δ ^ (ν / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hp'
        _ = 16777216 * δ ^ (-(ν / 2)) := by rw [Real.rpow_neg hδ.le]; ring
        _ ≤ δ ^ (-(ν / 2)) * δ ^ (-(ν / 2)) :=
          mul_le_mul_of_nonneg_right (hC δ hδ hδC) (by positivity)
        _ = _ := by rw [← Real.rpow_add hδ]; congr 1; ring
    have ht := strip_cell_moment_trivial hr (show r ≤ 1 by linarith)
      (S.image (fun a => coarse (fine a))) hJ hsep (S.image cell)
      (fun j => (S.filter (fun a => coarse (fine a) = j)).image cell)
      (fun _ _ => image_subset_image (filter_subset _ _))
    exact ht.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
  · let R := δ ^ (ν / 16)
    have hR : 0 < R := by dsimp [R]; positivity
    have hR1 : R ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by positivity)
    have hδR : δ ≤ R := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1
        (show ν / 16 ≤ 1 by linarith)
    have hRν : δ ^ (ν / 2) ≤ R :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
    have hRpow : δ ^ (ν / 8) = R ^ (2 : ℕ) := by
      dsimp [R]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
      congr 1
      ring
    have hwidth : w ≤ A * R ^ 2 := by
      apply hwA.trans
      exact mul_le_mul_of_nonneg_left ((lt_of_not_ge hlarge).le.trans_eq hRpow) (by positivity)
    have hcut : R * (4 * A) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (hW δ hδ hδW)
    have h4 : 4 * w ≤ R := by
      have hh := mul_le_mul_of_nonneg_right hcut hR.le
      nlinarith only [hwidth, hh]
    have hfour : (4 : ℝ) ^ β ≤ 4 := Real.rpow_le_self_of_one_le (by norm_num) hβ1
    have hfactor : δ ^ (-(ν * β / 32)) * (4 * R) ^ β =
        (4 : ℝ) ^ β * δ ^ (ν * β / 32) := by
      dsimp [R]
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hδ.le]
      calc
        _ = (4 : ℝ) ^ β * (δ ^ (-(ν * β / 32)) * δ ^ (ν / 16 * β)) := by ring
        _ = _ := by rw [← Real.rpow_add hδ]; congr 2; ring
    have hsmallNC : K * C * (2 * (R + e)) ^ β ≤ 1 / 2 := by
      calc
        _ ≤ δ ^ (-(ν * β / 32)) * (4 * R) ^ β := mul_le_mul hKC
          (Real.rpow_le_rpow (by positivity) (by linarith only [h4, hew, hR.le]) hβ.le)
          (by positivity) (by positivity)
        _ = (4 : ℝ) ^ β * δ ^ (ν * β / 32) := hfactor
        _ ≤ 4 * (1 / 8 : ℝ) := mul_le_mul hfour (hN δ hδ hδN) (by positivity) (by norm_num)
        _ = 1 / 2 := by norm_num
    exact hm δ r w R C K β e hδ hδM hr hδw hrw hw2 hwA hR hR1 h4 hRν
      hC0 hK0 he hδR S fine coarse point cell rep hScard hcount hbal hclose
      hsmallNC hinj hrep4 hJ hsep hinc

end Submission.Obl.br3_rw_epsilon_gain.GeneralPointMoments
