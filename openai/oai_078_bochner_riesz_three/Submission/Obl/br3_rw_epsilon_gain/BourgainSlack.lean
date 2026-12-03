-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/BourgainSlack.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.PaddedBourgain
import Submission.Obl.br3_rw_epsilon_gain.PaddingSize
import Submission.Obl.br3_heavy_transverse_projection_grid.FiberCore

namespace Submission.Obl.br3_rw_epsilon_gain.TorusGrid

open Submission.Lib.BR3Incidence
open Submission.Obl.br3_heavy_transverse_projection_grid (constant_mul_rpow_le)

/-- Robust Bourgain projection with two-sided cardinality slack at a fixed
dimension. The original lower threshold is relaxed from `δ^(-t)` to
`δ^(η-t)` without choosing a new dimension after the gain is known. -/
theorem bourgain_cardinality_slack (t k : ℝ)
    (ht : 0 < t) (ht2 : t < 2) (hk : 0 < k) (hkt : k ≤ min 1 t) :
    ∃ e η D : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧
      ∀ (N : ℕ), 0 < N →
      let δ := 1 / (N : ℝ)
      δ < D → ∀ P : Finset (Grid N),
      δ ^ (η - t) ≤ (P.card : ℝ) → (P.card : ℝ) ≤ δ ^ (-t - η) →
      Nonconcentrated δ k (δ ^ (-η)) (cloud P) →
      ∀ S : Finset ℝ, S.Nonempty →
      (∀ a ∈ S, a ∈ Set.Icc (0 : ℝ) 1) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ |a - b|) →
      (∀ z r : ℝ, δ ≤ r → r ≤ 1 →
        ((S.filter (fun a => |a - z| ≤ r)).card : ℝ) ≤
          δ ^ (-η) * r ^ k * S.card) →
      ∃ a ∈ S, ∀ Q : Finset (Grid N), Q ⊆ P →
        δ ^ e * P.card ≤ (Q.card : ℝ) →
        δ ^ (-t / 2 - e) ≤ (projectBins δ a Q).card := by
  classical
  obtain ⟨e, h, D₀, he, hh, hD₀, hecap, hhcap, hproj⟩ :=
    bourgain_with_torus_padding t k ht ht2 hk hkt
  let η := min (e / 8) (h / 8)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηe : η ≤ e / 8 := min_le_left _ _
  have hηh : η ≤ h / 8 := min_le_right _ _
  obtain ⟨D₁, hD₁, hD₁1, hconst⟩ :=
    Submission.Obl.br3_bourgain_subset_projection.Counting.exists_power_bound 24 hη
  refine ⟨e / 2, η, min D₀ D₁, by linarith, hη, lt_min hD₀ hD₁, ?_⟩
  intro N hN
  dsimp only
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let δ : ℝ := 1 / (N : ℝ)
  have hδ : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  intro hδD P hlow hupp hNC S hS hSbox hSsep hSNC
  have hδD₀ : δ < D₀ := hδD.trans_le (min_le_left _ _)
  have hδD₁ : δ < D₁ := hδD.trans_le (min_le_right _ _)
  have hδ1 : δ ≤ 1 := hδD₁.le.trans hD₁1
  have h24 : (24 : ℝ) ≤ δ ^ (-η) := hconst δ hδ hδD₁.le
  have h2 : (2 : ℝ) ≤ δ ^ (-η) := (by norm_num : (2 : ℝ) ≤ 24).trans h24
  have h3 : (3 : ℝ) ≤ δ ^ (-η) := (by norm_num : (3 : ℝ) ≤ 24).trans h24
  have h8 : (8 : ℝ) ≤ δ ^ (-η) := (by norm_num : (8 : ℝ) ≤ 24).trans h24
  obtain ⟨n, hnlow, hnupper, hn⟩ := FinitePadding.exists_power_padding_size
    hδ hδ1 hη.le hη.le hlow hupp
  have hq : 2 * δ ^ e ≤ 1 := by
    simpa only [Real.rpow_zero] using
      (constant_mul_rpow_le (x := 0) hδ hδ1 h2 (by linarith : (0 : ℝ) + η ≤ e))
  have hupper : (n : ℝ) * P.card ≤ δ ^ (-t - h) :=
    hnupper.trans (constant_mul_rpow_le hδ hδ1 h3 (by linarith))
  have hsmall₀ : (n : ℝ) * P.card ≤ δ ^ (e - 2) :=
    hnupper.trans (constant_mul_rpow_le hδ hδ1 h3 (by linarith))
  have hperiod : (N : ℝ) ^ 2 = δ ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hδ.le, Real.rpow_two]
    simp [δ]
  have hsmall : (n : ℝ) * P.card ≤ δ ^ e * (N : ℝ) ^ 2 := by
    rw [hperiod, ← Real.rpow_add hδ]
    simpa only [sub_eq_add_neg] using hsmall₀
  have hCupper : 8 * δ ^ (-η) ≤ δ ^ (-h) :=
    constant_mul_rpow_le hδ hδ1 h8 (by linarith)
  have hSNC' : ∀ z r : ℝ, δ ≤ r → r ≤ 1 →
      ((S.filter (fun a => |a - z| ≤ r)).card : ℝ) ≤
        δ ^ (-h) * r ^ k * S.card := by
    intro z r hr hr1
    refine (hSNC z r hr hr1).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hδ.le.trans hr) _)
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  obtain ⟨a, ha, hlarge⟩ := hproj N hN hδD₀ P n (δ ^ (-η))
    (Real.rpow_nonneg hδ.le _) hq hnlow hupper hsmall hCupper hNC
    S hS hSbox hSsep hSNC'
  refine ⟨a, ha, ?_⟩
  intro Q hQP hQ
  have hdense : 2 * δ ^ e * P.card ≤ (Q.card : ℝ) := by
    have hpow : 2 * δ ^ e ≤ δ ^ (e / 2) :=
      constant_mul_rpow_le hδ hδ1 h2 (by linarith)
    exact (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hQ
  have hbin := hlarge Q hQP hdense
  have hn8 : 8 * (n : ℝ) ≤ 24 * δ ^ (-η) := by linarith
  have hbin' : δ ^ (-t / 2 - e) ≤
      (24 * δ ^ (-η)) * (projectBins δ a Q).card :=
    hbin.trans (mul_le_mul_of_nonneg_right hn8 (Nat.cast_nonneg _))
  have habsorb : (24 * δ ^ (-η)) * δ ^ (-t / 2 - e / 2) ≤
      δ ^ (-t / 2 - e) := by
    calc
      _ = 24 * δ ^ (-t / 2 - e / 2 - η) := by
        rw [mul_assoc, ← Real.rpow_add hδ]
        congr 1
        congr 1
        ring
      _ ≤ _ := constant_mul_rpow_le hδ hδ1 h24 (by linarith)
  exact (mul_le_mul_iff_right₀ (mul_pos (by norm_num : (0 : ℝ) < 24)
    (Real.rpow_pos_of_pos hδ (-η)))).mp (habsorb.trans hbin')

end Submission.Obl.br3_rw_epsilon_gain.TorusGrid
