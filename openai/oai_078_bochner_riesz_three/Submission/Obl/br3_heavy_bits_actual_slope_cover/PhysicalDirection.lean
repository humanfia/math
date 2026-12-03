import Submission.Obl.br3_heavy_bits_actual_slope_cover.FrostmanScale
import Submission.Obl.br3_heavy_bits_actual_slope_cover.Canonical
import Submission.Lib.BR3SpatialTrees

namespace Submission.Obl.br3_heavy_bits_actual_slope_cover

open Submission.Lib.BR3ABCEnergy Submission.Lib.BR3SpatialTrees
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP

/-- The buffered direction selector transports directly to the actual inverse root. -/
theorem rescaled_direction_scale_budget {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ δ h g : ℝ, 0 < δ → δ < 1 → 0 ≤ h → 0 ≤ g → g ≤ 1 →
      ∀ n : ℕ, ∀ q : ℝ, 1 ≤ q → δ = q * (1 / (2 : ℝ) ^ n) →
      q ≤ (1 / (2 : ℝ) ^ n) ^ (-h) →
      ∀ C : Finset ℝ, C.Nonempty → (∀ x ∈ C, x ∈ Set.Icc (0 : ℝ) 1) →
      (∀ z t : ℝ, δ ≤ t → t ≤ 1 →
        ((C.filter (fun y => |y - z| ≤ t)).card : ℝ) ≤ δ ^ (-h) * t ^ g * C.card) →
      ∃ c₀ ∈ C, ∃ P ⊆ Finset.range n,
        (∀ k : ℕ, k ≤ n →
          g * k - Real.log (6 * (1 / (2 : ℝ) ^ n) ^ (-(2 * h))) / Real.log 2 -
            ε * (n + 1) - 1 ≤ ((positivePrefix P k).card : ℝ)) ∧
        ∀ p ∈ P, ∃ y ∈ C,
          η * q / (2 : ℝ) ^ (p + 1) ≤ |y - c₀| ∧ |y - c₀| ≤ q / (2 : ℝ) ^ p := by
  obtain ⟨η₀, hη₀, hsel⟩ := direction_scale_budget hε
  refine ⟨min η₀ 1, lt_min hη₀ zero_lt_one, min_le_right _ _, ?_⟩
  intro δ h g hδ hδ1 hh hg hg1 n q hq hscale hbudget C hC hbox hNC
  let ρ : ℝ := 1 / (2 : ℝ) ^ n
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hρδ : ρ ≤ δ := by
    change δ = q * ρ at hscale
    rw [hscale]
    nlinarith
  have hF : 1 ≤ δ ^ (-h) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1.le (by linarith)
  have hNCfull := frostman_of_unit_bound C hδ hF hg hNC
  have hscaled := frostman_div_image C hρ hq0 hscale.le hNCfull
  have hcoef := frostman_coefficient_budget hρ hρδ hh hq hg1 hbudget
  have hnew := hscaled.weaken hρ hcoef
  have hbox' : ∀ x ∈ C.image (fun y => y / q), x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hy0, hy1⟩ := hbox y hy
    exact ⟨div_nonneg hy0 hq0.le,
      (div_le_iff₀ hq0).mpr (by simpa only [one_mul] using hy1.trans hq)⟩
  obtain ⟨c₀, hc₀, P, hPn, hpref, hpartners⟩ :=
    hsel ρ (2 * h) g hρ (C.image (fun y => y / q)) (hC.image _) hbox'
      (fun z t ht _ => by simpa only [Real.dist_eq] using hnew z t ht) n le_rfl
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc₀
  refine ⟨c, hc, P, hPn, ?_, ?_⟩
  · intro k hk
    have hbound := hpref k hk
    have hc : ((P ∩ Finset.range k).card : ℝ) ≤ (positivePrefix P k).card + 1 := by
      exact_mod_cast range_prefix_card_le_positivePrefix P k
    change g * k - Real.log (6 * ρ ^ (-(2 * h))) / Real.log 2 - ε * (n + 1) - 1 ≤ _
    linarith
  · intro p hp
    obtain ⟨y', hy', hlo, hhi⟩ := hpartners p hp
    obtain ⟨y, hyOriginal, rfl⟩ := Finset.mem_image.mp hy'
    rw [← sub_div, abs_div, abs_of_pos hq0] at hlo hhi
    have hlo' : η₀ * q / (2 : ℝ) ^ (p + 1) < |y - c| := by
      convert (lt_div_iff₀ hq0).mp hlo using 1 <;> ring
    have hhi' : |y - c| < q / (2 : ℝ) ^ p := by
      convert (div_lt_iff₀ hq0).mp hhi using 1 <;> ring
    refine ⟨y, hyOriginal, ?_, hhi'.le⟩
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left η₀ 1) hq0.le) (by positivity)).trans hlo'.le

/-- The new dyadic Frostman coefficient has an explicit linear logarithmic error. -/
theorem log_dyadic_frostman_coefficient (h : ℝ) (n : ℕ) :
    Real.log (6 * (1 / (2 : ℝ) ^ n) ^ (-(2 * h))) / Real.log 2 =
      Real.log 6 / Real.log 2 + 2 * h * n := by
  have hp : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp,
    Real.log_div (by norm_num) (by positivity), Real.log_one, Real.log_pow]
  have hlog : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  ring

/-- A Frostman set has a dense prefix family of actual differences at every small inverse root. -/
theorem physical_direction_preparation (g e : ℝ) (hg : 0 < g) (hg1 : g ≤ 1) (he : 0 < e) :
    ∃ h η : ℝ, 0 < h ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ Q : ℝ, 1 ≤ Q → ∃ D : ℝ, 0 < D ∧
        ∀ δ : ℝ, 0 < δ → δ < min D 1 → ∀ n : ℕ,
          1 ≤ δ * (2 : ℝ) ^ n → δ * (2 : ℝ) ^ n ≤ Q →
          ∀ C : Finset ℝ, C.Nonempty → (∀ x ∈ C, x ∈ Set.Icc (0 : ℝ) 1) →
          (∀ z t : ℝ, δ ≤ t → t ≤ 1 →
            ((C.filter (fun y => |y - z| ≤ t)).card : ℝ) ≤ δ ^ (-h) * t ^ g * C.card) →
          ∃ c₀ ∈ C, ∃ P : Finset ℕ, P.Nonempty ∧ P ⊆ Finset.range n ∧
            (∀ k : ℕ, k ≤ n → g * k - e * n ≤ ((positivePrefix P k).card : ℝ)) ∧
            ∀ p ∈ P, ∃ y ∈ C,
              η * (δ * (2 : ℝ) ^ n) / (2 : ℝ) ^ (p + 1) ≤ |y - c₀| ∧
                |y - c₀| ≤ (δ * (2 : ℝ) ^ n) / (2 : ℝ) ^ p := by
  let e₀ := min e (g / 2)
  have he₀ : 0 < e₀ := by dsimp only [e₀]; positivity
  have he₀e : e₀ ≤ e := min_le_left _ _
  have he₀g : e₀ ≤ g / 2 := min_le_right _ _
  let h := e₀ / 16
  have hh : 0 < h := by dsimp only [h]; positivity
  obtain ⟨η, hη, hη1, hraw⟩ := rescaled_direction_scale_budget hh
  refine ⟨h, η, hh, hη, hη1, ?_⟩
  intro Q hQ
  obtain ⟨N₁, hN₁⟩ := exists_depth_power_budget h hh Q
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * (Real.log 6 / Real.log 2 + h + 1) / e₀)
  let N := max N₁ N₂ + 1
  refine ⟨1 / (2 : ℝ) ^ N, by positivity, ?_⟩
  intro δ hδ hsmall n hroot hQroot C hC hbox hNC
  have hn : N < n := inverse_depth_large hδ n N (hsmall.trans_le (min_le_left _ _)) hroot
  have hn0 : 0 < n := by dsimp only [N] at hn; omega
  have hn₁ : N₁ ≤ n := by dsimp only [N] at hn; omega
  have hn₂ : (N₂ : ℝ) < n := by exact_mod_cast (by dsimp only [N] at hn; omega : N₂ < n)
  have hρpow : (1 / (2 : ℝ) ^ n) ^ (-h) = (2 : ℝ) ^ (h * n) := by
    rw [Real.rpow_neg_eq_inv_rpow]
    simp only [one_div, inv_inv]
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hbudget : δ * (2 : ℝ) ^ n ≤ (1 / (2 : ℝ) ^ n) ^ (-h) := by
    rw [hρpow]
    exact hQroot.trans (hN₁ n hn₁)
  have hscale : δ = (δ * (2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ n) := by field_simp
  obtain ⟨c₀, hc₀, P, hPn, hpref, hpartners⟩ :=
    hraw δ h g hδ (hsmall.trans_le (min_le_right _ _)) hh.le hg.le hg1 n
      (δ * (2 : ℝ) ^ n) hroot hscale hbudget C hC hbox hNC
  have hconst : Real.log 6 / Real.log 2 + h + 1 ≤ e₀ / 4 * n := by
    have hh := (div_lt_iff₀ he₀).mp (hN₂.trans hn₂)
    nlinarith
  have hpref₀ : ∀ k : ℕ, k ≤ n → g * k - e₀ * n ≤ ((positivePrefix P k).card : ℝ) := by
    intro k hk
    have hp := hpref k hk
    rw [log_dyadic_frostman_coefficient] at hp
    dsimp only [h] at hp hconst
    have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  have hP : P.Nonempty := by
    have hp := hpref₀ n le_rfl
    have hpos : 0 < (g - e₀) * (n : ℝ) := mul_pos (by linarith) (Nat.cast_pos.mpr hn0)
    have hc : 0 < (positivePrefix P n).card := by
      have hcR : (0 : ℝ) < (positivePrefix P n).card := by nlinarith
      exact_mod_cast hcR
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hc
    exact ⟨p, (mem_positivePrefix.mp hp).1⟩
  refine ⟨c₀, hc₀, P, hP, hPn, ?_, hpartners⟩
  intro k hk
  have h := hpref₀ k hk
  have herr := mul_le_mul_of_nonneg_right he₀e (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  linarith

end Submission.Obl.br3_heavy_bits_actual_slope_cover
