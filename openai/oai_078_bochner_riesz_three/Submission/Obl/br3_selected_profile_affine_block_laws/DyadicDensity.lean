/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DyadicDensity.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/DyadicDensity.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DyadicShapeEndpoints

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Filter Topology Set

theorem dyadic_spacing_tendsto :
    Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  simpa only [one_div, inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1))

/-- The retained standard menus are dense at every positive time.
Both witnesses and their embedding into all finer menus are explicit. -/
theorem exists_dyadic_between {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ q : DyadicTimeIndex, u < dyadicIndexTime q ∧ dyadicIndexTime q < v := by
  obtain ⟨n, hn⟩ := (dyadic_spacing_tendsto.eventually (gt_mem_nhds (sub_pos.mpr huv))).exists
  have hpow : 0 < (2 : ℝ) ^ n := by positivity
  have hup : 0 ≤ u * (2 : ℝ) ^ n := mul_nonneg hu hpow.le
  have hi : ⌊u * (2 : ℝ) ^ n⌋₊ < dyadicMenuSize n + 1 := by
    rw [dyadicMenu_card, Nat.floor_lt hup]
    simpa only [Nat.cast_pow, Nat.cast_ofNat, one_mul] using
      mul_lt_mul_of_pos_right (huv.trans_le hv) hpow
  let i : Fin (dyadicMenuSize n + 1) := ⟨⌊u * (2 : ℝ) ^ n⌋₊, hi⟩
  refine ⟨⟨n, i⟩, ?_, ?_⟩
  · change u < ((⌊u * (2 : ℝ) ^ n⌋₊ : ℝ) + 1) /
      ((dyadicMenuSize n + 1 : ℕ) : ℝ)
    rw [dyadicMenu_card, Nat.cast_pow, Nat.cast_ofNat]
    exact (lt_div_iff₀ hpow).mpr (Nat.lt_floor_add_one _)
  · change ((⌊u * (2 : ℝ) ^ n⌋₊ : ℝ) + 1) /
      ((dyadicMenuSize n + 1 : ℕ) : ℝ) < v
    rw [dyadicMenu_card, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ (u * (2 : ℝ) ^ n + 1) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right (by linarith only [Nat.floor_le hup]) hpow.le
      _ = u + 1 / (2 : ℝ) ^ n := by field_simp
      _ < v := by linarith only [hn]

theorem dyadic_upper_approximation {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    ∃ q : ℕ → DyadicTimeIndex,
      (∀ n, u < dyadicIndexTime (q n)) ∧
      Tendsto (fun n => dyadicIndexTime (q n)) atTop (𝓝 u) := by
  have hv (n : ℕ) : u < min 1 (u + 1 / ((n : ℝ) + 1)) := by
    apply lt_min hu1
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith only [hp]
  choose q hq using fun n => exists_dyadic_between hu (hv n) (min_le_left _ _)
  have hc : Tendsto (fun _ : ℕ => u) atTop (𝓝 u) := tendsto_const_nhds
  refine ⟨q, fun n => (hq n).1, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n : ℕ => u + 1 / ((n : ℝ) + 1)) atTop (𝓝 u) from by
      simpa only [add_zero] using
        (hc.add tendsto_one_div_add_atTop_nhds_zero_nat))
    (fun n => (hq n).1.le)
  intro n
  exact (hq n).2.le.trans (min_le_right _ _)

theorem dyadic_lower_approximation {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    ∃ q : ℕ → DyadicTimeIndex,
      (∀ n, dyadicIndexTime (q n) < u) ∧
      Tendsto (fun n => dyadicIndexTime (q n)) atTop (𝓝 u) := by
  have hv (n : ℕ) : max 0 (u - 1 / ((n : ℝ) + 1)) < u := by
    apply max_lt hu
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith only [hp]
  choose q hq using fun n => exists_dyadic_between (le_max_left _ _) (hv n) hu1
  have hc : Tendsto (fun _ : ℕ => u) atTop (𝓝 u) := tendsto_const_nhds
  refine ⟨q, fun n => (hq n).2, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n : ℕ => u - 1 / ((n : ℝ) + 1)) atTop (𝓝 u) from by
      simpa only [sub_zero] using
        (hc.sub tendsto_one_div_add_atTop_nhds_zero_nat)) tendsto_const_nhds
    (fun n => (le_max_right _ _).trans (hq n).1.le) (fun n => (hq n).2.le)

end Submission.Obl.br3_selected_profile_affine_block_laws
