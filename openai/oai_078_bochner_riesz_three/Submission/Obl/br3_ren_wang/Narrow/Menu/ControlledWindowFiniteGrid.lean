-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ControlledWindowFiniteGrid.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ControlledWindowFiniteGrid.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit 8fef10cb,
-- file Submission/Obl/br3_ren_wang/ControlledWindowFiniteGrid.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ControlledWindowRounding

/-! Controlled B schemes on every sufficiently fine original grid. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

private theorem normalized_floor_bounds {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    (⌊x * n⌋₊ : ℝ) / n ≤ x ∧ x - 1 / (n : ℝ) ≤ (⌊x * n⌋₊ : ℝ) / n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hf := Nat.floor_le (mul_nonneg hx hnR.le)
  have hg := Nat.lt_floor_add_one (x * n)
  have hinv : 1 / (n : ℝ) * n = 1 := one_div_mul_cancel hnR.ne'
  constructor
  · apply (div_le_iff₀ hnR).mpr
    exact hf
  · apply (le_div_iff₀ hnR).mpr
    nlinarith only [hg, hinv]

/-- Whole chord control, true chord dimension and positive joined gain
survive rounding both endpoints on EVERY sufficiently fine grid.
The profile tolerance and the minimum grid horizon are fixed first. -/
theorem controlledPointWindowGain_on_fine_grids_with_lengths
    {h : ℝ → ℝ} {s d γ K ε₀ ε eB lo hi : ℝ}
    (hK : 0 ≤ K) (hε₀ : 0 ≤ ε₀)
    (hlip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |h u - h v| ≤ K * |u - v|)
    (hgain : ControlledPointWindowGain h s d γ ε₀ eB)
    (hε : ε₀ < ε) (hlo : lo < d) (hhi : d + ε₀ < hi) :
    ∃ e δ ell : ℝ, ∃ n₀ : ℕ, 0 < e ∧ 0 < δ ∧ 0 < ell ∧ 0 < n₀ ∧
      ∀ h' : ℝ → ℝ,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t - h t| ≤ δ) →
        ∀ n : ℕ, n₀ ≤ n → ∃ a b : ℕ, a < b ∧ b < n ∧
          ell * n ≤ (b : ℝ) - a ∧ ell * n ≤ (n : ℝ) - b ∧
          ∃ D : ℝ, lo ≤ D ∧ D ≤ hi ∧
            D * ((b : ℝ) / n - (a : ℝ) / n) = h' ((b : ℝ) / n) - h' ((a : ℝ) / n) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) ((b : ℝ) / n - (a : ℝ) / n),
              |h' ((a : ℝ) / n + t) - h' ((a : ℝ) / n) - D * t| ≤
                ε * ((b : ℝ) / n - (a : ℝ) / n)) ∧
            ∀ p q u v : ℝ, 0 ≤ p → p ≤ q → q ≤ (a : ℝ) / n →
              (b : ℝ) / n ≤ u → u ≤ v → v ≤ 1 →
              (d + s) / 2 - γ + e ≤
                controlledJoinedCost h' s γ eB ((a : ℝ) / n) ((b : ℝ) / n) D p q u v := by
  obtain ⟨a, c, e, δ, ha, hc, hac, he, hδ, hstable⟩ :=
    controlledPointWindowGain_robust_to_profile_and_clocks hK hε₀ hlip hgain hε hlo hhi
  let ell := min (c / 4) ((1 - a - c) / 2)
  have htailgap : 0 < 1 - a - c := by linarith only [hac]
  have hell : 0 < ell := by dsimp only [ell]; positivity
  have hellc : ell ≤ c / 4 := min_le_left _ _
  have helltail : ell ≤ (1 - a - c) / 2 := min_le_right _ _
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (lt_min hδ (half_pos hc))
  refine ⟨e, δ, ell, M + 1, he, hδ, hell, Nat.succ_pos _, ?_⟩
  intro h' hclose n hn
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.succ_pos M) hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  have hsmall : 1 / (n : ℝ) < min δ (c / 2) := by
    have hh : 1 / (n : ℝ) ≤ 1 / ((M : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hn
    exact hh.trans_lt hM
  let a₀ : ℕ := ⌊a * n⌋₊
  let b₀ : ℕ := ⌊(a + c) * n⌋₊
  let A := (a₀ : ℝ) / n
  let B := (b₀ : ℝ) / n
  have hAf := normalized_floor_bounds hnpos ha
  have hBf := normalized_floor_bounds hnpos (show 0 ≤ a + c by linarith only [ha, hc])
  change A ≤ a ∧ a - 1 / (n : ℝ) ≤ A at hAf
  change B ≤ a + c ∧ a + c - 1 / (n : ℝ) ≤ B at hBf
  have hA : 0 ≤ A := div_nonneg (Nat.cast_nonneg _) hnR.le
  have hAB : A < B := by
    have hh := hsmall.trans_le (min_le_right _ _)
    linarith only [hAf.1, hBf.2, hh, hc]
  have hB : B < 1 := hBf.1.trans_lt hac
  have ha₀b₀ : a₀ < b₀ := by
    by_contra hnot
    have hh := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_not_lt hnot) :
      (b₀ : ℝ) ≤ a₀) hnR.le
    exact (not_le_of_gt hAB) hh
  have hb₀n : b₀ < n := by
    have hh : (b₀ : ℝ) < n := (div_lt_one hnR).mp hB
    exact_mod_cast hh
  have hAa : |A - a| ≤ δ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hAf.1)]
    have hh := hsmall.trans_le (min_le_left _ _)
    linarith only [hAf.2, hh]
  have hBb : |B - (a + c)| ≤ δ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hBf.1)]
    have hh := hsmall.trans_le (min_le_left _ _)
    linarith only [hBf.2, hh]
  have hellwin : ell ≤ B - A := by
    have hh := hsmall.trans_le (min_le_right _ _)
    linarith only [hellc, hAf.1, hBf.2, hh, hc]
  have hellend : ell ≤ 1 - B := by
    linarith only [helltail, hBf.1, htailgap]
  have hlen : ell * n ≤ (b₀ : ℝ) - a₀ := by
    have hh := mul_le_mul_of_nonneg_right hellwin hnR.le
    have heq : (B - A) * (n : ℝ) = (b₀ : ℝ) - a₀ := by
      dsimp only [A, B]
      field_simp
      <;> ring
    rwa [heq] at hh
  have htail : ell * n ≤ (n : ℝ) - b₀ := by
    have hh := mul_le_mul_of_nonneg_right hellend hnR.le
    have heq : (1 - B) * (n : ℝ) = (n : ℝ) - b₀ := by
      dsimp only [B]
      field_simp
      <;> ring
    rwa [heq] at hh
  exact ⟨a₀, b₀, ha₀b₀, hb₀n, hlen, htail, hstable h' hclose A B hA hAB hB hAa hBb⟩

/-- The finite-grid conclusion without the additional uniform length
bounds follows from the stronger bounded-length statement. -/
theorem controlledPointWindowGain_on_fine_grids
    {h : ℝ → ℝ} {s d γ K ε₀ ε eB lo hi : ℝ}
    (hK : 0 ≤ K) (hε₀ : 0 ≤ ε₀)
    (hlip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |h u - h v| ≤ K * |u - v|)
    (hgain : ControlledPointWindowGain h s d γ ε₀ eB)
    (hε : ε₀ < ε) (hlo : lo < d) (hhi : d + ε₀ < hi) :
    ∃ e δ : ℝ, ∃ n₀ : ℕ, 0 < e ∧ 0 < δ ∧ 0 < n₀ ∧
      ∀ h' : ℝ → ℝ,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t - h t| ≤ δ) →
        ∀ n : ℕ, n₀ ≤ n → ∃ a b : ℕ, a < b ∧ b < n ∧
          ∃ D : ℝ, lo ≤ D ∧ D ≤ hi ∧
            D * ((b : ℝ) / n - (a : ℝ) / n) = h' ((b : ℝ) / n) - h' ((a : ℝ) / n) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) ((b : ℝ) / n - (a : ℝ) / n),
              |h' ((a : ℝ) / n + t) - h' ((a : ℝ) / n) - D * t| ≤
                ε * ((b : ℝ) / n - (a : ℝ) / n)) ∧
            ∀ p q u v : ℝ, 0 ≤ p → p ≤ q → q ≤ (a : ℝ) / n →
              (b : ℝ) / n ≤ u → u ≤ v → v ≤ 1 →
              (d + s) / 2 - γ + e ≤
                controlledJoinedCost h' s γ eB ((a : ℝ) / n) ((b : ℝ) / n) D p q u v := by
  obtain ⟨e, δ, ell, n₀, he, hδ, _hell, hn₀, hfinite⟩ :=
    controlledPointWindowGain_on_fine_grids_with_lengths hK hε₀ hlip hgain hε hlo hhi
  refine ⟨e, δ, n₀, he, hδ, hn₀, ?_⟩
  intro h' hclose n hn
  obtain ⟨a, b, hab, hbn, _hlen, _htail, hscheme⟩ := hfinite h' hclose n hn
  exact ⟨a, b, hab, hbn, hscheme⟩

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
