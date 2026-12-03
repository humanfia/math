import Submission.Obl.br3_restricted_root_packet_bounds.Packing

namespace Submission.Obl.br3_asymmetric_energy_small_sum

open Filter Finset

theorem dyadic_threshold (e : ℝ) (he : 0 < e) :
    ∃ D : ℝ, 2 ≤ D ∧ ∀ L : ℝ, D ≤ L →
      4 ≤ L ^ e ∧ ∃ l : ℕ, 0 < l ∧ L ^ (2 : ℕ) < (2 : ℝ) ^ l ∧ (l : ℝ) ≤ L ^ e := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev : ∀ᶠ L : ℝ in atTop, 2 ≤ L ∧ 4 ≤ L ^ e ∧
      Real.log L ≤ (Real.log 2 / 4) * L ^ e := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      (tendsto_rpow_atTop he).eventually_ge_atTop 4,
      (isLittleO_log_rpow_atTop he).bound (show 0 < Real.log 2 / 4 by positivity)] with L hL hq hh
    have hL1 : 1 ≤ L := by linarith
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ L) e)] using And.intro hL (And.intro hq hh)
  obtain ⟨D, hD⟩ := eventually_atTop.mp hev
  refine ⟨max D 2, le_max_right _ _, ?_⟩
  intro L hL
  obtain ⟨hL2, hq, hlog⟩ := hD L ((le_max_left _ _).trans hL)
  refine ⟨hq, ?_⟩
  let r : ℝ := 2 * Real.log L / Real.log 2
  let l : ℕ := ⌈r⌉₊ + 1
  have hr : 0 ≤ r := by dsimp [r]; exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) hlog2.le
  have hceil : r < (l : ℝ) := by
    dsimp [l]
    push_cast
    linarith [Nat.le_ceil r]
  have hlub : (l : ℝ) ≤ r + 2 := by
    dsimp [l]
    push_cast
    linarith [Nat.ceil_lt_add_one hr]
  refine ⟨l, by dsimp [l]; omega, ?_, ?_⟩
  · apply (Real.log_lt_log_iff (by positivity : 0 < L ^ (2 : ℕ)) (by positivity : 0 < (2 : ℝ) ^ l)).mp
    simp only [Real.log_pow]
    have hh := (div_lt_iff₀ hlog2).mp hceil
    exact hh
  · have hrub : r ≤ L ^ e / 2 := by
      dsimp [r]
      apply (div_le_iff₀ hlog2).mpr
      nlinarith
    linarith

/-- The ambient interval controls only the original first set. -/
theorem integer_card_bound (X : Finset ℤ) {L : ℝ} (hL : 1 ≤ L)
    (hXL : ∀ x ∈ X, |(x : ℝ)| ≤ L) : (X.card : ℝ) ≤ 4*L := by
  have hsub : X ⊆ Icc ⌈-L⌉ ⌊L⌋ := by
    intro x hx
    have ha := abs_le.mp (hXL x hx)
    exact mem_Icc.mpr ⟨Int.ceil_le.mpr ha.1, Int.le_floor.mpr ha.2⟩
  have hc := Submission.Obl.br3_restricted_root_packet_bounds.card_int_interval_le
    (show -L ≤ L by linarith)
  have hh : (X.card : ℝ) ≤ ((Icc ⌈-L⌉ ⌊L⌋).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  linarith

end Submission.Obl.br3_asymmetric_energy_small_sum
