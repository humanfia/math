-- Adapted from this LOT tree, o173, session x0598, commit 73bbfb73,
-- Submission/Obl/k4_quadratic_cover_to_analytical_atlas/FixedDepths.lean (namespace renamed).

import Submission.Obl.k4_clean_cover_graph_atlas.Interface
import Submission.Obl.k4_clean_cover_graph_atlas.FiniteTails

namespace Submission.Obl.k4_clean_cover_graph_atlas

open MeasureTheory Filter Set

/-- A menu depth fixed before the moving path depths are supplied. -/
def fixedCandidateDepth (L s h δ0 : ℝ) : ℝ :=
  min L (max 0 (s * L + h * L - 2 * δ0 * L))

/-- The frozen exact gain menu has a fixed finite range independent of the sample. -/
theorem gain_menu_index_lt {gain step : ℝ} {z : ℕ}
    (hgain : 0 ≤ gain) (hstep : 0 < step)
    (hgainmax : gain + (z : ℝ) * step ≤ 1 / 8) :
    z < ⌈(1 / 8 : ℝ) / step⌉₊ + 1 := by
  have hz : (z : ℝ) ≤ (1 / 8 : ℝ) / step := (le_div_iff₀ hstep).mpr (by linarith)
  have hzceil := hz.trans (Nat.le_ceil ((1 / 8 : ℝ) / step))
  exact Nat.lt_succ_of_le (by exact_mod_cast hzceil)

theorem fixedCandidateDepth_mem {L s h δ0 : ℝ} (hL : 0 ≤ L) :
    fixedCandidateDepth L s h δ0 ∈ Icc 0 L :=
  ⟨le_min hL (le_max_left _ _), min_le_left _ _⟩

/-- At a valid greedy gain the fixed depth lies just below the actual improved
depth. Thus density typicality is used only at a finite menu of fixed depths. -/
theorem fixedCandidateDepth_spec {L s h δ0 r : ℝ}
    (hL : 0 < L) (hh : 0 < h) (hδ0 : 0 ≤ δ0) (hδh : δ0 ≤ h / 4)
    (hr : 0 < r) (hnear : |r - s * L| ≤ δ0 * L) (hroom : r + 2 * h * L ≤ L) :
    r ≤ fixedCandidateDepth L s h δ0 ∧
      fixedCandidateDepth L s h δ0 ≤ r + h * L ∧
      r + h * L - 3 * δ0 * L ≤ fixedCandidateDepth L s h δ0 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hnear
  have he : 0 ≤ δ0 * L := mul_nonneg hδ0 hL.le
  have hmargin : 0 < (h - 3 * δ0) * L := mul_pos (by linarith) hL
  have hraw : 0 ≤ s * L + h * L - 2 * δ0 * L := by nlinarith
  have hrawL : s * L + h * L - 2 * δ0 * L ≤ L := by nlinarith [mul_pos hh hL]
  rw [fixedCandidateDepth, max_eq_right hraw, min_eq_right hrawL]
  constructor
  · nlinarith
  · constructor <;> nlinarith

/-- Near linearity cancels the candidate counting exponent in the normalized
projection floor, with an error controlled by the fixed-menu margin. -/
theorem fixed_depth_profile_increment {f : ℝ → ℝ} {L d δ0 r q h : ℝ}
    (hL : 0 ≤ L) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hδ0 : 0 ≤ δ0)
    (hr : r ∈ Icc 0 L) (hq : q ∈ Icc 0 L)
    (hf : ∀ x ∈ Icc 0 L, |f x - f 0 - d * x| ≤ δ0 * L)
    (hlo : r + h * L - 3 * δ0 * L ≤ q) (hhi : q ≤ r + h * L) :
    d * h * L - 5 * δ0 * L ≤ f q - f r ∧
      f q - f r ≤ d * h * L + 2 * δ0 * L := by
  obtain ⟨hrlo, hrhi⟩ := abs_le.mp (hf r hr)
  obtain ⟨hqlo, hqhi⟩ := abs_le.mp (hf q hq)
  have ha := mul_le_mul_of_nonneg_left hlo hd
  have hb := mul_le_mul_of_nonneg_left hhi hd
  have hc := mul_le_mul_of_nonneg_right hd1 (mul_nonneg hδ0 hL)
  constructor <;> nlinarith

/-- The frozen problem's pure-density tails have a common positive decay power
at every entry of any fixed finite depth menu. -/
theorem prob_fixed_depth_upper_tails {ι : Type*} [Fintype ι]
    {N K : ℕ → ℝ} {L d S η : ℝ} {W : ℕ → ℕ}
    {ω : (k : ℕ) → Fin (W k) → ℝ}
    {ν : (k : ℕ) → Fin (W k) → Measure (ℕ × (Fin 6 → ℝ))}
    {E : (k : ℕ) → Fin (W k) → Set ((ℕ × (Fin 6 → ℝ)) × ℝ)}
    {P : (k : ℕ) → Fin (W k) → MvPolynomial (Fin 4) ℝ}
    {B : (k : ℕ) → Fin (W k) → ℝ} {f : ℝ → ℝ}
    {g : (k : ℕ) → Fin (W k) → ℝ → (EuclideanSpace ℝ (Fin 3) × ℤ) → ENNReal}
    {G : (k : ℕ) → Fin (W k) → ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℤ) × (Fin 2 → ℤ)) → ENNReal}
    (hp : prob N K L d S η W ω ν E P B f g G)
    (q : ι → ℝ) (hq : ∀ i, q i ∈ Icc 0 L) {τ : ℝ} (hτ : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ i,
      (∑ w, ENNReal.ofReal (ω k w) * (((ν k w).prod volume).restrict (E k w))
        {p | ENNReal.ofReal (N k ^ (-f (q i) + τ)) <
          g k w (q i) (obs (B k w) (δ (N k) (q i)) p)}) ≤
        ENNReal.ofReal (N k ^ (-c)) := by
  rcases hp with ⟨hN, _, _, _, _, _, _, _, _, _, _, _, htail, _⟩
  apply finite_common_power_tail N (fun k => le_trans (by norm_num) (hN k))
  intro i
  obtain ⟨c, hc, ht⟩ := htail (q i) τ (hq i).1 (hq i).2 hτ
  refine ⟨c, hc, ht.mono ?_⟩
  intro k hk
  apply le_trans ?_ hk
  apply Finset.sum_le_sum
  intro w _
  exact mul_le_mul' le_rfl (measure_mono (fun _ hp => Or.inr hp))

end Submission.Obl.k4_clean_cover_graph_atlas
