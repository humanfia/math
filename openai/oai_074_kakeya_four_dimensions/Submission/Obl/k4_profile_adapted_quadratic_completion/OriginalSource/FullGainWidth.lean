/- Adapted from this LOT tree, o283, branch x1017, commit 12abe255e34030f9ba73e13c1fc4628338c19074.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/FullGainWidth.lean.
   Only this helper is reused (renamed into our namespace); the refuted o283 theorem is not used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData
import Submission.Obl.k4_quadratic_finite_greedy_cover.Monotonicity

/-!
# The width exit of a potential atlas whose window already carries the full gain

A potential atlas is a family of narrow charts at one original level. Its charts keep the
original path tests `R (Χ b)`, its lists are read at the terminal observation, and its counted
incidences carry the frozen `H`-mass floor. When the determinant window has already reached the
requested gain `Ξ`, the same charts are literally the frozen width alternative: only the chart
slack, the formats and the output tolerance have to be enlarged.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The output tolerance absorbs the atlas floor `N^(-α) κ⁻¹ / 16` as soon as
`N^(τ - α - σ) ≥ 16` and `κ ≤ N^σ`. -/
theorem atlas_floor_absorbs {Nk α σ τ κ : ℝ} (hN : 1 ≤ Nk) (hκ : 0 < κ) (hκσ : κ ≤ Nk ^ σ)
    (h16 : 16 ≤ Nk ^ (τ - α - σ)) :
    Nk ^ (-τ) ≤ Nk ^ (-α) * κ⁻¹ / 16 := by
  have hNpos : 0 < Nk := lt_of_lt_of_le zero_lt_one hN
  have hσpos : 0 < Nk ^ σ := Real.rpow_pos_of_pos hNpos σ
  have hκinv : (Nk ^ σ)⁻¹ ≤ κ⁻¹ := inv_anti₀ hκ hκσ
  have hsplit : Nk ^ (-τ) * Nk ^ (τ - α - σ) = Nk ^ (-α) * (Nk ^ σ)⁻¹ := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]
    congr 1
    ring
  have hτpos : 0 < Nk ^ (-τ) := Real.rpow_pos_of_pos hNpos _
  have hαpos : 0 < Nk ^ (-α) := Real.rpow_pos_of_pos hNpos _
  have h1 : Nk ^ (-τ) * 16 ≤ Nk ^ (-α) * (Nk ^ σ)⁻¹ := by
    rw [← hsplit]
    exact mul_le_mul_of_nonneg_left h16 hτpos.le
  have h2 : Nk ^ (-α) * (Nk ^ σ)⁻¹ ≤ Nk ^ (-α) * κ⁻¹ :=
    mul_le_mul_of_nonneg_left hκinv hαpos.le
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
  linarith

/-- **Full gain.** A potential atlas whose determinant window has reached the requested gain is
the frozen width alternative at its own level, with the original path tests as chart tests. -/
theorem width_of_full_gain_atlas {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {Nk L : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ}
    {m : ℕ} {s : ℕ → ℝ} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df q α e H)
    (hN : 1 ≤ Nk) (hL : 0 ≤ L) (hB : ∀ w, 0 ≤ B w)
    (hgain : Ξ ≤ a.gain)
    (hroom : p.r a.level + 2 * Ξ * L ≤ L)
    (hbin : ∀ b, p.bin (a.original b) < 2 ^ p.T a.level)
    {Mi Di : ℕ} (hMi : Mf ≤ Mi) (hDi : Df ≤ Di) {τ : ℝ} (hατ : α ≤ τ)
    (hmass : Nk ^ (-τ) ≤ Nk ^ (-α) * p.κ⁻¹ / 16) :
    Width Nk L W ω ν E B m p.r p.T p.nw Ξ Mi Di τ := by
  classical
  obtain ⟨hlev, -, -, -, -, hn, hdisj, hlst, hchart, -, hmassA⟩ := ha
  have hNpos : 0 < Nk := lt_of_lt_of_le zero_lt_one hN
  have hslack : Nk ^ α ≤ Nk ^ τ := Real.rpow_le_rpow_of_exponent_le hN hατ
  refine ⟨a.level, hlev, hroom, a.n, fun b => p.world (a.original b),
    fun b => ⟨p.bin (a.original b), hbin b⟩, a.center, a.velocity, a.frame,
    fun b => p.test (a.original b), a.assigned, a.counted, a.lists, ?_, ?_, ?_, ?_, ?_⟩
  · exact hn.trans (pow_le_pow_right₀ hN hMi)
  · intro b b' hbb' hw hj
    exact hdisj b b' hbb' hw (congrArg Fin.val hj)
  · intro w o
    exact (hlst w o).trans hslack
  · intro b
    obtain ⟨-, hc, -, -, -, hupper, -⟩ := hchart b
    refine ⟨Submission.Obl.k4_quadratic_atlas_normalization.chart_mono hN hMi hDi
      (Real.rpow_pos_of_pos hNpos _) hslack (hB _) hc id, ?_⟩
    refine hupper.trans (Real.rpow_le_rpow_of_exponent_le hN ?_)
    have : Ξ * L ≤ a.gain * L := mul_le_mul_of_nonneg_right hgain hL
    linarith
  · refine (ENNReal.ofReal_le_ofReal hmass).trans (hmassA.trans ?_)
    refine Finset.sum_le_sum fun b _ => ?_
    exact mul_le_mul_right (measure_mono inter_subset_left) _

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
