import Submission.Lib.BR3ChartChainCuts
import Submission.Lib.BR3ChartProfileTools.Information

/-!
Full cut clock stability, scaling and integer block matching.

Adapted from: here:o209
Own code of session x0826 from FullCutClockStability.lean and
MatchedChartCutClocks.lean under the o209 helper subtree. Only the
namespace is changed; no obligation module is imported.
-/

set_option autoImplicit false

namespace Submission.Lib.BR3FullCutClocks

open Submission.Lib.BR3ChartChainCuts (cutCost)

/-- Every duration coefficient of the full cut functional lies in
[-1,1]. A common height error is charged exactly once. -/
theorem full_cut_clock_stability
    {p γ L L' A A' B B' tail tail' eH eL eT : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hA : A ≤ A' + eH) (hB : B ≤ B' + eH)
    (hL : |L - L'| ≤ eL) (hT : tail ≤ tail' + eT) :
    cutCost p γ L A B tail ≤ cutCost p γ L' A' B' tail' + eH + eL + eT := by
  have heL : 0 ≤ eL := (abs_nonneg _).trans hL
  have hcoef (c : ℝ) (hc : |c| ≤ 1) : c * L - c * L' ≤ eL := by
    calc
      _ = c * (L - L') := by ring
      _ ≤ |c * (L - L')| := le_abs_self _
      _ = |c| * |L - L'| := abs_mul _ _
      _ ≤ 1 * |L - L'| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      _ ≤ eL := by simpa only [one_mul] using hL
  by_cases hp0 : p = 0
  · have h₁ : A' ≤ max A' (B' - L') := le_max_left _ _
    have h₂ : B' - L' ≤ max A' (B' - L') := le_max_right _ _
    have hd := (abs_le.mp hL).1
    have hmax : max A (B - L) ≤ max A' (B' - L') + eH + eL :=
      max_le (by linarith only [hA, h₁, heL]) (by linarith only [hB, h₂, hd])
    simp only [cutCost, hp0, ite_true]
    linarith only [hmax, hT]
  · let C := max (A' + p * L') (max ((A' + B') / 2)
      (max ((A' + B' + p * L') / 2 - γ * L') (B' + (p - 1) * L')))
    have h₁ : A' + p * L' ≤ C := le_max_left _ _
    have h₂ : (A' + B') / 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have h₃ : (A' + B' + p * L') / 2 - γ * L' ≤ C :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h₄ : B' + (p - 1) * L' ≤ C :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hd₁ := hcoef p (abs_le.mpr ⟨by linarith, hp1⟩)
    have hd₃ := hcoef (p / 2 - γ) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hd₄ := hcoef (p - 1) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hmax : max (A + p * L) (max ((A + B) / 2)
        (max ((A + B + p * L) / 2 - γ * L) (B + (p - 1) * L))) ≤ C + eH + eL := by
      apply max_le (by linarith only [h₁, hA, hd₁])
      apply max_le (by linarith only [h₂, hA, hB, heL])
      exact max_le (by nlinarith only [h₃, hA, hB, hd₃]) (by nlinarith only [h₄, hB, hd₄])
    simp only [cutCost, hp0, ite_false]
    change _ + tail ≤ C + tail' + eH + eL + eT
    linarith only [hmax, hT]

/-- Nonnegative changes of block units preserve the full functional
exactly, including the zero-pencil alternative. -/
theorem full_cut_scale {c : ℝ} (hc : 0 ≤ c) (p γ L A B tail : ℝ) :
    c * cutCost p γ L A B tail = cutCost p γ (c * L) (c * A) (c * B) (c * tail) := by
  unfold cutCost
  split_ifs
  · rw [mul_add, mul_max_of_nonneg _ _ hc]
    congr 2
    ring
  · rw [mul_add]
    simp only [mul_max_of_nonneg _ _ hc]
    congr 2
    · ring
    · congr 1
      · ring
      · congr 1 <;> ring

/-- Convert raw endpoint heights into the chart's block units exactly. -/
theorem scaled_full_cut_eq
    {c : ℝ} (hc : 0 < c) (p γ L X Y tail : ℝ) :
    c * cutCost p γ L (X / c) (Y / c) tail =
      cutCost p γ (c * L) X Y (c * tail) := by
  rw [full_cut_scale hc.le]
  rw [mul_div_cancel₀ X hc.ne', mul_div_cancel₀ Y hc.ne']

/-- An original all-cuts floor transfers to a matched chart cut.
The common original log-population offset is added exactly once. -/
theorem scaled_chart_cut_of_matched_clocks
    {c p γ L Lc X Y B₁ B₂ tail tailc offset Imin eL eT : ℝ}
    (hc : 0 < c) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hX : X + offset ≤ B₁) (hY : Y + offset ≤ B₂)
    (hL : |L - c * Lc| ≤ eL) (hT : tail ≤ c * tailc + eT)
    (hfloor : Imin ≤ cutCost p γ L X Y tail) :
    Imin + offset - eL - eT ≤ c * cutCost p γ Lc (B₁ / c) (B₂ / c) tailc := by
  have hcompare := full_cut_clock_stability (A := X) (B := Y) hp hp1 hγ hγ1
    (eH := 0) (A' := B₁ - offset) (B' := B₂ - offset)
    (by linarith only [hX]) (by linarith only [hY]) hL hT
  have hcancel := Submission.Lib.BR3ChartProfileTools.Information.information_cancellation
    p γ (c * Lc) B₁ B₂ (c * tailc) offset
  rw [scaled_full_cut_eq hc]
  linarith only [hfloor, hcompare, hcancel]


/-- Rounding a chart level to the original grid loses less than one
original block of logarithmic clock. -/
theorem chart_level_clock_residual
    {N : ℕ} (hN : 0 < N) (J t : ℕ) :
    0 ≤ ((J : ℝ) * Real.log 2) * t -
        ((N : ℝ) * Real.log 2) * (J * t / N : ℕ) ∧
    ((J : ℝ) * Real.log 2) * t -
        ((N : ℝ) * Real.log 2) * (J * t / N : ℕ) ≤ (N : ℝ) * Real.log 2 := by
  have he : ((J * t % N : ℕ) : ℝ) + (N : ℝ) * (J * t / N : ℕ) = (J : ℝ) * t := by
    exact_mod_cast Nat.mod_add_div (J * t) N
  have hr : ((J * t % N : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.mod_lt (J * t) hN).le
  have hr0 : 0 ≤ ((J * t % N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h0 := mul_nonneg hr0 hlog
  have h1 := mul_le_mul_of_nonneg_right hr hlog
  have heclock := congrArg (fun z : ℝ => z * Real.log 2) he
  constructor <;> nlinarith only [heclock, h0, h1]

/-- A pair of matched cuts has at most one original block of duration
error; the two individual rounding errors do not need to be added. -/
theorem matched_chart_cut_clock_error
    {N : ℕ} (hN : 0 < N) (J u v : ℕ) :
    |((N : ℝ) * Real.log 2) *
        (((J * v / N : ℕ) : ℝ) - (J * u / N : ℕ)) -
      ((J : ℝ) * Real.log 2) * ((v : ℝ) - u)| ≤ (N : ℝ) * Real.log 2 := by
  obtain ⟨hu0, hu1⟩ := chart_level_clock_residual hN J u
  obtain ⟨hv0, hv1⟩ := chart_level_clock_residual hN J v
  rw [abs_le]
  constructor <;> nlinarith only [hu0, hu1, hv0, hv1]


end Submission.Lib.BR3FullCutClocks
