import Submission.Obl.iharm_constant_slope_comparison.Envelopes
import Submission.Obl.iharm_constant_slope_comparison.Frame
import Submission.Obl.iharm_constant_slope_comparison.ForwardContinuity
import Submission.Obl.iharm_constant_slope_comparison.ForwardSlopes

open Filter
open scoped Topology

namespace Submission.Obl.iharm_constant_slope_comparison

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma quadratic_cost_triangle (x y b : E) {t L : ℝ} (ht : 0 < t) (hL : 0 < L) :
    ‖y - b‖ ^ 2 / (2 * (t + L)) - ‖y - x‖ ^ 2 / (2 * L) ≤
      ‖x - b‖ ^ 2 / (2 * t) := by
  have hn : ‖y - b‖ ≤ ‖y - x‖ + ‖x - b‖ := by
    calc
      ‖y - b‖ = ‖(y - x) + (x - b)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hn2 := pow_le_pow_left₀ (norm_nonneg (y - b)) hn 2
  have hp : t * L * ‖y - b‖ ^ 2 ≤
      (t + L) * (t * ‖y - x‖ ^ 2 + L * ‖x - b‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hn2 (mul_pos ht hL).le
    nlinarith only [h, sq_nonneg (t * ‖y - x‖ - L * ‖x - b‖)]
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ (by positivity : 0 < 2 * (t + L))).mpr
  have hden : 0 < t * L := by positivity
  apply (mul_le_mul_iff_right₀ hden).mp
  convert hp using 1 <;> field_simp <;> ring

lemma admissible_forward_monotone {C0 : ℝ} {v : E × ℝ → ℝ}
    (hv : Admissible C0 v) (hg : HasLogGrowth v) :
    ∀ (x : E) (t r R : ℝ), 0 < r → r ≤ R →
      (forwardEnvelope v x t r - v (x, t)) / r ≤
        (forwardEnvelope v x t R - v (x, t)) / R := by
  let Q : ℝ → E × ℝ → ℝ := fun r z => forwardEnvelope v z.1 z.2 r
  have hcont := forward_continuity E v Q hv.1 hg
    (fun _ _ => rfl)
  have hat : ∀ (x : E) (t r : ℝ), 0 < r → ∃ y : E,
      Q r (x, t) = v (y, t + r) - ‖y - x‖ ^ 2 / (2 * r) ∧
      ∀ z : E, v (z, t + r) - ‖z - x‖ ^ 2 / (2 * r) ≤ Q r (x, t) := by
    intro x t r hr
    obtain ⟨y, hy⟩ := forwardEnvelope_attained hg.quartic hv.1 x t r hr
    exact ⟨y, hy, fun z => le_forwardEnvelope hg.quartic hv.1 x z t r hr⟩
  exact forward_slopes E v spaceTimeDirection Q (fun _ => rfl)
    hv.1 (fun z φ hφ heq hu => (hv.2.1 z φ hφ heq).1 hu) hcont hat

lemma directed_comparison_of_future_cone {v : E × ℝ → ℝ}
    (hv : HasQuarticGrowth v) (hc : Continuous v)
    (hmono : ∀ (x : E) (t r R : ℝ), 0 < r → r ≤ R →
      (forwardEnvelope v x t r - v (x, t)) / r ≤
        (forwardEnvelope v x t R - v (x, t)) / R)
    (b : E) (B c : ℝ)
    (hcone : ∀ (y : E) (s : ℝ), 0 < s →
      v (y, s) ≤ c + B * s + ‖y - b‖ ^ 2 / (2 * s)) :
    ∀ (x y : E) (t r : ℝ), 0 < t → 0 < r →
      v (y, t + r) - v (x, t) ≤ B * r + ‖y - x‖ ^ 2 / (2 * r) := by
  intro x y t r ht hr
  have hslope : (forwardEnvelope v x t r - v (x, t)) / r ≤ B := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let D : ℝ := c + B * t + ‖x - b‖ ^ 2 / (2 * t) - v (x, t)
    let L : ℝ := max r (1 + |D| / ε)
    have hLr : r ≤ L := le_max_left _ _
    have hL : 0 < L := lt_of_lt_of_le hr hLr
    have hsmall : D / L ≤ ε := by
      apply (div_le_iff₀ hL).mpr
      have hh : |D| / ε ≤ L := by
        have := le_max_right r (1 + |D| / ε)
        linarith only [this]
      have hh' := (div_le_iff₀ hε).mp hh
      linarith only [hh', le_abs_self D]
    have hbound : forwardEnvelope v x t L ≤
        c + B * (t + L) + ‖x - b‖ ^ 2 / (2 * t) := by
      obtain ⟨z, hz⟩ := forwardEnvelope_attained hv hc x t L hL
      have hzcone := hcone z (t + L) (add_pos ht hL)
      have hcost := quadratic_cost_triangle x z b ht hL
      rw [hz]
      linarith only [hzcone, hcost]
    have hbound' : (forwardEnvelope v x t L - v (x, t)) / L ≤ B + D / L := by
      apply (div_le_iff₀ hL).mpr
      have heq : (B + D / L) * L = B * L + D := by
        field_simp
      rw [heq]
      dsimp [D]
      linarith only [hbound]
    exact (hmono x t r L hr hLr).trans (hbound'.trans (by linarith only [hsmall]))
  have hs := (div_le_iff₀ hr).mp hslope
  have hy := le_forwardEnvelope hv hc x y t r hr
  linarith only [hs, hy]

lemma directed_comparison_extend_zero {v : E × ℝ → ℝ} (hc : Continuous v) (B : ℝ)
    (hpos : ∀ (x y : E) (t r : ℝ), 0 < t → 0 < r →
      v (y, t + r) - v (x, t) ≤ B * r + ‖y - x‖ ^ 2 / (2 * r)) :
    ∀ (x y : E) (t r : ℝ), 0 ≤ t → 0 < r →
      v (y, t + r) - v (x, t) ≤ B * r + ‖y - x‖ ^ 2 / (2 * r) := by
  intro x y t r ht hr
  rcases ht.eq_or_lt with ht | ht
  · subst t
    have hlim : Tendsto (fun s : ℝ => v (y, s + r) - v (x, s))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (v (y, r) - v (x, 0))) := by
      have hh : Continuous (fun s : ℝ => v (y, s + r) - v (x, s)) := by
        fun_prop
      have hh0 : ContinuousAt (fun s : ℝ => v (y, s + r) - v (x, s)) 0 :=
        hh.continuousAt
      simpa only [zero_add] using hh0.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
    have hb : ∀ᶠ s in nhdsWithin 0 (Set.Ioi 0),
        v (y, s + r) - v (x, s) ≤ B * r + ‖y - x‖ ^ 2 / (2 * r) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hpos x y s r hs hr
    simpa only [zero_add] using le_of_tendsto hlim hb
  · exact hpos x y t r ht hr

lemma intermediate_cost (x y : E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let z : E := x + (a / (a + b)) • (y - x)
    ‖z - x‖ ^ 2 / (2 * a) + ‖y - z‖ ^ 2 / (2 * b) =
      ‖y - x‖ ^ 2 / (2 * (a + b)) := by
  dsimp only
  have h₁ : x + (a / (a + b)) • (y - x) - x =
      (a / (a + b)) • (y - x) := by abel
  have h₂ : y - (x + (a / (a + b)) • (y - x)) =
      (b / (a + b)) • (y - x) := by
    have hs : a / (a + b) + b / (a + b) = 1 := by
      field_simp
    calc
      y - (x + (a / (a + b)) • (y - x)) =
          (1 - a / (a + b)) • (y - x) := by module
      _ = _ := by congr 1; linarith only [hs]
  rw [h₁, h₂, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos ha (add_pos ha hb)), abs_of_pos (div_pos hb (add_pos ha hb))]
  field_simp

lemma directed_comparison_join {v : E × ℝ → ℝ} (B : ℝ)
    (hplus : ∀ (x y : E) (t r : ℝ), 0 ≤ t → 0 < r →
      v (y, t + r) - v (x, t) ≤ B * r + ‖y - x‖ ^ 2 / (2 * r))
    (hminus : ∀ (x y : E) (t r : ℝ), t + r ≤ 0 → 0 < r →
      v (y, t + r) - v (x, t) ≤ B * r + ‖y - x‖ ^ 2 / (2 * r)) :
    ∀ (x y : E) (t r : ℝ), 0 < r →
      v (y, t + r) - v (x, t) ≤ B * r + ‖y - x‖ ^ 2 / (2 * r) := by
  intro x y t r hr
  by_cases ht : 0 ≤ t
  · exact hplus x y t r ht hr
  by_cases htr : t + r ≤ 0
  · exact hminus x y t r htr hr
  have ha : 0 < -t := by linarith only [ht]
  have hb : 0 < t + r := by linarith only [htr]
  let z : E := x + (-t / (-t + (t + r))) • (y - x)
  have h₁ := hminus x z t (-t) (by linarith) ha
  have h₂ := hplus z y 0 (t + r) le_rfl hb
  have hcost := intermediate_cost x y ha hb
  change ‖z - x‖ ^ 2 / (2 * (-t)) + ‖y - z‖ ^ 2 / (2 * (t + r)) =
    ‖y - x‖ ^ 2 / (2 * (-t + (t + r))) at hcost
  rw [show -t + (t + r) = r by ring] at hcost
  simp only [add_neg_cancel, zero_add] at h₁ h₂
  linarith only [h₁, h₂, hcost]

end Submission.Obl.iharm_constant_slope_comparison
