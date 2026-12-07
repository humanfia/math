import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NarrowClassScales

/-! The actual mesh and small scalar budgets imply the global original-pair clock comparison. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory Set
set_option autoImplicit false
noncomputable section

theorem completion_gain_le_clock_gain {d₁ ρ Ξ L : ℝ}
    (hd₁ : 0 ≤ d₁) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hΞ : 0 ≤ Ξ) (hL : 0 ≤ L) :
    (1-d₁)*(ρ*Ξ*L) ≤ Ξ*L := by
  have hρΞL : 0 ≤ ρ*Ξ*L := mul_nonneg (mul_nonneg hρ hΞ) hL
  have hfirst : (1-d₁)*(ρ*Ξ*L) ≤ ρ*Ξ*L :=
    (mul_le_mul_of_nonneg_right (by linarith only [hd₁] : 1-d₁ ≤ 1) hρΞL).trans_eq (one_mul _)
  have hsecond : ρ*Ξ*L ≤ Ξ*L := by
    have hh := mul_le_mul_of_nonneg_right hρ1 (mul_nonneg hΞ hL)
    simpa only [one_mul,mul_assoc] using hh
  exact hfirst.trans hsecond

theorem comparison_exponent_budget {gain clockGain δL lam : ℝ}
    (hclock : 0 ≤ clockGain) (hgain : gain ≤ clockGain)
    (hδ : δL ≤ gain/1000) (hlam : lam ≤ gain/1000) :
    δL+4*lam ≤ 3*clockGain := by linarith

theorem NarrowClassScales.comparison_clock_from_budget
    {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ α e : ℝ} {Mf Df q : ℕ} {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν E B m s Ξ Mf Df q α e H)
    {ρ loss lam : ℝ} (sc : NarrowClassScales p a N L ρ Ξ α e loss κ₁ m s)
    (hN : 1 ≤ N) (hL : 0 ≤ L) (hα : α ≤ lam)
    (hbudget : δ₀*L+4*lam ≤ 3*Ξ*L) :
    (2 : ℝ)^p.T a.level * N^(a.gain*L+|p.nw a.level|+4*α) ≤ (2 : ℝ)^p.T sc.level := by
  have hβ : a.gain*L ≤ Ξ*L := mul_le_mul_of_nonneg_right ha.2.2.2.2.1 hL
  have hn := (hp.level_bounds a.level ha.1).2.2.2.2.1
  simp only [zero_mul,sub_zero] at hn
  have hexp : a.gain*L+|p.nw a.level|+4*α ≤ 4*Ξ*L := by
    linarith only [hβ,hn,hα,hbudget]
  have hratio : (sc.mesh : ℝ)*(2 : ℝ)^p.T a.level = (2 : ℝ)^p.T sc.level := by
    have hh := sc.mesh_clock
    field_simp at hh
    exact hh
  calc
    _ ≤ (2 : ℝ)^p.T a.level * N^(4*Ξ*L) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN hexp) (by positivity)
    _ ≤ (2 : ℝ)^p.T a.level * (sc.mesh : ℝ) :=
      mul_le_mul_of_nonneg_left sc.mesh_gain (by positivity)
    _ = _ := by simpa only [mul_comm] using hratio

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
