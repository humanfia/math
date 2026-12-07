import Submission.Port.RealIrreducible
import Mathlib

/-!
# A quantitative obstruction to a neutral antiholomorphic two-cycle

At a two-cycle of `conj ∘ P`, multiplier one makes the two holomorphic
slopes positive real multiples of one another, with product of norms one.
Their sum therefore has a quadratic excess above two. A small trapezoid
error for the secant of `P`, together with expansion of `P'`, contradicts
that excess unless the two points coincide.
-/

open Complex Set
open scoped ComplexConjugate

namespace Submission.Obl.localized_attachment_neutral_data

lemma neutral_slopes_norm_identity {a b : ℂ} (h : a * conj b = 1) :
    ‖a + b‖ ^ 2 = 4 + ‖a - b‖ ^ 2 := by
  have hr := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at hr
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  nlinarith

/-- The algebraic estimate behind neutral two-cycle exclusion. -/
theorem eq_of_neutral_secant_estimates {p q a b s : ℂ} {R m C : ℝ}
    (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) (hm : 0 < m) (hC : 0 ≤ C)
    (hneutral : a * conj b = 1) (hs : ‖s‖ = 1)
    (hexpand : m * ‖p - q‖ ≤ ‖a - b‖)
    (herror : ‖a + b - 2 * s‖ ≤ C * ‖p - q‖ ^ 2)
    (hgap : 4 * C + 4 * C ^ 2 * R ^ 2 < m ^ 2) : p = q := by
  by_contra hpq
  have hD : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  have hR : 0 ≤ R := (norm_nonneg p).trans hp
  have hDle : ‖p - q‖ ≤ 2 * R := by
    have := norm_sub_le p q
    linarith
  have hDsq : ‖p - q‖ ^ 2 ≤ 4 * R ^ 2 := by
    nlinarith [norm_nonneg (p - q)]
  have hsum : ‖a + b‖ ≤ 2 + C * ‖p - q‖ ^ 2 := by
    calc
      ‖a + b‖ ≤ ‖2 * s‖ + ‖a + b - 2 * s‖ := by
        simpa only [norm_sub_rev] using norm_le_norm_add_norm_sub (2 * s) (a + b)
      _ ≤ 2 + C * ‖p - q‖ ^ 2 := by
        rw [norm_mul, Complex.norm_ofNat, hs, mul_one]
        linarith
  have hid := neutral_slopes_norm_identity hneutral
  have hsum_nonneg : 0 ≤ 2 + C * ‖p - q‖ ^ 2 := by positivity
  have hsum_sq : ‖a + b‖ ^ 2 ≤ (2 + C * ‖p - q‖ ^ 2) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hsum_nonneg).mpr hsum
  have hexpand_sq : m ^ 2 * ‖p - q‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
    have h := (sq_le_sq₀ (by positivity : 0 ≤ m * ‖p - q‖)
      (norm_nonneg _)).mpr hexpand
    simpa only [mul_pow] using h
  have hmul : m ^ 2 * ‖p - q‖ ^ 2 ≤
      (4 * C + C ^ 2 * ‖p - q‖ ^ 2) * ‖p - q‖ ^ 2 := by
    nlinarith
  have hsmall : m ^ 2 ≤ 4 * C + C ^ 2 * ‖p - q‖ ^ 2 :=
    (mul_le_mul_iff_left₀ (sq_pos_of_pos hD)).mp (by simpa only [mul_comm] using hmul)
  have hlast : C ^ 2 * ‖p - q‖ ^ 2 ≤ 4 * C ^ 2 * R ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hDsq (sq_nonneg C)]
  linarith

/-- Apply the estimate to an antiholomorphic two-cycle. `d` denotes the
holomorphic slope of `P`; its derivative estimates may be obtained directly
from coefficients or from analytic bounds. -/
theorem antiholomorphic_two_cycle_eq_of_estimates {P d : ℂ → ℂ} {p q : ℂ}
    {R m C : ℝ} (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) (hm : 0 < m) (hC : 0 ≤ C)
    (hPp : P p = conj q) (hPq : P q = conj p)
    (hneutral : d p * conj (d q) = 1)
    (hexpand : m * ‖p - q‖ ≤ ‖d p - d q‖)
    (herror : ‖d p + d q - 2 * ((P p - P q) / (p - q))‖ ≤
      C * ‖p - q‖ ^ 2)
    (hgap : 4 * C + 4 * C ^ 2 * R ^ 2 < m ^ 2) : p = q := by
  by_cases hpq : p = q
  · exact hpq
  apply eq_of_neutral_secant_estimates hp hq hm hC hneutral
    (s := (P p - P q) / (p - q)) ?_ hexpand herror hgap
  rw [hPp, hPq, norm_div, ← map_sub, Complex.norm_conj, norm_sub_rev,
    div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq))]

end Submission.Obl.localized_attachment_neutral_data
