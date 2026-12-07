import Mathlib
import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.Profile

/-!
# Curvature extraction from the small-area coefficient

A lower bound on the isoperimetric profile is an upper bound on its curvature
coefficient. This is the scalar asymptotic step of Andrews–Bryan's Theorem 8.
-/

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound

/-- The curvature coefficient of the explicit squared Rosenau profile. -/
lemma rosenauProfile_curvature_limit {z : ℝ} (hz : 0 < z) :
    Tendsto (fun x => (x - rosenauProfile z x) / x ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (z * Real.cosh z / Real.sinh z)) := by
  have hc : ContDiff ℝ 2 (rosenauProfile z) := by
    unfold rosenauProfile
    fun_prop
  have ht := Real.taylor_tendsto (x₀ := (0 : ℝ)) convex_univ (mem_univ 0) hc.contDiffOn
  have hd : deriv (rosenauProfile z) 0 = 1 := by
    rw [(rosenauProfile_hasDerivAt z hz 0).deriv]
    simp [ne_of_gt (Real.sinh_pos_iff.mpr hz)]
  have hdd : deriv (deriv (rosenauProfile z)) 0 =
      -2 * z * Real.cosh z / Real.sinh z := by
    simpa using (rosenauProfile_hasDerivAt_deriv z hz 0).deriv
  have heval : ∀ x, taylorWithinEval (rosenauProfile z) 2 univ 0 x =
      x - (z * Real.cosh z / Real.sinh z) * x ^ 2 := by
    intro x
    norm_num [taylorWithinEval_succ, iteratedDerivWithin_univ, iteratedDeriv_succ,
      iteratedDeriv_zero, rosenauProfile_zero, hd, hdd]
    ring
  simp only [nhdsWithin_univ, sub_zero, heval] at ht
  have hlim : Tendsto (fun x : ℝ => z * Real.cosh z / Real.sinh z -
      (rosenauProfile z x - (x - z * Real.cosh z / Real.sinh z * x ^ 2)) / x ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (z * Real.cosh z / Real.sinh z - 0)) :=
    tendsto_const_nhds.sub (ht.mono_left nhdsWithin_le_nhds)
  have heq : (fun x : ℝ => z * Real.cosh z / Real.sinh z -
      (rosenauProfile z x - (x - z * Real.cosh z / Real.sinh z * x ^ 2)) / x ^ 2)
      =ᶠ[𝓝[>] (0 : ℝ)] (fun x => (x - rosenauProfile z x) / x ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    field_simp
    ring
  simpa only [sub_zero] using hlim.congr' heq

/-- An ordered pair of profiles has the reverse ordering on the quadratic
curvature coefficients in their small-area expansions. -/
theorem curvature_coefficient_le {p q : ℝ → ℝ} {K L : ℝ}
    (hp : Tendsto (fun x => (x - p x) / x ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 K))
    (hq : Tendsto (fun x => (x - q x) / x ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hle : ∀ᶠ x in 𝓝[>] (0 : ℝ), q x ≤ p x) : K ≤ L := by
  apply le_of_tendsto_of_tendsto hp hq
  filter_upwards [hle] with x hx
  exact div_le_div_of_nonneg_right (sub_le_sub_left hx x) (sq_nonneg x)

/-- Comparing with Rosenau gives an upper bound on the curvature coefficient. -/
theorem curvature_le_of_profile_comparison {p : ℝ → ℝ} {K z : ℝ} (hz : 0 < z)
    (hp : Tendsto (fun x => (x - p x) / x ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 K))
    (hle : ∀ᶠ x in 𝓝[>] (0 : ℝ), rosenauProfile z x ≤ p x) :
    K ≤ z * Real.cosh z / Real.sinh z :=
  curvature_coefficient_le hp (rosenauProfile_curvature_limit hz) hle

end Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound
