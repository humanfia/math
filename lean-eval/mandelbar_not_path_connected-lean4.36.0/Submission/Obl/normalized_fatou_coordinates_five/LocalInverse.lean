import Submission.Port.RealIrreducible
import Submission.Obl.normalized_fatou_coordinates_five.Coords

/-!
# The local inverse of `f_c^5` at the parabolic point

`Q` has a holomorphic local inverse `Qi` at `z` (inverse function theorem), so
`g⁻¹ = Qi ∘ conj` near `z`. In the coordinate at `∞`, an inverse branch `H` of a map
`G u = conj u + k + e / conj u + O(|u|⁻²)` has the expansion
`H v = conj v - conj k - conj e / conj v + O(|v|⁻²)`.
-/

open Polynomial Filter Topology Metric
open scoped ComplexConjugate

namespace Submission.Obl.normalized_fatou_coordinates_five

/-- A holomorphic local inverse of a polynomial at a point where its derivative is nonzero. -/
theorem exists_local_inverse (Q : ℂ[X]) (z : ℂ) (hq1 : Q.derivative.eval z ≠ 0) :
    ∃ (Qi : ℂ → ℂ) (ε : ℝ), 0 < ε ∧ Qi (Q.eval z) = z ∧
      (∀ v : ℂ, ‖v - Q.eval z‖ < ε → Q.eval (Qi v) = v ∧ DifferentiableAt ℂ Qi v) ∧
      Tendsto Qi (𝓝 (Q.eval z)) (𝓝 z) := by
  have hA : AnalyticAt ℂ (fun x => Q.eval x) z :=
    AnalyticOnNhd.eval_polynomial Q z (Set.mem_univ z)
  have hd : deriv (fun x => Q.eval x) z ≠ 0 := by rwa [Polynomial.deriv]
  have hAi := hA.analyticAt_localInverse hd
  set Qi := hA.hasStrictDerivAt.localInverse _ _ _ hd
  have h0 : Qi (Q.eval z) = z := HasStrictFDerivAt.localInverse_apply_image ..
  have hev : ∀ᶠ v in 𝓝 (Q.eval z), Q.eval (Qi v) = v ∧ DifferentiableAt ℂ Qi v :=
    (hA.hasStrictDerivAt.eventually_right_inverse hd).and
      (hAi.eventually_analyticAt.mono fun v hv => hv.differentiableAt)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨Qi, ε, hε, h0, fun v hv => hball (by rwa [dist_eq_norm]), ?_⟩
  have hc := hAi.continuousAt
  rw [ContinuousAt, h0] at hc
  exact hc

/-- The expansion of an inverse branch. -/
theorem inverse_approx {G H : ℂ → ℂ} {k e : ℂ} {R1 C R1' : ℝ} (hR1 : 1 ≤ R1) (hC : 0 ≤ C)
    (hG : ∀ u : ℂ, R1 ≤ ‖u‖ → ‖G u - (conj u + k + e / conj u)‖ ≤ C / ‖u‖ ^ 2)
    (hH : ∀ v : ℂ, R1' ≤ ‖v‖ → G (H v) = v ∧ R1 ≤ ‖H v‖) :
    ∃ R2 C2 : ℝ, R1' ≤ R2 ∧ 1 ≤ R2 ∧ 0 ≤ C2 ∧ ∀ v : ℂ, R2 ≤ ‖v‖ →
      ‖H v - (conj v - conj k - conj e / conj v)‖ ≤ C2 / ‖v‖ ^ 2 := by
  set K0 := ‖k‖ + ‖e‖ + C with hK0
  have hK0nn : 0 ≤ K0 := by positivity
  refine ⟨max R1' (max 1 (2 * K0)), 2 * ‖e‖ * K0 + 4 * C, le_max_left _ _,
    le_trans (le_max_left _ _) (le_max_right _ _), by positivity, fun v hv => ?_⟩
  have hv1 : R1' ≤ ‖v‖ := le_trans (le_max_left _ _) hv
  have hv2 : 1 ≤ ‖v‖ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hv
  have hv3 : 2 * K0 ≤ ‖v‖ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hv
  obtain ⟨hGH, hHR⟩ := hH v hv1
  set u := H v with hu
  have hu1 : 1 ≤ ‖u‖ := le_trans hR1 hHR
  have hupos : 0 < ‖u‖ := by linarith
  have hvpos : 0 < ‖v‖ := by linarith
  have hu0 : u ≠ 0 := norm_pos_iff.mp hupos
  have hv0 : conj v ≠ 0 := by
    rw [_root_.map_ne_zero]
    exact norm_pos_iff.mp hvpos
  set δ := G u - (conj u + k + e / conj u) with hδ
  have hδC : ‖δ‖ ≤ C / ‖u‖ ^ 2 := hG u hHR
  have hδC' : ‖δ‖ ≤ C := by
    refine le_trans hδC (div_le_self hC ?_)
    nlinarith
  have hvexp : v = conj u + k + e / conj u + δ := by
    rw [hδ, hGH]
    ring
  have hcv : conj v = u + conj k + conj e / u + conj δ := by
    rw [hvexp]
    simp only [map_add, map_div₀, Complex.conj_conj]
  have hdn : ‖u - conj v‖ ≤ K0 := by
    have hd : u - conj v = -(conj k + conj e / u + conj δ) := by
      rw [hcv]
      ring
    rw [hd, norm_neg]
    calc ‖conj k + conj e / u + conj δ‖ ≤ ‖conj k‖ + ‖conj e / u‖ + ‖conj δ‖ := norm_add₃_le
      _ = ‖k‖ + ‖e‖ / ‖u‖ + ‖δ‖ := by simp only [norm_div, Complex.norm_conj]
      _ ≤ ‖k‖ + ‖e‖ + C := by
          gcongr
          exact div_le_self (norm_nonneg _) hu1
  have hu2 : ‖v‖ / 2 ≤ ‖u‖ := by
    have h1 : ‖conj v‖ ≤ ‖u‖ + ‖u - conj v‖ := by
      calc ‖conj v‖ = ‖u - (u - conj v)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖u‖ + ‖u - conj v‖ := norm_sub_le _ _
    rw [Complex.norm_conj] at h1
    linarith
  have hk : conj k = conj v - u - conj e / u - conj δ := by
    rw [hcv]
    ring
  have hmain : u - (conj v - conj k - conj e / conj v) =
      conj e * (u - conj v) / (u * conj v) - conj δ := by
    rw [hk]
    field_simp
    ring
  rw [hmain]
  have hv2pos : 0 < ‖v‖ / 2 := by linarith
  calc ‖conj e * (u - conj v) / (u * conj v) - conj δ‖
      ≤ ‖conj e * (u - conj v) / (u * conj v)‖ + ‖conj δ‖ := norm_sub_le _ _
    _ = ‖e‖ * ‖u - conj v‖ / (‖u‖ * ‖v‖) + ‖δ‖ := by
        simp only [norm_div, norm_mul, Complex.norm_conj]
    _ ≤ ‖e‖ * K0 / (‖v‖ / 2 * ‖v‖) + C / (‖v‖ / 2) ^ 2 := by
        gcongr
        exact hδC.trans (by gcongr)
    _ = (2 * ‖e‖ * K0 + 4 * C) / ‖v‖ ^ 2 := by
        field_simp
        ring

/-- `conj ∘ kap ∘ Qi ∘ conj ∘ kapInv` is holomorphic where it is defined. -/
theorem H_diff {Qi : ℂ → ℂ} {a z : ℂ} (ha0 : a ≠ 0) {v : ℂ} (hv : v ≠ 0)
    (hQi : DifferentiableAt ℂ Qi (conj (kapInv a z v))) (hne : Qi (conj (kapInv a z v)) ≠ z) :
    DifferentiableAt ℂ (fun v => conj (kap a z (Qi (conj (kapInv a z v))))) v := by
  have heq : (fun v => conj (kap a z (Qi (conj (kapInv a z v))))) =
      ((conj ∘ kap a z ∘ conj) ∘ (conj ∘ Qi ∘ conj)) ∘ kapInv a z := by
    funext w
    simp only [Function.comp_apply, Complex.conj_conj]
  rw [heq]
  refine DifferentiableAt.comp v (DifferentiableAt.comp _ ?_ ?_) (differentiableAt_kapInv hv)
  · rw [differentiableAt_conj_conj_iff]
    simp only [Function.comp_apply, Complex.conj_conj]
    exact differentiableAt_kap ha0 hne
  · rw [differentiableAt_conj_conj_iff]
    exact hQi

end Submission.Obl.normalized_fatou_coordinates_five
