import Mathlib
import Submission.Obl.br3_weak_contact_tangential_trace_identity.TangentChart
import Submission.Obl.br3_weak_contact_tangential_trace_identity.ThinRectangle

/-!
# One side of the tangent line

A Lipschitz potential `Φ` with a.e. derivative `g` along `(-p, 1)` in a patch `W`, and line
derivative `H` along `(-p, 1)` at `(i, u)`: if the normalized errors `|g - G|` on the thin
rectangles `[0, α h] × [-h, h]` of the tangent chart (on one side `σ`) vanish, then `H = G`.
-/

namespace Submission.Obl.br3_weak_contact_tangential_trace_identity

open Filter Set MeasureTheory
open scoped NNReal Topology

/-- A bounded a.e.-strongly measurable function is interval integrable. -/
theorem intervalIntegrable_of_abs_le {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) (a b : ℝ) : IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := M)).mono_fun hf.restrict ?_
  refine Eventually.of_forall fun x => ?_
  simp only [Real.norm_eq_abs]
  exact (hM x).trans (le_abs_self M)

/-- The error of a transverse level of the thin rectangle. -/
noncomputable def levelError (g : ℝ × ℝ → ℝ) (i u p σ G h s : ℝ) : ℝ :=
  ∫ t in (-h)..h, |g (tangentChart i u p σ (s, t)) - G|

theorem levelError_intervalIntegrable {g : ℝ × ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ q, |g q| ≤ M) (i u p σ G : ℝ) {h : ℝ} (hh : 0 ≤ h) (a b : ℝ) :
    IntervalIntegrable (levelError g i u p σ G h) volume a b := by
  have hmeas : StronglyMeasurable (fun x : ℝ × ℝ => |g (tangentChart i u p σ x) - G|) :=
    ((hg.comp (continuous_tangentChart i u p σ).measurable).sub_const G).abs.stronglyMeasurable
  have hsm : StronglyMeasurable (levelError g i u p σ G h) := by
    have h1 := hmeas.integral_prod_right' (ν := volume.restrict (Ioc (-h) h))
    convert h1 using 1
    funext s
    simp only [levelError]
    rw [intervalIntegral.integral_of_le (by linarith)]
  apply intervalIntegrable_of_abs_le hsm.aestronglyMeasurable (M := (M + |G|) * |h - -h|)
  intro s
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t _
  rw [Real.norm_eq_abs, abs_abs]
  have := hM (tangentChart i u p σ (s, t))
  linarith [abs_sub (g (tangentChart i u p σ (s, t))) G]

/-- One side of the tangential identity. -/
theorem side_eq_of_rect {Φ g : ℝ × ℝ → ℝ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    {W : Set (ℝ × ℝ)} {i u p σ H G : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hg : Measurable g) {M : ℝ} (hM : ∀ q, |g q| ≤ M)
    (hae : ∀ᵐ q, q ∈ W → DifferentiableAt ℝ Φ q ∧ fderiv ℝ Φ q (-p, 1) = g q)
    (hW : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s, ∀ t ∈ uIcc (-h) h, tangentChart i u p σ (s, t) ∈ W)
    (hline : HasLineDerivAt ℝ Φ H (i, u) (-p, 1))
    (hrect : ∀ α : ℝ, 0 < α → Tendsto (fun h =>
      (∫ s in (0:ℝ)..α * h, ∫ t in (-h)..h, |g (tangentChart i u p σ (s, t)) - G|) /
        (2 * h * (α * h))) (𝓝[>] 0) (𝓝 0)) :
    H = G := by
  have hF : ∀ s t, |Φ (tangentChart i u p σ (s, t)) - Φ (tangentChart i u p σ (0, t))| ≤
      (K : ℝ) * |s| := by
    intro s t
    have h := hΦ.dist_le_mul (tangentChart i u p σ (s, t)) (tangentChart i u p σ (0, t))
    rwa [dist_tangentChart_transverse i u p hσ s t, Real.dist_eq] at h
  have hH : Tendsto (fun h => (Φ (tangentChart i u p σ (0, h)) -
      Φ (tangentChart i u p σ (0, -h))) / (2 * h)) (𝓝[>] 0) (𝓝 H) := by
    have hfun : (fun t => Φ (tangentChart i u p σ (0, t))) =
        fun t => Φ ((i, u) + t • (-p, 1)) := by
      funext t
      congr 1
      ext <;> simp only [tangentChart_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] <;> ring
    have h := symmetric_slope_tendsto (f := fun t => Φ (tangentChart i u p σ (0, t))) (H := H)
      (by rw [hfun]; exact hline)
    exact h
  have hslices := ae_ae_hasDerivAt_tangentChart (i := i) (u := u) hσ hae
  refine eq_of_thin_rectangles (F := fun s t => Φ (tangentChart i u p σ (s, t))) K.coe_nonneg
    hF hH (fun h s => levelError g i u p σ G h s) ?_ hrect
  filter_upwards [hW, self_mem_nhdsWithin] with h hWh hpos
  have hpos : 0 < h := hpos
  refine ⟨fun r _ => levelError_intervalIntegrable hg hM i u p σ G hpos.le 0 r, ?_⟩
  filter_upwards [hslices] with s hs
  have hI := tangentChart_increment_eq_integral hΦ hs (hWh s)
  have hint : IntervalIntegrable (fun t => g (tangentChart i u p σ (s, t))) volume (-h) h := by
    apply intervalIntegrable_of_abs_le _ (fun t => hM _)
    exact (hg.comp ((continuous_tangentChart i u p σ).comp
      (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable
  have hconst : (∫ _ in (-h)..h, G) = 2 * h * G := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp only [levelError]
  rw [← hI, ← hconst, ← intervalIntegral.integral_sub hint intervalIntegrable_const]
  exact intervalIntegral.abs_integral_le_integral_abs (by linarith)

end Submission.Obl.br3_weak_contact_tangential_trace_identity
