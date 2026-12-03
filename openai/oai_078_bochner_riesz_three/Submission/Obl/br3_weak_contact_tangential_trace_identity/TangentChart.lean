import Mathlib
import Submission.Obl.br3_weak_contact_tangential_trace_identity.Coordinates

/-!
# Tangent-line coordinates and the fundamental theorem along tangent lines

At a point `(i, u)` with tangent slope `p` we use the chart
`(s, t) ↦ (i + σ * s - p * t, u + t)`, `σ = ±1`: `s` is the signed transverse coordinate (its
sign `σ` picks the side of the tangent line), and `t` is the time along the tangent direction
`(-p, 1)`. The chart preserves area. If a Lipschitz potential has, almost everywhere in an
open patch, the derivative `g` in the direction `(-p, 1)`, then on almost every chart line its
increments are the integrals of `g`.
-/

namespace Submission.Obl.br3_weak_contact_tangential_trace_identity

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped NNReal Topology

/-- Tangent-line coordinates at `(i, u)`: `x.1` is the transverse coordinate (with sign `σ`),
`x.2` the time along the tangent direction `(-p, 1)`. -/
def tangentChart (i u p σ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (i + σ * x.1 - p * x.2, u + x.2)

theorem tangentChart_apply (i u p σ : ℝ) (x : ℝ × ℝ) :
    tangentChart i u p σ x = (i + σ * x.1 - p * x.2, u + x.2) := rfl

/-- Multiplication by a sign preserves Lebesgue measure on the line, after any translation. -/
theorem map_affine_sign_volume (c : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Measure.map (fun s : ℝ => c + σ * s) volume = volume := by
  rcases hσ with rfl | rfl
  · simpa only [one_mul] using (measurePreserving_add_left volume c).map_eq
  · have h := (measurePreserving_add_left volume c).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))
    simpa only [Function.comp_def, neg_one_mul] using h.map_eq

/-- The tangent chart preserves area. -/
theorem tangentChart_measurePreserving (i u p : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    MeasurePreserving (tangentChart i u p σ) volume volume := by
  have h (k : Fin 2) : MeasurePreserving
      (fun q : ℝ × ℝ => (i, u) + tangentCoordinates p k q) volume volume :=
    (measurePreserving_add_left volume (i, u)).comp (tangentCoordinates_measurePreserving p k)
  rcases hσ with rfl | rfl
  · convert h 1 using 1
    funext q
    simp only [tangentChart_apply, tangentCoordinates_apply, sideSign, show (1 : Fin 2) ≠ 0 by decide,
      ite_false, one_mul, Prod.mk_add_mk]
    congr 1
    ring
  · convert h 0 using 1
    funext q
    simp only [tangentChart_apply, tangentCoordinates_apply, sideSign, ite_true,
      neg_one_mul, Prod.mk_add_mk]
    congr 1
    ring

/-- The chart is continuous. -/
theorem continuous_tangentChart (i u p σ : ℝ) : Continuous (tangentChart i u p σ) := by
  unfold tangentChart
  fun_prop

/-- Moving along a chart line moves along the tangent direction `(-p, 1)`. -/
theorem hasDerivAt_tangentChart_line (i u p σ s t : ℝ) :
    HasDerivAt (fun t' => tangentChart i u p σ (s, t')) (-p, 1) t := by
  have h1 : HasDerivAt (fun t' : ℝ => i + σ * s - p * t') (-p) t := by
    simpa using ((hasDerivAt_id t).const_mul p).const_sub (i + σ * s)
  have h2 : HasDerivAt (fun t' : ℝ => u + t') 1 t := (hasDerivAt_id t).const_add u
  exact h1.prodMk h2

/-- Two points on a common transverse line differ by their transverse coordinates. -/
theorem dist_tangentChart_transverse (i u p : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (s t : ℝ) :
    dist (tangentChart i u p σ (s, t)) (tangentChart i u p σ (0, t)) = |s| := by
  have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  simp only [tangentChart_apply, Prod.dist_eq, Real.dist_eq, mul_zero, add_zero, sub_self,
    abs_zero]
  rw [show i + σ * s - p * t - (i - p * t) = σ * s by ring, abs_mul, hσ', one_mul]
  exact max_eq_left (abs_nonneg s)

/-- A chart line is Lipschitz. -/
theorem lipschitzWith_tangentChart_line (i u p σ s : ℝ) :
    LipschitzWith (max ‖p‖₊ 1) (fun t => tangentChart i u p σ (s, t)) := by
  have h1 : LipschitzWith ‖p‖₊ (fun t : ℝ => i + σ * s - p * t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, coe_nnnorm, Real.norm_eq_abs,
      show i + σ * s - p * x - (i + σ * s - p * y) = -(p * (x - y)) by ring, abs_neg, abs_mul]
  have h2 : LipschitzWith 1 (fun t : ℝ => u + t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [Real.dist_eq]
  exact h1.prodMk h2

/-- If a potential has the a.e. directional derivative `g` along `(-p, 1)` in a set `W`, then on
almost every transverse level `s`, at almost every time, the chart line has derivative `g`. -/
theorem ae_ae_hasDerivAt_tangentChart {Φ g : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} {i u p σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hae : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), q ∈ W →
      DifferentiableAt ℝ Φ q ∧ fderiv ℝ Φ q (-p, 1) = g q) :
    ∀ᵐ s : ℝ, ∀ᵐ t : ℝ, tangentChart i u p σ (s, t) ∈ W →
      HasDerivAt (fun t' => Φ (tangentChart i u p σ (s, t')))
        (g (tangentChart i u p σ (s, t))) t := by
  have h1 := (tangentChart_measurePreserving i u p hσ).quasiMeasurePreserving.ae hae
  rw [Measure.volume_eq_prod] at h1
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with s hs
  filter_upwards [hs] with t ht hW
  obtain ⟨hd, hfd⟩ := ht hW
  have h := hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_tangentChart_line i u p σ s t)
  rw [hfd] at h
  exact h

/-- On a good chart line staying in `W`, increments of the potential are integrals of `g`. -/
theorem tangentChart_increment_eq_integral {Φ g : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (hΦ : LipschitzWith K Φ) {W : Set (ℝ × ℝ)} {i u p σ s : ℝ}
    (hs : ∀ᵐ t : ℝ, tangentChart i u p σ (s, t) ∈ W →
      HasDerivAt (fun t' => Φ (tangentChart i u p σ (s, t')))
        (g (tangentChart i u p σ (s, t))) t)
    {t₁ t₂ : ℝ} (hW : ∀ t ∈ uIcc t₁ t₂, tangentChart i u p σ (s, t) ∈ W) :
    (∫ t in t₁..t₂, g (tangentChart i u p σ (s, t))) =
      Φ (tangentChart i u p σ (s, t₂)) - Φ (tangentChart i u p σ (s, t₁)) := by
  have hLip : LipschitzWith (K * max ‖p‖₊ 1) (fun t => Φ (tangentChart i u p σ (s, t))) :=
    hΦ.comp (lipschitzWith_tangentChart_line i u p σ s)
  have hAC := (hLip.lipschitzOnWith (s := uIcc t₁ t₂)).absolutelyContinuousOnInterval
  rw [← hAC.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hs] with t ht htI
  exact (ht (hW t (uIoc_subset_uIcc htI))).deriv.symm

end Submission.Obl.br3_weak_contact_tangential_trace_identity
