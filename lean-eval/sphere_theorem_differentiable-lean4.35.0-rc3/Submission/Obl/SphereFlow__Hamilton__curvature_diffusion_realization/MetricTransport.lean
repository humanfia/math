import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.LinearTransport

open Set
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Raising the first index of the Ricci form gives the time-transport generator. -/
noncomputable def metricGenerator (G H : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E :=
  G.inverse.comp H

theorem metricGenerator_pairing (G H : E →L[ℝ] E →L[ℝ] ℝ)
    (hG : G.IsInvertible) (v w : E) : G (metricGenerator G H v) w = H v w := by
  change G (G.inverse (H v)) w = _
  rw [hG.self_apply_inverse]

/-- The generator cancels the derivative of the metric in two moving slots. -/
theorem metricGenerator_compatible (G H : E →L[ℝ] E →L[ℝ] ℝ)
    (hG : G.IsInvertible) (hsG : ∀ v w, G v w = G w v)
    (hsH : ∀ v w, H v w = H w v) (v w : E) :
    (-2 : ℝ) • H v w + G (metricGenerator G H v) w +
      G v (metricGenerator G H w) = 0 := by
  rw [metricGenerator_pairing G H hG, hsG v, metricGenerator_pairing G H hG, hsH w]
  simp only [smul_eq_mul]
  ring

/-- Raising an index is intrinsic: compatible coordinate changes conjugate its generator. -/
theorem metricGenerator_conjugate (G H G' H' : E →L[ℝ] E →L[ℝ] ℝ)
    (hG : G.IsInvertible) (hG' : G'.IsInvertible) (F : E ≃L[ℝ] E)
    (hmetric : ∀ v w, G (F v) (F w) = G' v w)
    (hricci : ∀ v w, H (F v) (F w) = H' v w) (v : E) :
    F (metricGenerator G' H' v) = metricGenerator G H (F v) := by
  apply hG.injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨z, rfl⟩ := F.surjective w
  rw [hmetric, metricGenerator_pairing G H hG, hricci,
    metricGenerator_pairing G' H' hG']

variable [CompleteSpace E]

theorem contDiffWithinAt_metricGenerator {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : Set X} {x : X} {k : WithTop ℕ∞}
    {G H : X → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ContDiffWithinAt ℝ k G S x) (hH : ContDiffWithinAt ℝ k H S x)
    (hinv : (G x).IsInvertible) :
    ContDiffWithinAt ℝ k (fun y => metricGenerator (G y) (H y)) S x := by
  exact (hinv.contDiffAt_map_inverse.comp_contDiffWithinAt x hG).clm_comp hH

/-- The metric-compatible transport stays orthonormal throughout a compact interval. -/
theorem metricTransport_preserves {a b : ℝ} (hab : a ≤ b)
    (A : NavierStokes.ParametricODE.Coefficient a b E)
    (G H : ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ∀ t ∈ Icc a b, HasDerivWithinAt G ((-2 : ℝ) • H t) (Icc a b) t)
    (hinv : ∀ t ∈ Icc a b, (G t).IsInvertible)
    (hsG : ∀ t ∈ Icc a b, ∀ v w, G t v w = G t w v)
    (hsH : ∀ t ∈ Icc a b, ∀ v w, H t v w = H t w v)
    (hA : ∀ t : Icc a b, A t = metricGenerator (G t) (H t))
    {t : ℝ} (ht : t ∈ Icc a b) (v w : E) :
    G t (linearTransport hab A t v) (linearTransport hab A t w) = G a v w := by
  apply linearTransport_preserves_metric hab A G (fun t => (-2 : ℝ) • H t) hG _ ht
  intro s hs x y
  rw [hA]
  exact metricGenerator_compatible (G s) (H s) (hinv s hs) (hsG s hs) (hsH s hs) x y

/-- Positive definiteness makes the metric transport onto as well as one-to-one. -/
theorem metricTransport_bijective [FiniteDimensional ℝ E] {a b : ℝ} (hab : a ≤ b)
    (A : NavierStokes.ParametricODE.Coefficient a b E)
    (G H : ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ∀ t ∈ Icc a b, HasDerivWithinAt G ((-2 : ℝ) • H t) (Icc a b) t)
    (hinv : ∀ t ∈ Icc a b, (G t).IsInvertible)
    (hsG : ∀ t ∈ Icc a b, ∀ v w, G t v w = G t w v)
    (hsH : ∀ t ∈ Icc a b, ∀ v w, H t v w = H t w v)
    (hA : ∀ t : Icc a b, A t = metricGenerator (G t) (H t))
    (hpos : ∀ v, G a v v = 0 → v = 0)
    {t : ℝ} (ht : t ∈ Icc a b) : Function.Bijective (linearTransport hab A t) := by
  apply linearTransport_bijective hab A G (fun t => (-2 : ℝ) • H t) hG _ hpos ht
  intro s hs x y
  rw [hA]
  exact metricGenerator_compatible (G s) (H s) (hinv s hs) (hsG s hs) (hsH s hs) x y

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
