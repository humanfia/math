import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TracefreeBianchiCoordinates
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateCurvatureBounds

/-!
# Coordinate gradient bounds for the actual Ricci and curvature formulas
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- All first-derivative component bounds needed for the tracefree energy
estimate, with orthonormality required only at the evaluation point. -/
theorem coordinate_tracefree_gradient_bounds
    (d : Fin 3 → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin 3 → Fin 3 → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (φ : R →ₐ[ℝ] ℝ) (hg0 : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0) :
    let Γ := christ (fun a => ⇑(d a)) g P
    let Rc := ricci (fun a => ⇑(d a)) g P
    let S := scal (fun a => ⇑(d a)) g P
    let A := tracefreeTensor g Rc S
    let V := φ (tensorGradientSquare d Γ P A)
    (∀ m, |φ (d m S)| ≤ 18 * Real.sqrt V) ∧
    (∀ m i j, |φ (covDerivativeTwo d Γ Rc m i j)| ≤ 7 * Real.sqrt V) ∧
    (∀ m i j a b, |φ (bundleEnd2D d (fun m a b => Γ a m b) Γ m
      (fun i j a b => baseCurvature d Γ a i j b) i j a b)| ≤ 42 * Real.sqrt V) ∧
    (∑ m, φ (d m S)^2) ≤ 108*V := by
  dsimp only
  have hh := tracefree_first_derivative_bounds_at d (christ (fun a => ⇑(d a)) g P)
    g P (ricci (fun a => ⇑(d a)) g P) (scal (fun a => ⇑(d a)) g P)
    (christ_metric_compatible d g P hg hP hgP hPg)
    (coordinate_contracted_bianchi d hd g P hg hP hgP hPg) φ hg0 hP0
  refine ⟨hh.1, hh.2.1, ?_, hh.2.2⟩
  intro m i j a b
  have hc := coordinate_curvature_derivative_bound d hd g P hg hP hgP hPg φ hg0 hP0
    (by positivity) hh.2.1 m i j a b
  convert hc using 1 <;> ring

/-- The directional scalar derivative follows from the coordinate gradient
bound and the Euclidean expression for the metric at the evaluation point. -/
theorem coordinate_scalar_direction_bound
    (d : Fin 3 → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin 3 → Fin 3 → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (φ : R →ₐ[ℝ] ℝ) (hg0 : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0) (v : Fin 3 → ℝ) :
    let Γ := christ (fun a => ⇑(d a)) g P
    let S := scal (fun a => ⇑(d a)) g P
    let A := tracefreeTensor g (ricci (fun a => ⇑(d a)) g P) S
    (∑ i, v i * φ (d i S))^2 ≤
      108 * φ (tensorGradientSquare d Γ P A) * (∑ i, v i^2) := by
  dsimp only
  have hh := (coordinate_tracefree_gradient_bounds d hd g P hg hP hgP hPg φ hg0 hP0).2.2.2
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => φ (d i (scal (fun a => ⇑(d a)) g P))) v
  simp only [mul_comm (v _)]
  exact hc.trans (mul_le_mul_of_nonneg_right hh (by positivity))

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
