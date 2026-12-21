import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.SpatialPlaneRestriction
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.BandSliceMass

/-!
The slab estimate for the SAME actual four-variable polynomials, in affine
visible/hidden slices. The affine maps may depend arbitrarily on the outer
slice parameter; there is no regularity, coefficient, or Hessian budget.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial

noncomputable section

def directionalRelativeJacobian (Q R : MvPolynomial (Fin 4) ℝ)
    (z v : Fin 4 → ℝ) : ℝ :=
  eval z (pderiv 3 Q) * (∑ i, eval z (pderiv i R) * v i) -
    eval z (pderiv 3 R) * (∑ i, eval z (pderiv i Q) * v i)

/-- Actual polynomial bands give the inverse-relative-Jacobian slab factor
after Fubini. The multiplicity constant is chosen before the outer space,
measure, affine slices, coefficients, bands and derivative cutoffs. -/
theorem uniform_spatial_band_mass (D : ℕ) :
    ∃ M : ℕ, 0 < M ∧
      ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α)
        (a v : α → Fin 4 → ℝ) (Q R : MvPolynomial (Fin 4) ℝ),
      Q.totalDegree ≤ D → R.totalDegree ≤ D →
      ∀ (S : Set (α × ℝ)) (A : Set α), MeasurableSet S → MeasurableSet A →
      S ⊆ A ×ˢ univ →
      ∀ eQ eR U V G : ℝ, 0 ≤ eQ → 0 ≤ eR → 0 ≤ U → 0 ≤ V → 0 ≤ G →
      (∀ z ∈ S, ∃ w : ℝ,
        let p := spatialPlanePoint (a z.1) (v z.1) z.2 w
        |eval p Q| ≤ eQ ∧ |eval p R| ≤ eR ∧
        |eval p (pderiv 3 Q)| ≤ U ∧ |eval p (pderiv 3 R)| ≤ V ∧
        G ≤ |directionalRelativeJacobian Q R p (v z.1)|) →
      ENNReal.ofReal G * (μ.prod volume) S ≤
        (ENNReal.ofReal U * ((M : ENNReal) * ENNReal.ofReal (2 * eR)) +
          ENNReal.ofReal V * ((M : ENNReal) * ENNReal.ofReal (2 * eQ))) * μ A := by
  obtain ⟨M, hM, hbound⟩ := uniform_band_slice_mass D
  refine ⟨M, hM, ?_⟩
  intro α _ μ a v Q R hQ hR S A hS hA hsub eQ eR U V G heQ heR hU hV hG hbands
  apply hbound μ (fun b => spatialPlaneRestriction (a b) (v b) Q)
    (fun b => spatialPlaneRestriction (a b) (v b) R)
    (fun b => (spatialPlaneRestriction_degree _ _ _).trans hQ)
    (fun b => (spatialPlaneRestriction_degree _ _ _).trans hR)
    S A hS hA hsub eQ eR U V G heQ heR hU hV hG
  intro z hz
  obtain ⟨w, hw⟩ := hbands z hz
  refine ⟨w, ?_⟩
  simpa only [bandPlaneRegion, eval_spatialPlaneRestriction,
    eval_hidden_spatialPlaneRestriction, eval_relativePlaneJacobian_spatialPlaneRestriction,
    directionalRelativeJacobian] using hw

/-- The numerical multiplicity constant is fixed by the degree alone. -/
def spatialBandMultiplicity (D : ℕ) : ℕ := (uniform_spatial_band_mass.{0} D).choose

theorem spatialBandMultiplicity_pos (D : ℕ) : 0 < spatialBandMultiplicity D :=
  (uniform_spatial_band_mass.{0} D).choose_spec.1

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
