import Submission.Lib.TetrahedronLocalization.Relabelling
import Mathlib

/- Adapted from this LOT tree, o003, x0014 at dbe9e41, CapCancellation.lean. -/

/-! Cancellation of oriented tetrahedron integrals under a change of cap coordinates. -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CapCancellation

open Submission.Lib TetrahedronIntegral DiskGraphForms MeasureTheory Set TetrahedronLocalization
open private differentiable_projection pull_comp from Submission.Lib.TetrahedronLocalization.Relabelling

noncomputable section

private def totalBasis : Module.Basis (Fin 6 × Fin 3) ℝ Total :=
  (EuclideanSpace.basisFun (Fin 18) ℝ).toBasis.reindex (finProdFinEquiv (m := 6) (n := 3)).symm

private theorem basis_apply (i : Fin 6 × Fin 3) :
    totalBasis i = EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i) := by
  simp [totalBasis, Module.Basis.reindex_apply]

private theorem pull_top (A : Total [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ) (L : Total →L[ℝ] Total) :
    A.compContinuousLinearMap L totalBasis = L.det * A totalBasis := by
  change A.toAlternatingMap (L.toLinearMap ∘ totalBasis) =
    LinearMap.det L.toLinearMap * A.toAlternatingMap totalBasis
  have e := congrArg (fun W : Total [⋀^(Fin 6 × Fin 3)]→ₗ[ℝ] ℝ ↦ W (L.toLinearMap ∘ totalBasis))
    (A.toAlternatingMap.eq_smul_basis_det totalBasis)
  simpa only [smul_apply, smul_eq_mul, Module.Basis.det_comp,
    Module.Basis.det_self, one_mul, mul_one, mul_comm] using e

private def coeff (A : Total [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ) : ℝ :=
  A (fun i ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i))

private theorem coeff_change (A B : Total [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ) (L : Total →L[ℝ] Total)
    (h : A = B.compContinuousLinearMap L) : coeff A = L.det * coeff B := by
  rw [h,coeff,coeff,← (funext basis_apply)]
  exact pull_top B L

private theorem six_edge_change (a b : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ)
    (L : Total →L[ℝ] Total) (h : ∀ i, a i = (b i).compContinuousLinearMap L) :
    coeff (edgeWedge a) = L.det * coeff (edgeWedge b) :=
  coeff_change _ _ L ((congrArg edgeWedge (funext h)).trans (edgeWedge_pullback b L))

/-- The signed Jacobian of a chart change appears once in the full six-edge wedge. -/
theorem density_change {η ξ : ThreeForm PolarChart} {z w : Total} (L : Total →L[ℝ] Total)
    (h : ∀ i, pull (edgeProjection i) (interior η) z =
      (pull (edgeProjection i) (interior ξ) w).compContinuousLinearMap L) :
    density η z = L.det * density ξ w :=
  six_edge_change (fun i ↦ pull (edgeProjection i) (interior η) z)
    (fun i ↦ pull (edgeProjection i) (interior ξ) w) L h

/-- Two cap charts contribute opposite integral values if their six edge forms
match under an injective orientation-reversing change of variables. -/
theorem opposite_integrals {η ξ : ThreeForm PolarChart} {S : Set Total} (hS : MeasurableSet S)
    {F : Total → Total} {L : Total → Total →L[ℝ] Total}
    (hf : ∀ z ∈ S, HasFDerivWithinAt F (L z) S z) (hinj : InjOn F S)
    (hd : ∀ z ∈ S, (L z).det ≤ 0)
    (he : ∀ z ∈ S, ∀ i, pull (edgeProjection i) (interior η) z =
      (pull (edgeProjection i) (interior ξ) (F z)).compContinuousLinearMap (L z)) :
    (∫ z in S, density η z) + (∫ w in F '' S, density ξ w) = 0 := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hf hinj]
  have e : (∫ z in S, |(L z).det| • density ξ (F z)) = ∫ z in S, -density η z := by
    apply setIntegral_congr_fun hS
    intro z hz
    change |(L z).det| • density ξ (F z) = -density η z
    rw [density_change (L z) (he z hz), abs_of_nonpos (hd z hz), smul_eq_mul, neg_mul]
  rw [e, integral_neg, add_neg_cancel]

/-- It suffices to compare one two-point form in pair coordinates. The
induced four-point coordinate change automatically gives all six comparisons. -/
theorem opposite_integrals_of_pair_pullback {η ξ : ThreeForm PolarChart} {S : Set Total}
    (hS : MeasurableSet S) {F : Total → Total} {χ : PairChart → PairChart}
    (hf : ∀ z ∈ S, DifferentiableAt ℝ F z) (hinj : InjOn F S)
    (hd : ∀ z ∈ S, (fderiv ℝ F z).det ≤ 0)
    (hχ : ∀ z ∈ S, ∀ i, DifferentiableAt ℝ χ (edgeProjection i z))
    (hcomm : ∀ i, χ ∘ edgeProjection i = edgeProjection i ∘ F)
    (hform : ∀ z ∈ S, ∀ i, interior η (edgeProjection i z) =
      pull χ (interior ξ) (edgeProjection i z)) :
    (∫ z in S, density η z) + (∫ w in F '' S, density ξ w) = 0 := by
  apply opposite_integrals hS (fun z hz ↦ (hf z hz).hasFDerivAt.hasFDerivWithinAt) hinj hd
  intro z hz i
  change (interior η (edgeProjection i z)).compContinuousLinearMap _ = _
  rw [hform z hz i, ← pull_comp (hχ z hz i) (differentiable_projection i z), hcomm,
    pull_comp (differentiable_projection i (F z)) (hf z hz)]

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CapCancellation
