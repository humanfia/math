-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/ProductIntegral.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.ReflectedForms
import Submission.Obl.Surgery__localizedTetrahedronTori.VertexFactors
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CapCancellation
import Mathlib.MeasureTheory.Function.Jacobian

/-! Integrate the six oriented pair forms in the Cartesian product of
the two stationary pages and the two suspended pages. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.ProductIntegral

open Submission.Lib.SurgeryVertex Submission.Lib.TetrahedronIntegral
open Submission.Lib.TetrahedronTorus
open VertexFactors MovingVertices PhysicalNormals MeasureTheory Set Function
open scoped ContDiff Manifold

noncomputable section

def layer : Fin 6 → Fin 6 := ![3,0,1,2,4,5]
abbrev tail (e : Fin 6) := LinkedSpines.owner (true,layer e)
abbrev head (e : Fin 6) := LinkedSpines.owner (false,layer e)
def sign (e : Fin 6) := orientation (tail e) * orientation (head e)

theorem prod_sign : (∏ e, sign e) = -1 := by
  norm_num [Fin.prod_univ_succ,sign,layer,LinkedSpines.owner,
    LinkedSpines.tailOwner,LinkedSpines.headOwner,orientation]

open private six_edge_change coeff from Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CapCancellation

private theorem coefficient_pull (η : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ) (D : Total →L[ℝ] Total) :
    coefficient (fun e ↦ (η e).compContinuousLinearMap D) = D.det * coefficient η := by
  change coeff (Submission.Lib.DiskGraphForms.edgeWedge _) =
    D.det * coeff (Submission.Lib.DiskGraphForms.edgeWedge η)
  exact six_edge_change _ η D (fun _ ↦ rfl)

private theorem density_coefficient (φ : ThreeForm PolarChart) (y : Total) :
    density φ y = coefficient (fun e ↦ pull (edgeProjection e) (interior φ) y) := by
  unfold density coefficient
  rfl

theorem pullback_density (φ : ThreeForm PolarChart) (V : Four) (x y : Total) (D : Total →L[ℝ] Total)
    (hr : V.Regular x)
    (he : ∀ e, (pull (edgeProjection e) (interior φ) y).compContinuousLinearMap D =
      sign e • pull (V.edgeMap e) RoundLink.linkProductForm x) :
    D.det * density φ y =
      V.a.localDensity (vertexChart x).1.1 * V.b.localDensity (vertexChart x).1.2 *
        (V.c.localDensity (vertexChart x).2.1 * V.d.localDensity (vertexChart x).2.2) := by
  let η := fun e ↦ pull (edgeProjection e) (interior φ) y
  have h : coefficient (fun e ↦ (η e).compContinuousLinearMap D) = D.det * density φ y :=
    (coefficient_pull η D).trans (congrArg (D.det * ·) (density_coefficient φ y).symm)
  rw [← h,coefficient_vertex_product V x hr _ sign he,prod_sign,neg_neg,one_mul]

theorem domain_measurable (S : Stationary) (M : Moving) : MeasurableSet (domain S M) :=
  vertexChart.measurable (((measurable_staticDomain S).prod (measurable_staticDomain S)).prod
    ((measurable_movingDomain M).prod (measurable_movingDomain M)))

def staticIntegral (S : Stationary) (F : S.Flags) (a : Bool) :=
  ∫ x in staticDomain S, S.density F a x

theorem evaluate (S : Stationary) (M : Moving) (F : Fin 2 → S.Flags) (G : Fin 2 → M.Flags)
    (a b : Bool) (φ : ThreeForm PolarChart) (Z : Total ≃ₘ[ℝ] Total) (ε : ℝ)
    (hs : ∀ x, |(fderiv ℝ Z x).det| = ε * (fderiv ℝ Z x).det)
    (he : ∀ x ∈ domain S M, ∀ e, (pull (edgeProjection e) (interior φ) (Z x)).compContinuousLinearMap
      (fderiv ℝ Z x) = sign e • pull ((four S M F G a b).edgeMap e) RoundLink.linkProductForm x) :
    (∫ y in Z '' domain S M, density φ y) = -ε *
      ((staticIntegral S (F 0) a * staticIntegral S (F 1) b) * (M.moment (G 0) * M.moment (G 1))) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (domain_measurable S M)
    (fun x _ ↦ (Z.contDiff.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) Z.injective.injOn]
  change _ = -ε * ((∫ x in staticDomain S, S.density (F 0) a x) * (∫ x in staticDomain S, S.density (F 1) b x) *
    ((∫ x in movingDomain M, M.density (G 0) x) * ∫ x in movingDomain M, M.density (G 1) x))
  rw [← vertex_product_integral,← integral_const_mul]
  apply setIntegral_congr_fun (domain_measurable S M)
  intro x hx
  have h := pullback_density φ _ x (Z x) (fderiv ℝ Z x) (regular S M F G a b hx) (he x hx)
  simp only [four,switchCircles_density,switchSpheres_density,static_density,moving_density] at h
  change |(fderiv ℝ Z x).det| * density φ (Z x) = _
  rw [hs,mul_assoc,h]
  ring

theorem switch_product (S : Stationary) (M : Moving) (F : Fin 2 → S.Flags) (G : Fin 2 → M.Flags)
    (f : Bool → Bool → ℝ) (ε : ℝ) (hε : |ε| = 1)
    (h : ∀ a b, f a b = -ε * ((staticIntegral S (F 0) a * staticIntegral S (F 1) b) *
      (M.moment (G 0) * M.moment (G 1)))) :
    |switchSum f| = |S.moment (F 0)| * |S.moment (F 1)| * |M.moment (G 0)| * |M.moment (G 1)| := by
  have e : switchSum f = -ε * (S.moment (F 0) * S.moment (F 1) *
      M.moment (G 0) * M.moment (G 1)) := by
    simp only [switchSum,h,Stationary.moment,staticIntegral,staticDomain]
    ring
  rw [e]
  simp only [abs_mul,abs_neg,hε,one_mul]

end

end Submission.Obl.Surgery__localizedTetrahedronTori.ProductIntegral
