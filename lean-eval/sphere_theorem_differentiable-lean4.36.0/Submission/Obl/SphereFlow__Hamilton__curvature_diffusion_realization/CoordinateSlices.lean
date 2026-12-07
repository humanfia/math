import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.CoordinateMaximum
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.Coordinates

open Set Filter Finset
open scoped Topology ContDiff
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open TensorConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Smoothness of the ordinary covariant four-tensor derivative. -/
theorem fourDerivative_contDiffOn {s : Set (ℝ × E)} (hs : UniqueDiffOn ℝ s)
    (v : ℝ × E) {B : Matrix (Fin n) (Fin n) (ℝ × E → ℝ)}
    {R : Four (Fin n) (ℝ × E → ℝ)}
    (hB : ∀ i j, ContDiffOn ℝ ∞ (B i j) s)
    (hR : ∀ i j k l, ContDiffOn ℝ ∞ (R i j k l) s) (i j k l : Fin n) :
    ContDiffOn ℝ ∞ (fourDerivative (pd s v) B R i j k l) s := by
  change ContDiffOn ℝ ∞ (fun p => fourDerivative (pd s v) B R i j k l p) s
  simp only [fourDerivative, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Finset.sum_apply]
  apply (pd_contDiffOn hs (hR i j k l) v).sub
  apply ContDiffOn.sum
  intro q _
  exact (((hB q i).mul (hR q j k l)).add ((hB q j).mul (hR i q k l))).add
    ((hB q k).mul (hR i j q l)) |>.add ((hB q l).mul (hR i j k q))

/-- Joint smoothness of the coordinate connection. -/
theorem christ_contDiffOn {s : Set (ℝ × E)} (hs : UniqueDiffOn ℝ s)
    (b : Fin n → E) {g : Fin n → Fin n → ℝ × E → ℝ}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) s)
    (hdet : ∀ p ∈ s, (Matrix.of fun a c => g a c p).det ≠ 0) (q a i : Fin n) :
    ContDiffOn ℝ ∞ (christ (fun a => pd s (0, b a)) g (invMat g) q a i) s := by
  change ContDiffOn ℝ ∞ (fun p => christ (fun a => pd s (0, b a)) g (invMat g) q a i p) s
  simp only [christ, Finset.sum_apply, Pi.mul_apply]
  apply ContDiffOn.sum
  intro k _
  exact (invMat_contDiffOn hg hdet q k).mul (chrisK_contDiffOn hs b hg a i k)

/-- Restricting the coordinate covariant Hessian to a time slice commutes with
both spatial differentiations, including the direction-slot correction. -/
theorem fourHessian_slice_on {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {U : Set E} (hU : IsOpen U) (b : Fin n → E)
    {B : Fin n → Matrix (Fin n) (Fin n) (ℝ × E → ℝ)}
    {R : Four (Fin n) (ℝ × E → ℝ)}
    (hB : ∀ a i j, ContDiffOn ℝ ∞ (B a i j) (S ×ˢ U))
    (hR : ∀ i j k l, ContDiffOn ℝ ∞ (R i j k l) (S ×ˢ U))
    {t : ℝ} (ht : t ∈ S) {y : E} (hy : y ∈ U) (a c i j k l : Fin n) :
    fourHessian (fun a f z => fderiv ℝ f z (b a))
      (fun a i j z => B a i j (t, z)) (fun i j k l z => R i j k l (t, z)) a c i j k l y =
    fourHessian (fun a => pd (S ×ˢ U) (0, b a)) B R a c i j k l (t, y) := by
  let ds := fun a => pd (S ×ˢ U) ((0 : ℝ), b a)
  let dt := fun a (f : E → ℝ) z => fderiv ℝ f z (b a)
  let Bs := fun a i j z => B a i j (t, z)
  let Rs := fun i j k l z => R i j k l (t, z)
  have hd {f : ℝ × E → ℝ} (hf : ContDiffOn ℝ ∞ f (S ×ˢ U))
      (a : Fin n) {z : E} (hz : z ∈ U) :
      dt a (fun z => f (t, z)) z = ds a f (t, z) := by
    dsimp [dt, ds, pd]
    rw [spatial_derivative_slice hU ht hz (hf.differentiableOn (by simp) _ ⟨ht, hz⟩)]
    rfl
  have hN (a i j k l : Fin n) :
      EqOn (fourDerivative (dt a) (Bs a) Rs i j k l)
        (fun z => fourDerivative (ds a) (B a) R i j k l (t, z)) U := by
    intro z hz
    simp only [fourDerivative, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Finset.sum_apply]
    rw [hd (hR i j k l) a hz]
  have hNN (a c i j k l : Fin n) :
      dt a (fourDerivative (dt c) (Bs c) Rs i j k l) y =
        ds a (fourDerivative (ds c) (B c) R i j k l) (t, y) := by
    change fderiv ℝ _ y (b a) = _
    rw [(hN c i j k l).eventuallyEq_of_mem (hU.mem_nhds hy) |>.fderiv_eq]
    exact hd (fourDerivative_contDiffOn (hS.prod hU.uniqueDiffOn) (0, b c)
      (hB c) hR i j k l) a hy
  have hdR (a i j k l : Fin n) :
      dt a (Rs i j k l) y = ds a (R i j k l) (t, y) := hd (hR i j k l) a hy
  change fourHessian dt Bs Rs a c i j k l y = fourHessian ds B R a c i j k l (t, y)
  simp only [fourHessian, fourDerivative, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    Finset.sum_apply] at hNN ⊢
  rw [hNN]
  simp only [hdR, Bs, Rs]

/-- Spatial Christoffel symbols of a metric slice agree with the jointly defined symbols. -/
theorem christ_slice_on {S : Set ℝ} {U : Set E} (hU : IsOpen U) (b : Fin n → E)
    {g : Fin n → Fin n → ℝ × E → ℝ}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) (S ×ˢ U))
    {t : ℝ} (ht : t ∈ S) {y : E} (hy : y ∈ U) (q a i : Fin n) :
    christ (fun a f z => fderiv ℝ f z (b a)) (fun i j z => g i j (t, z))
      (invMat (fun i j z => g i j (t, z))) q a i y =
    christ (fun a => pd (S ×ˢ U) (0, b a)) g (invMat g) q a i (t, y) := by
  have hd (i j a : Fin n) :
      fderiv ℝ (fun z => g i j (t, z)) y (b a) =
        pd (S ×ˢ U) (0, b a) (g i j) (t, y) := by
    rw [spatial_derivative_slice hU ht hy ((hg i j).differentiableOn (by simp) _ ⟨ht, hy⟩)]
    rfl
  simp only [christ, chrisK, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    Finset.sum_apply, invMat, hd]

/-- Local agreement of the connection coefficients gives the same coordinate Hessian. -/
theorem fourHessian_coefficient_congr {U : Set E} (hU : IsOpen U)
    (b : Fin n → E) (B B' : Fin n → Matrix (Fin n) (Fin n) (E → ℝ))
    (R : Four (Fin n) (E → ℝ))
    (hB : ∀ a i j, EqOn (B a i j) (B' a i j) U)
    {y : E} (hy : y ∈ U) (a c i j k l : Fin n) :
    fourHessian (fun a f z => fderiv ℝ f z (b a)) B R a c i j k l y =
    fourHessian (fun a f z => fderiv ℝ f z (b a)) B' R a c i j k l y := by
  let d := fun a (f : E → ℝ) z => fderiv ℝ f z (b a)
  have hN (a i j k l : Fin n) :
      EqOn (fourDerivative (d a) (B a) R i j k l)
        (fourDerivative (d a) (B' a) R i j k l) U := by
    intro z hz
    simp only [fourDerivative, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Finset.sum_apply,
      hB _ _ _ hz]
  have hNd : d a (fourDerivative (d c) (B c) R i j k l) y =
      d a (fourDerivative (d c) (B' c) R i j k l) y := by
    change fderiv ℝ _ y (b a) = fderiv ℝ _ y (b a)
    rw [(hN c i j k l).eventuallyEq_of_mem (hU.mem_nhds hy) |>.fderiv_eq]
  change fourHessian d B R a c i j k l y = fourHessian d B' R a c i j k l y
  simp only [fourHessian, fourDerivative, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    Finset.sum_apply] at hNd ⊢
  rw [hNd]
  simp only [hB _ _ _ hy]

/-- The full product-domain Christoffel Hessian equals the ordinary slice Hessian. -/
theorem christ_hessian_slice_on {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {U : Set E} (hU : IsOpen U) (b : Fin n → E)
    {g : Fin n → Fin n → ℝ × E → ℝ}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) (S ×ˢ U))
    (hdet : ∀ p ∈ S ×ˢ U, (Matrix.of fun a c => g a c p).det ≠ 0)
    {R : Four (Fin n) (ℝ × E → ℝ)}
    (hR : ∀ i j k l, ContDiffOn ℝ ∞ (R i j k l) (S ×ˢ U))
    {t : ℝ} (ht : t ∈ S) {y : E} (hy : y ∈ U) (a c i j k l : Fin n) :
    fourHessian (fun a f z => fderiv ℝ f z (b a))
      (fun a q i => christ (fun a f z => fderiv ℝ f z (b a))
        (fun i j z => g i j (t, z)) (invMat (fun i j z => g i j (t, z))) q a i)
      (fun i j k l z => R i j k l (t, z)) a c i j k l y =
    fourHessian (fun a => pd (S ×ˢ U) (0, b a))
      (fun a q i => christ (fun a => pd (S ×ˢ U) (0, b a)) g (invMat g) q a i)
      R a c i j k l (t, y) := by
  rw [← fourHessian_slice_on hS hU b
    (fun a q i => christ_contDiffOn (hS.prod hU.uniqueDiffOn) b hg hdet q a i)
    hR ht hy a c i j k l]
  apply fourHessian_coefficient_congr hU b _ _ _ _ hy
  intro a q i z hz
  exact christ_slice_on hU b hg ht hz q a i

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
