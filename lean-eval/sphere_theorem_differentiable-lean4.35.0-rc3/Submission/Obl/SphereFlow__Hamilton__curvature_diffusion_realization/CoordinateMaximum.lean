import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.MatrixFields

open Set Filter Finset
open scoped Topology ContDiff Matrix
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
open Submission.Obl.SphereFlow__PIC__adapted_frame_model
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.LocAlg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Metric compatibility of the Christoffel formula, pointwise in a coordinate domain. -/
theorem christ_metric_identity (d : Fin n → (E → ℝ) → E → ℝ)
    (g P : Fin n → Fin n → E → ℝ)
    (hsymm : ∀ i j, g i j = g j i) (y : E)
    (hGP : ∀ i j, ∑ q, g i q y * P q j y = if i = j then 1 else 0)
    (a i j : Fin n) :
    d a (g i j) y =
      (∑ q, christ d g P q a i y * g q j y) +
      (∑ q, g i q y * christ d g P q a j y) := by
  have hleft : (∑ q, christ d g P q a i y * g q j y) = chrisK d g a i j y := by
    simp only [christ, Finset.sum_apply, Pi.mul_apply, sum_mul]
    rw [sum_comm]
    have he (r : Fin n) : (∑ q, P q r y * chrisK d g a i r y * g q j y) =
        (∑ q, g j q y * P q r y) * chrisK d g a i r y := by
      rw [sum_mul]
      apply sum_congr rfl
      intro q _
      rw [hsymm q j]
      ring
    simp only [he, hGP]
    simp
  have hright : (∑ q, g i q y * christ d g P q a j y) = chrisK d g a j i y := by
    simp only [christ, Finset.sum_apply, Pi.mul_apply, mul_sum]
    rw [sum_comm]
    have he (r : Fin n) : (∑ q, g i q y * (P q r y * chrisK d g a j r y)) =
        (∑ q, g i q y * P q r y) * chrisK d g a j r y := by
      rw [sum_mul]
      exact sum_congr rfl fun q _ => by ring
    simp only [he, hGP]
    simp
  rw [hleft, hright]
  simp only [chrisK, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  rw [hsymm j i]
  ring

/-- Smooth Christoffel coefficients obtained from a smooth, nonsingular metric. -/
theorem christ_spatial_smooth {U : Set E} (hU : IsOpen U) (b : Fin n → E)
    {g : Fin n → Fin n → E → ℝ} (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U)
    (hdet : ∀ y ∈ U, (Matrix.of fun i j => g i j y).det ≠ 0)
    (q a i : Fin n) : ContDiffOn ℝ ∞
      (christ (fun a f y => fderiv ℝ f y (b a)) g (invMat g) q a i) U := by
  have hd (a i j : Fin n) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (g i j) y (b a)) U :=
    (((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp (hg i j)).2).clm_apply contDiffOn_const
  change ContDiffOn ℝ ∞ (fun y => (∑ l, invMat g q l *
    chrisK (fun a f y => fderiv ℝ f y (b a)) g a i l) y) U
  simp only [Finset.sum_apply, Pi.mul_apply]
  apply ContDiffOn.sum
  intro l _
  apply (invMat_contDiffOn_of hg hdet q l).mul
  convert (((hd a i l).add (hd i a l)).sub (hd l a i)).const_smul (1 / 2 : ℝ) using 1
  funext y
  rfl

/-- The coordinate rough Laplacian is nonpositive under every supporting
functional at an orthonormal-frame maximum. -/
theorem coordinate_hessian_maximum [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) (b : Fin n → E)
    (g : Fin n → Fin n → E → ℝ) (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U)
    (hsymm : ∀ i j, g i j = g j i)
    (hdet : ∀ y ∈ U, (Matrix.of fun i j => g i j y).det ≠ 0)
    (R : Fin n → Fin n → Fin n → Fin n → E → ℝ)
    (hR : ∀ i j k l, ContDiffOn ℝ ∞ (R i j k l) U)
    (horth : ∀ i j, g i j x = if i = j then 1 else 0)
    (L : Tensor n →L[ℝ] ℝ)
    (hmax : ∀ y ∈ U, ∀ F : Fin n → Vec n,
      (∀ i j, matrixForm (fun a c => g a c y) (F i) (F j) = if i = j then 1 else 0) →
      L (pull (fun i j k l => R i j k l y) F) ≤ L (fun i j k l => R i j k l x)) :
    L (roughLaplacian (fun a c i j k l =>
      fourHessian (fun a f y => fderiv ℝ f y (b a))
        (fun a q i => christ (fun a f y => fderiv ℝ f y (b a)) g (invMat g) q a i)
        R a c i j k l x)) ≤ 0 := by
  let d := fun a (f : E → ℝ) y => fderiv ℝ f y (b a)
  let Γ := fun a q i => christ d g (invMat g) q a i
  let G := fun y => matrixForm (fun i j => g i j y)
  let A := fun a y => matrixOperator (fun q i => Γ a q i y)
  let T := fun y i j k l => R i j k l y
  have hG : ContDiffOn ℝ ∞ G U := contDiffOn_matrixForm hg
  have hA (a : Fin n) : ContDiffOn ℝ ∞ (A a) U :=
    contDiffOn_matrixOperator fun q i => christ_spatial_smooth hU b hg hdet q a i
  have hmet (a : Fin n) (y : E) (hy : y ∈ U) (v w : Vec n) :
      fderiv ℝ G y (b a) v w = G y (A a y v) w + G y v (A a y w) := by
    have hGd : DifferentiableAt ℝ G y :=
      (hG.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have he : fderiv ℝ G y (b a) = (G y).comp (A a y) + ((G y).flip.comp (A a y)).flip := by
      apply bilinear_eq_of_unit
      intro i j
      rw [← fderiv_bilinear_apply hGd]
      simp only [G, matrixForm_unit]
      have hc := christ_metric_identity d g (invMat g) hsymm y
        (sum_mul_invMat (hdet y hy)) a i j
      simpa [G, A, d, Γ, matrixForm_apply, matrixOperator_apply, unitVector, Pi.single_apply] using hc
    exact congrArg (fun B : Vec n →L[ℝ] Vec n →L[ℝ] ℝ => B v w) he
  have he := supporting_hessian_trace hU hx b G hG A hA T hR hmet
    (by simpa only [G, matrixForm_unit] using horth) L hmax
  convert he using 1
  congr 1
  ext i j k l
  simp only [roughLaplacian, fourHessian, fourDerivative, nablaIn, A, T, d, Γ,
    matrixOperator_unit, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    Pi.mul_apply, smul_eq_mul]
  apply sum_congr rfl
  intro a _
  congr 4
  funext y
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
