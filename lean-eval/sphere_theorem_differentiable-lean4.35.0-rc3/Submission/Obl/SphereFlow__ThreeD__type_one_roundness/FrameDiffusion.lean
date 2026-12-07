import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.SecondOrder
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.GradientNorm
import Submission.Obl.SphereFlow__ScalarEvolution__hessian_trace_minimum
import Submission.Obl.SphereFlow__quarter_pinched_pic2.Geometry

/-! The frame diffusion operator is nonpositive at spatial maxima. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle
open scoped Manifold ContDiff
open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Differentiation along a smooth field as a derivation on smooth scalar functions. -/
noncomputable def smoothDirection (X : Fields I M) :
    Derivation ℝ (Scalars I M) (Scalars I M) where
  toFun := direction X
  map_add' := direction_add X
  map_smul' r f := by
    ext x
    change mvfderiv I (fun y => r * f y) x (X x) = r * mvfderiv I f x (X x)
    rw [mvfderiv_fun_mul mdifferentiableAt_const (f.contMDiff.mdifferentiable (by simp) x),
      mvfderiv_const]
    simp
  map_one_eq_zero' := by
    ext x
    change mvfderiv I (fun _ : M => (1 : ℝ)) x (X x) = 0
    simp [mvfderiv_const]
  leibniz' f h := by
    ext x
    change mvfderiv I (fun y => f y * h y) x (X x) =
      f x * mvfderiv I h x (X x) + h x * mvfderiv I f x (X x)
    rw [mvfderiv_fun_mul (f.contMDiff.mdifferentiable (by simp) x)
      (h.contMDiff.mdifferentiable (by simp) x)]
    rfl

theorem smoothDirection_apply (X : Fields I M) (f : Scalars I M) (x : M) :
    smoothDirection X f x = mvfderiv I f x (X x) := rfl

/-- Evaluation of the frame gradient pairing. -/
theorem frameGradientProduct_apply {n : ℕ} (e : Fin n → Fields I M)
    (f h : Scalars I M) (x : M) :
    frameGradientProduct (fun i => smoothDirection (e i)) f h x =
      ∑ i, mvfderiv I f x (e i x) * mvfderiv I h x (e i x) := by
  change (ContMDiffMap.evalRingHom x)
    (frameGradientProduct (fun i => smoothDirection (e i)) f h) = _
  simp only [frameGradientProduct, map_sum, map_mul]
  rfl

/-- The self-pairing of the scalar differential agrees with its intrinsic metric norm
when the frame is orthonormal at the point. -/
theorem frameGradientProduct_self
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (e : Fin (Module.finrank ℝ E) → Fields I M) (f : Scalars I M) (x : M)
    (he : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) :
    frameGradientProduct (fun i => smoothDirection (e i)) f f x =
      scalarGradientSq (I := I) g f x := by
  rw [frameGradientProduct_apply, scalarGradientSq,
    covectorNormSq_eq_sum (I := I) g x _ (fun i => e i x) he]
  apply Finset.sum_congr rfl
  intro i _
  change (mvfderiv I f x (e i x)) * (mvfderiv I f x (e i x)) =
    (mvfderiv I f x (e i x)) ^ 2
  ring

variable [I.Boundaryless]

/-- The scalar frame Laplacian is nonpositive at a global maximum. -/
theorem frameLaplacian_nonpos_at_max
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    [D.ContMDiffCovariantDerivative ∞] {n : ℕ} (e : Fin n → Fields I M)
    (f : Scalars I M) (x : M) (hmax : ∀ y, f y ≤ f x) :
    frameLaplacian (fun i => smoothDirection (e i))
      (fun i => smoothDirection (nabla D (e i) (e i))) f x ≤ 0 := by
  have hmin : ∀ y, (-f) x ≤ (-f) y := fun y => neg_le_neg (hmax y)
  have hnonneg : 0 ≤ frameLaplacian (fun i => smoothDirection (e i))
      (fun i => smoothDirection (nabla D (e i) (e i))) (-f) x := by
    change 0 ≤ (ContMDiffMap.evalRingHom x)
      (frameLaplacian (fun i => smoothDirection (e i))
        (fun i => smoothDirection (nabla D (e i) (e i))) (-f))
    rw [frameLaplacian_apply, map_sum]
    apply Finset.sum_nonneg
    intro i _
    exact Submission.Obl.SphereFlow__ScalarEvolution__hessian_trace_minimum.corrected_second_nonneg
      (-f).contMDiff x hmin (e i).contMDiff (D (e i) x (e i x))
  rw [map_neg] at hnonneg
  exact neg_nonneg.mp hnonneg

/-- Exact nonpositivity certificate for the Hamilton diffusion expression. -/
theorem hamilton_frame_diffusion_nonpos
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    [D.ContMDiffCovariantDerivative ∞] {n : ℕ} (e : Fin n → Fields I M)
    (S U G : Scalars I M) (K η : ℝ) (x : M)
    (hmax : ∀ y, G y + 1240 * (S y + K) * U y - η * S y ^ 3 ≤
      G x + 1240 * (S x + K) * U x - η * S x ^ 3) :
    let d := fun i => smoothDirection (e i)
    let z := fun i => smoothDirection (nabla D (e i) (e i))
    frameLaplacian d z G x + 1240 *
        ((S x + K) * frameLaplacian d z U x + U x * frameLaplacian d z S x +
          2 * frameGradientProduct d S U x) -
      η * (3 * S x ^ 2 * frameLaplacian d z S x + 6 * S x * frameGradientProduct d S S x) ≤ 0 := by
  let F : Scalars I M := G + (1240 : ℝ) • ((S + algebraMap ℝ (Scalars I M) K) * U) - η • S ^ 3
  have hmax' : ∀ y, F y ≤ F x := by
    intro y
    change G y + 1240 * ((S y + K) * U y) - η * S y ^ 3 ≤
      G x + 1240 * ((S x + K) * U x) - η * S x ^ 3
    simpa only [mul_assoc] using hmax y
  have hh := frameLaplacian_nonpos_at_max D e F x hmax'
  dsimp only [F] at hh
  rw [frameLaplacian_hamilton] at hh
  have heval (k : ℕ) : (k : Scalars I M) x = (k : ℝ) :=
    map_natCast (ContMDiffMap.evalRingHom x) k
  have hK : (algebraMap ℝ (Scalars I M) K) x = K := rfl
  simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_mul, ContMDiffMap.coe_pow, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul, hK] at hh
  have h2 : (2 : Scalars I M) x = (2 : ℝ) := heval 2
  have h3 : (3 : Scalars I M) x = (3 : ℝ) := heval 3
  have h6 : (6 : Scalars I M) x = (6 : ℝ) := heval 6
  rw [h2, h3, h6] at hh
  exact hh

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
