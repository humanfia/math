import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TensorNormGeometry

/-! Intrinsic covariant differentiation of a bilinear tensor field. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I]

/-- Covariant derivative of a bilinear field, evaluated on two local sections. -/
noncomputable def bilinearCovariantExpression
    (B : (y : M) → TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x) (Y Z : (y : M) → TangentSpace I y) : ℝ :=
  mvfderiv I (fun y => B y (Y y) (Z y)) x v -
    B x (c Y x v) (Z x) - B x (Y x) (c Z x v)

lemma bilinearCovariantExpression_tensorial_left
    (B : (y : M) → TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x)
    (hB : ∀ Y Z : (y : M) → TangentSpace I y,
      MDifferentiableAt I I.tangent (fun y => Bundle.TotalSpace.mk' E y (Y y)) x →
      MDifferentiableAt I I.tangent (fun y => Bundle.TotalSpace.mk' E y (Z y)) x →
      MDifferentiableAt I (modelWithCornersSelf ℝ ℝ) (fun y => B y (Y y) (Z y)) x)
    (Z : (y : M) → TangentSpace I y)
    (hZ : MDifferentiableAt I I.tangent (fun y => Bundle.TotalSpace.mk' E y (Z y)) x) :
    TensorialAt I E (fun Y => bilinearCovariantExpression B c x v Y Z) x := by
  constructor
  · intro f Y hf hY
    have he : (fun y => B y ((f • Y) y) (Z y)) = (fun y => f y * B y (Y y) (Z y)) := by
      funext y
      change B y (f y • Y y) (Z y) = _
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    unfold bilinearCovariantExpression
    rw [he, mvfderiv_fun_mul hf (hB Y Z hY hZ), c.isCovariantDerivativeOnUniv.leibniz hY hf]
    change _ - _ - B x (f x • Y x) (c Z x v) = _
    simp only [map_add, map_smul, add_apply, smul_apply,
      LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  · intro Y W hY hW
    have he : (fun y => B y ((Y + W) y) (Z y)) =
        (fun y => B y (Y y) (Z y) + B y (W y) (Z y)) := by
      funext y
      simp only [Pi.add_apply, map_add, LinearMap.add_apply]
    unfold bilinearCovariantExpression
    rw [he, mvfderiv_fun_add (hB Y Z hY hZ) (hB W Z hW hZ),
      c.isCovariantDerivativeOnUniv.add hY hW]
    simp only [Pi.add_apply, map_add, add_apply, LinearMap.add_apply]
    ring

lemma bilinearCovariantExpression_flip
    (B : (y : M) → TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x) (Y Z : (y : M) → TangentSpace I y) :
    bilinearCovariantExpression (fun y => (B y).flip) c x v Y Z =
      bilinearCovariantExpression B c x v Z Y := by
  simp only [bilinearCovariantExpression, LinearMap.flip_apply]
  ring

lemma bilinearCovariantExpression_tensorial_right
    (B : (y : M) → TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x)
    (hB : ∀ Y Z : (y : M) → TangentSpace I y,
      MDifferentiableAt I I.tangent (fun y => Bundle.TotalSpace.mk' E y (Y y)) x →
      MDifferentiableAt I I.tangent (fun y => Bundle.TotalSpace.mk' E y (Z y)) x →
      MDifferentiableAt I (modelWithCornersSelf ℝ ℝ) (fun y => B y (Y y) (Z y)) x)
    (Y : (y : M) → TangentSpace I y)
    (hY : MDifferentiableAt I I.tangent (fun y => Bundle.TotalSpace.mk' E y (Y y)) x) :
    TensorialAt I E (bilinearCovariantExpression B c x v Y) x := by
  have h := bilinearCovariantExpression_tensorial_left (fun y => (B y).flip) c x v
    (fun Z Y hZ hY => hB Y Z hY hZ) Y hY
  simpa only [bilinearCovariantExpression_flip] using h

/-- Differentiability of a bilinear tensor tested against differentiable sections. -/
def BilinearMDifferentiableAt
    (B : (y : M) → TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ) (x : M) : Prop :=
  ∀ Y Z : (y : M) → TangentSpace I y,
    MDifferentiableAt I I.tangent (fun y => Bundle.TotalSpace.mk' E y (Y y)) x →
    MDifferentiableAt I I.tangent (fun y => Bundle.TotalSpace.mk' E y (Z y)) x →
    MDifferentiableAt I (modelWithCornersSelf ℝ ℝ) (fun y => B y (Y y) (Z y)) x

/-- The covariant derivative at a differentiability point is trilinear. -/
noncomputable def bilinearCovariantDerivativeOf
    (B : (y : M) → TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (hB : BilinearMDifferentiableAt B x) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ where
  toFun v := ContinuousLinearMap.toLinearMap₁₂
    (TensorialAt.mkHom₂ (bilinearCovariantExpression B c x v) x
      (bilinearCovariantExpression_tensorial_left B c x v hB)
      (bilinearCovariantExpression_tensorial_right B c x v hB))
  map_add' v w := by
    ext a b
    change bilinearCovariantExpression B c x (v + w) (FiberBundle.extend E a) (FiberBundle.extend E b) =
      bilinearCovariantExpression B c x v (FiberBundle.extend E a) (FiberBundle.extend E b) +
      bilinearCovariantExpression B c x w (FiberBundle.extend E a) (FiberBundle.extend E b)
    simp only [bilinearCovariantExpression, map_add, LinearMap.add_apply]
    ring
  map_smul' r v := by
    ext a b
    change bilinearCovariantExpression B c x (r • v) (FiberBundle.extend E a) (FiberBundle.extend E b) =
      r * bilinearCovariantExpression B c x v (FiberBundle.extend E a) (FiberBundle.extend E b)
    simp only [bilinearCovariantExpression, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

lemma bilinearCovariantDerivativeOf_apply
    (B : (y : M) → TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (hB : BilinearMDifferentiableAt B x) (v : TangentSpace I x)
    (Y Z : (y : M) → TangentSpace I y)
    (hY : MDifferentiableAt I I.tangent (fun y => Bundle.TotalSpace.mk' E y (Y y)) x)
    (hZ : MDifferentiableAt I I.tangent (fun y => Bundle.TotalSpace.mk' E y (Z y)) x) :
    bilinearCovariantDerivativeOf B c x hB v (Y x) (Z x) =
      bilinearCovariantExpression B c x v Y Z :=
  TensorialAt.mkHom₂_apply
    (bilinearCovariantExpression_tensorial_left B c x v hB)
    (bilinearCovariantExpression_tensorial_right B c x v hB) hY hZ

/-- As for ordinary derivatives, use zero away from differentiability points. -/
noncomputable def bilinearCovariantDerivative
    (B : (y : M) → TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ := by
  classical
  exact if hB : BilinearMDifferentiableAt B x then bilinearCovariantDerivativeOf B c x hB else 0

lemma bilinearCovariantDerivative_apply
    (B : (y : M) → TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (hB : BilinearMDifferentiableAt B x) (v : TangentSpace I x)
    (Y Z : (y : M) → TangentSpace I y)
    (hY : MDifferentiableAt I I.tangent (fun y => Bundle.TotalSpace.mk' E y (Y y)) x)
    (hZ : MDifferentiableAt I I.tangent (fun y => Bundle.TotalSpace.mk' E y (Z y)) x) :
    bilinearCovariantDerivative B c x v (Y x) (Z x) =
      bilinearCovariantExpression B c x v Y Z := by
  classical
  simp only [bilinearCovariantDerivative, dif_pos hB]
  exact bilinearCovariantDerivativeOf_apply B c x hB v Y Z hY hZ

/-- A bilinear form represented as a tensor with two covariant slots. -/
noncomputable def TensorNorm.ofBilinear :
    (E →ₗ[ℝ] E →ₗ[ℝ] ℝ) →ₗ[ℝ] TensorNorm.Covariant (E := E) 2 where
  toFun B := ((MultilinearMap.ofSubsingletonₗ ℝ (RingHom.id ℝ) E ℝ (0 : Fin 1)).toLinearMap.comp B).uncurryLeft
  map_add' B C := by ext v; rfl
  map_smul' r B := by ext v; rfl

lemma TensorNorm.ofBilinear_apply (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (v : Fin 2 → E) :
    ofBilinear B v = B (v 0) (v 1) := rfl

/-- A trilinear form represented as a tensor with three covariant slots. -/
noncomputable def TensorNorm.ofTrilinear :
    (E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) →ₗ[ℝ] TensorNorm.Covariant (E := E) 3 where
  toFun B := (ofBilinear.comp B).uncurryLeft
  map_add' B C := by ext v; rfl
  map_smul' r B := by ext v; rfl

lemma TensorNorm.ofTrilinear_apply (B : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (v : Fin 3 → E) :
    ofTrilinear B v = B (v 0) (v 1) (v 2) := rfl

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
