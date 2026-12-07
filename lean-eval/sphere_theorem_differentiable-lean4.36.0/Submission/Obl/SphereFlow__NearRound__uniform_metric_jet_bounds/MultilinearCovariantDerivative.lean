/- Adapted from the same proof tree, o084/x0245 at f32046e90a3ff8a7d45f4e1f0b86209debe219ba. -/
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.MultilinearDifferential

/-! Covariant differentiation of tensors with any finite number of covariant slots. -/

open Bundle FiberBundle Set Filter Function
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I]
  {ι : Type*} [Fintype ι]

/-- Smoothness of a tensor tested against differentiable local vector fields. -/
def TensorMDifferentiableAt
    (A : (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : ι => TangentSpace I y) ℝ) (x : M) : Prop :=
  ∀ Y : ι → (y : M) → TangentSpace I y,
    (∀ i, MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (Y i y)) x) →
    MDifferentiableAt I (modelWithCornersSelf ℝ ℝ) (fun y => A y (fun i => Y i y)) x

/-- The usual Leibniz formula for the covariant derivative, evaluated on local sections. -/
noncomputable def multilinearCovariantExpression
    (A : (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : ι => TangentSpace I y) ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x) (Y : ι → (y : M) → TangentSpace I y) : ℝ := by
  classical
  exact mvfderiv I (fun y => A y (fun i => Y i y)) x v -
    TensorCalculus.firstVariation (A x) (fun i => Y i x) (fun i => c (Y i) x v)

lemma applyFamily_update {J A B : Type*} [DecidableEq J] (f : A → B) (Y : J → A) (i : J) (Z : A) :
    (fun j => f (update Y i Z j)) = update (fun j => f (Y j)) i (f Z) := by
  funext j
  by_cases hji : j = i
  · subst j; simp
  · simp [hji]

lemma mdifferentiableFamily_update [DecidableEq ι]
    (Y : ι → (y : M) → TangentSpace I y) (x : M)
    (hY : ∀ j, MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (Y j y)) x)
    (i : ι) (Z : (y : M) → TangentSpace I y)
    (hZ : MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (Z y)) x) :
    ∀ j, MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (update Y i Z j y)) x := by
  intro j
  by_cases hji : j = i
  · simpa only [hji, update_self] using hZ
  · simpa only [update_of_ne hji] using hY j

lemma multilinearCovariantExpression_tensorial
    (A : (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : ι => TangentSpace I y) ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x) (hA : TensorMDifferentiableAt (I := I) A x) :
    TensorialFamilyAt (I := I) (multilinearCovariantExpression A c x v) x := by
  classical
  intro hdec Y hY i
  cases Subsingleton.elim hdec (fun a b => Classical.propDecidable (a = b))
  constructor
  · intro f Z hf hZ
    have hW := mdifferentiableFamily_update Y x hY i Z hZ
    have hs : (fun y => A y (fun j => update Y i (f • Z) j y)) =
        (fun y => f y * A y (fun j => update Y i Z j y)) := by
      funext y
      rw [applyFamily_update (fun W : (y : M) → TangentSpace I y => W y),
        applyFamily_update (fun W : (y : M) → TangentSpace I y => W y)]
      exact (A y).map_update_smul _ i (f y) (Z y)
    have hc : c (f • Z) x v = mvfderiv I f x v • Z x + f x • c Z x v := by
      rw [c.isCovariantDerivativeOnUniv.leibniz hZ hf]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
      exact add_comm _ _
    unfold multilinearCovariantExpression
    rw [hs, mvfderiv_fun_mul hf (hA _ hW)]
    rw [applyFamily_update (fun W : (y : M) → TangentSpace I y => W x),
      applyFamily_update (fun W : (y : M) → TangentSpace I y => c W x v),
      applyFamily_update (fun W : (y : M) → TangentSpace I y => W x),
      applyFamily_update (fun W : (y : M) → TangentSpace I y => c W x v), hc]
    change _ - TensorCalculus.firstVariation (A x) (update (fun j => Y j x) i (f x • Z x))
      (update (fun j => c (Y j) x v) i (mvfderiv I f x v • Z x + f x • c Z x v)) = _
    rw [TensorCalculus.firstVariation_update_smul]
    simp only [applyFamily_update (fun W : (y : M) → TangentSpace I y => W x),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  · intro Z W hZ hW
    have hYZ := mdifferentiableFamily_update Y x hY i Z hZ
    have hYW := mdifferentiableFamily_update Y x hY i W hW
    have hs : (fun y => A y (fun j => update Y i (Z+W) j y)) =
        (fun y => A y (fun j => update Y i Z j y) + A y (fun j => update Y i W j y)) := by
      funext y
      rw [applyFamily_update (fun V : (y : M) → TangentSpace I y => V y),
        applyFamily_update (fun V : (y : M) → TangentSpace I y => V y),
        applyFamily_update (fun V : (y : M) → TangentSpace I y => V y)]
      exact (A y).map_update_add _ i (Z y) (W y)
    have hc : c (Z+W) x v = c Z x v + c W x v := by
      rw [c.isCovariantDerivativeOnUniv.add hZ hW]
      rfl
    unfold multilinearCovariantExpression
    rw [hs, mvfderiv_fun_add (hA _ hYZ) (hA _ hYW)]
    simp only [applyFamily_update (fun V : (y : M) → TangentSpace I y => V x),
      applyFamily_update (fun V : (y : M) → TangentSpace I y => c V x v), hc, Pi.add_apply]
    rw [TensorCalculus.firstVariation_update_add]
    simp only [add_apply]
    ring

lemma multilinearCovariantExpression_add_direction
    (A : (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : ι => TangentSpace I y) ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v w : TangentSpace I x) (Y : ι → (y : M) → TangentSpace I y) :
    multilinearCovariantExpression A c x (v+w) Y =
      multilinearCovariantExpression A c x v Y + multilinearCovariantExpression A c x w Y := by
  classical
  have hc : (fun i => c (Y i) x (v+w)) = (fun i => c (Y i) x v) + (fun i => c (Y i) x w) := by
    funext i
    exact map_add _ _ _
  unfold multilinearCovariantExpression
  rw [map_add, hc, TensorCalculus.firstVariation_add]
  ring

lemma multilinearCovariantExpression_smul_direction
    (A : (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : ι => TangentSpace I y) ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (r : ℝ) (v : TangentSpace I x) (Y : ι → (y : M) → TangentSpace I y) :
    multilinearCovariantExpression A c x (r • v) Y = r • multilinearCovariantExpression A c x v Y := by
  classical
  have hc : (fun i => c (Y i) x (r • v)) = r • (fun i => c (Y i) x v) := by
    funext i
    exact map_smul _ _ _
  unfold multilinearCovariantExpression
  rw [map_smul, hc, TensorCalculus.firstVariation_smul]
  simp only [smul_eq_mul]
  ring

/-- Covariant differentiation adds one linear tangent argument. -/
noncomputable def multilinearCovariantDerivativeOf
    (A : (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : ι => TangentSpace I y) ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (hA : TensorMDifferentiableAt (I := I) A x) :
    TangentSpace I x →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => TangentSpace I x) ℝ where
  toFun v := tensorialMultilinearMap (multilinearCovariantExpression A c x v) x
    (multilinearCovariantExpression_tensorial A c x v hA)
  map_add' v w := by
    ext a
    exact multilinearCovariantExpression_add_direction A c x v w (fun i => FiberBundle.extend E (a i))
  map_smul' r v := by
    ext a
    exact multilinearCovariantExpression_smul_direction A c x r v (fun i => FiberBundle.extend E (a i))

lemma multilinearCovariantDerivativeOf_apply
    (A : (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : ι => TangentSpace I y) ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (hA : TensorMDifferentiableAt (I := I) A x) (v : TangentSpace I x)
    (Y : ι → (y : M) → TangentSpace I y)
    (hY : ∀ i, MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (Y i y)) x) :
    multilinearCovariantDerivativeOf A c x hA v (fun i => Y i x) =
      multilinearCovariantExpression A c x v Y :=
  tensorialMultilinearMap_apply _ x (multilinearCovariantExpression_tensorial A c x v hA) Y hY

/-- Set the covariant derivative to zero at points where the tensor is not differentiable. -/
noncomputable def multilinearCovariantDerivative
    (A : (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : ι => TangentSpace I y) ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    TangentSpace I x →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : ι => TangentSpace I x) ℝ := by
  classical
  exact if hA : TensorMDifferentiableAt (I := I) A x then multilinearCovariantDerivativeOf A c x hA else 0

lemma multilinearCovariantDerivative_apply
    (A : (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : ι => TangentSpace I y) ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (hA : TensorMDifferentiableAt (I := I) A x) (v : TangentSpace I x)
    (Y : ι → (y : M) → TangentSpace I y)
    (hY : ∀ i, MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (Y i y)) x) :
    multilinearCovariantDerivative A c x v (fun i => Y i x) =
      multilinearCovariantExpression A c x v Y := by
  classical
  rw [multilinearCovariantDerivative, dif_pos hA]
  exact multilinearCovariantDerivativeOf_apply A c x hA v Y hY

/-- The covariant derivative written as an uncurried tensor. -/
noncomputable def tensorCovariantDerivative {k : ℕ}
    (A : (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (k+1) => TangentSpace I x) ℝ :=
  (multilinearCovariantDerivative A c x).uncurryLeft

lemma tensorCovariantDerivative_apply {k : ℕ}
    (A : (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (hA : TensorMDifferentiableAt (I := I) A x) (v : TangentSpace I x)
    (Y : Fin k → (y : M) → TangentSpace I y)
    (hY : ∀ i, MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (Y i y)) x) :
    tensorCovariantDerivative A c x (Fin.cons v (fun i => Y i x)) =
      multilinearCovariantExpression A c x v Y :=
  multilinearCovariantDerivative_apply A c x hA v Y hY

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
