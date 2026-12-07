import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__quarter_pinched_pic2.Geometry

/-!
# Assembly over open components

Metrics and connections can be selected by a locally constant index. Their
smoothness, torsion, metric compatibility, and curvature identities are local,
so they are preserved by this selection. These constructions do not supply the
constant-curvature metric on any component.
-/

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Type*}

/-- Select the fibre metric using an index at each base point. -/
def selectMetric (a : M → A)
    (g : A → RiemannianMetric (TangentSpace I : M → Type _)) :
    RiemannianMetric (TangentSpace I : M → Type _) where
  inner x := (g (a x)).inner x
  symm x := (g (a x)).symm x
  pos x := (g (a x)).pos x
  continuousAt x := (g (a x)).continuousAt x
  isVonNBounded x := (g (a x)).isVonNBounded x

/-- The connection axioms are pointwise, so pointwise selection preserves them. -/
def selectConnection (a : M → A)
    (cov : A → CovariantDerivative I E (TangentSpace I : M → Type _)) :
    CovariantDerivative I E (TangentSpace I : M → Type _) where
  toFun X x := cov (a x) X x
  isCovariantDerivativeOnUniv :=
    { add := fun {X Y x} hX hY _ => (cov (a x)).isCovariantDerivativeOnUniv.add hX hY
      leibniz := fun {X f x} hX hf _ =>
        (cov (a x)).isCovariantDerivativeOnUniv.leibniz hX hf }

/-- Selection by a locally constant index preserves smooth metric tensors. -/
theorem selectMetric_contMDiff {a : M → A} (ha : IsLocallyConstant a)
    (g : A → RiemannianMetric (TangentSpace I : M → Type _))
    {n : WithTop ℕ∞}
    (hg : ∀ i, ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) n
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((g i).inner x))) :
    ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) n
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        ((selectMetric a g).inner x)) := by
  intro x
  apply (hg (a x) x).congr_of_eventuallyEq
  filter_upwards [ha.eventually_eq x] with y hy
  simp only [selectMetric, hy]

/-- Selection preserves the smoothness of pairings with smooth vector fields. -/
theorem selectMetric_pairing {a : M → A} (ha : IsLocallyConstant a)
    (g : A → RiemannianMetric (TangentSpace I : M → Type _))
    {n : WithTop ℕ∞}
    (hg : ∀ i, ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent n (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent n (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I (modelWithCornersSelf ℝ ℝ) n (fun x => (g i).inner x (X x) (Y x)))
    (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent n (fun x => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent n (fun x => TotalSpace.mk' E x (Y x))) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) n
      (fun x => (selectMetric a g).inner x (X x) (Y x)) := by
  intro x
  apply (hg (a x) X Y hX hY x).congr_of_eventuallyEq
  filter_upwards [ha.eventually_eq x] with y hy
  simp only [selectMetric, hy]


/-- A locally constant selection of smooth connections is smooth. -/
theorem selectConnection_contMDiff {a : M → A} (ha : IsLocallyConstant a)
    (cov : A → CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : ∀ i, CovariantDerivative.ContMDiffCovariantDerivative (cov i) ∞) :
    CovariantDerivative.ContMDiffCovariantDerivative (selectConnection a cov) ∞ := by
  constructor
  constructor
  intro X hX
  apply contMDiffOn_univ.mpr
  intro x
  have h := (hc (a x)).contMDiff.contMDiff hX
  apply (contMDiffOn_univ.mp h x).congr_of_eventuallyEq
  filter_upwards [ha.eventually_eq x] with y hy
  simp only [selectConnection, hy]

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Torsion is pointwise in the selected connection. -/
theorem selectConnection_torsion (a : M → A)
    (cov : A → CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    (selectConnection a cov).torsion x = (cov (a x)).torsion x := by
  ext u v
  rw [CovariantDerivative.torsion_apply_eq_extend,
    CovariantDerivative.torsion_apply_eq_extend]
  rfl

/-- Pointwise selection preserves zero torsion. -/
theorem selectConnection_torsion_zero (a : M → A)
    (cov : A → CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : ∀ i, (cov i).torsion = 0) :
    (selectConnection a cov).torsion = 0 := by
  funext x
  rw [selectConnection_torsion, hcov (a x)]

/-- Metric compatibility is preserved by locally constant selection. -/
theorem selectConnection_metricCompatible {a : M → A} (ha : IsLocallyConstant a)
    (g : A → RiemannianMetric (TangentSpace I : M → Type _))
    (cov : A → CovariantDerivative I E (TangentSpace I : M → Type _))
    (hm : ∀ i, @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk (g i)) (cov i)) :
    @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk (selectMetric a g)) (selectConnection a cov) := by
  intro X Y hX hY x v
  have heq : (fun y => (g (a y)).inner y (X y) (Y y)) =ᶠ[𝓝 x]
      (fun y => (g (a x)).inner y (X y) (Y y)) := by
    filter_upwards [ha.eventually_eq x] with y hy
    rw [hy]
  have hd : mvfderiv I (fun y => (g (a y)).inner y (X y) (Y y)) x =
      mvfderiv I (fun y => (g (a x)).inner y (X y) (Y y)) x := by
    unfold mvfderiv
    rw [heq.mfderiv_eq (I := I) (I' := modelWithCornersSelf ℝ ℝ)]
    rfl
  change mvfderiv I (fun y => (g (a y)).inner y (X y) (Y y)) x v = _
  rw [hd]
  exact hm (a x) X Y hX hY x v

/-- Curvature agrees with the selected connection because that selection is
constant on a neighborhood. Smoothness is used for the nested derivatives. -/
theorem selectConnection_curv {a : M → A} (ha : IsLocallyConstant a)
    (cov : A → CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : ∀ i, CovariantDerivative.ContMDiffCovariantDerivative (cov i) ∞)
    (X Y Z : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)))
    (hZ : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x))) (x : M) :
    LeanEval.Geometry.SphereTheorem.curv (selectConnection a cov) X Y Z x =
      LeanEval.Geometry.SphereTheorem.curv (cov (a x)) X Y Z x := by
  let := hc (a x)
  have key (U : (y : M) → TangentSpace I y)
      (hU : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (U y))) :
      cov (a x) (fun y => selectConnection a cov Z y (U y)) x =
        cov (a x) (fun y => cov (a x) Z y (U y)) x := by
    have hs :=
      (Submission.Obl.SphereFlow__quarter_pinched_pic2.smooth_cov (cov (a x)) ⟨Z, hZ⟩).clm_bundle_apply hU
    have heq : (fun y => selectConnection a cov Z y (U y)) =ᶠ[𝓝 x]
        (fun y => cov (a x) Z y (U y)) := by
      filter_upwards [ha.eventually_eq x] with y hy
      simp only [selectConnection, hy]
      rfl
    have hs' : ContMDiffAt I I.tangent ∞
        (fun y => TotalSpace.mk' E y (selectConnection a cov Z y (U y))) x := by
      apply (hs x).congr_of_eventuallyEq
      filter_upwards [heq] with y hy
      exact congrArg (TotalSpace.mk' E y) hy
    exact (cov (a x)).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hs'.mdifferentiableAt (by simp)) ((hs x).mdifferentiableAt (by simp))
      (by simp) heq
  change cov (a x) (fun y => selectConnection a cov Z y (Y y)) x (X x) -
      cov (a x) (fun y => selectConnection a cov Z y (X y)) x (Y x) -
      cov (a x) Z x (VectorField.mlieBracket I X Y x) = _
  rw [key Y hY, key X hX]
  rfl

end Submission.Obl.SphereFlow__surface_rounding
