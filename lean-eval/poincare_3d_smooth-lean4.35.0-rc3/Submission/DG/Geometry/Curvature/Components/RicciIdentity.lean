-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/Components/Basic.lean, DifferentialGeometry/Geometry/Curvature/Components/Lowering.lean, DifferentialGeometry/Geometry/Curvature/Components/TraceOneForm.lean, DifferentialGeometry/Geometry/Curvature/Components/RicciTrace.lean, DifferentialGeometry/Geometry/Curvature/Components/LocalFrame.lean, DifferentialGeometry/Geometry/Curvature/Components/Christoffel.lean, DifferentialGeometry/Geometry/Curvature/Components/RicciIdentity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.Sections.Connection
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization
import Submission.DG.Geometry.Connection.LeviCivita.Koszul.Formula
import Submission.DG.Geometry.Coordinates.NablaComponents.Basic
import Submission.DG.Tensor.RSTensor.Coordinates.FieldComponents
import Submission.DG.Geometry.Operator.Laplacian.Rough

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/Components/Basic.lean ======
section

open DifferentialGeometry.Geometry.Curvature


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {x : M}

def slots2 (i j : Idx) : Fin 2 -> Idx :=
  fun a => if a = 0 then i else j


def slots4 (i j k l : Idx) : Fin 4 -> Idx :=
  fun a => if a = 0 then i else if a = 1 then j else if a = 2 then k else l


def ricciCompAt
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (Ric : Tensor02At (I := I) (M := M) x) (i j : Idx) : Real :=
  component0S (I := I) basis Ric (slots2 i j)


def rm04CompAt
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (Rm04 : Tensor04At (I := I) (M := M) x) (i j k l : Idx) : Real :=
  component0S (I := I) basis Rm04 (slots4 i j k l)

omit [FiniteDimensional ℝ E] [Fintype Idx] [DecidableEq Idx] in
@[simp]
theorem ricciCompAt_apply
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (Ric : Tensor02At (I := I) (M := M) x) (i j : Idx) :
    ricciCompAt (I := I) basis Ric i j =
      Ric (vec2 (basis i) (basis j)) := by
  unfold ricciCompAt component0S slots2 vec2
  congr 1
  funext a
  fin_cases a <;> simp

omit [FiniteDimensional ℝ E] [Fintype Idx] [DecidableEq Idx] in
@[simp]
theorem rm04CompAt_apply
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (Rm04 : Tensor04At (I := I) (M := M) x) (i j k l : Idx) :
    rm04CompAt (I := I) basis Rm04 i j k l =
      Rm04 (vec4 (basis i) (basis j) (basis k) (basis l)) := by
  unfold rm04CompAt component0S slots4 vec4
  congr 1
  funext a
  fin_cases a <;> simp

omit [FiniteDimensional ℝ E] in
theorem tensor0SSpace_sum_apply {ι : Type*} [Fintype ι] {s : ℕ}
    (T : ι -> Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (v : Fin s -> TangentSpace I x) :
    ((∑ i : ι, T i) v) = ∑ i : ι, (T i) v := by
  classical
  exact Tensor0SSpace.sum_apply (I := I) Finset.univ s x T v

omit [DecidableEq Idx] in
private theorem basisTensor0S_empty_eq_scalarOne
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (slots : Fin 0 -> Idx) :
    basisTensor0S (I := I) basis slots = scalarOne0S (I := I) x := by
  classical
  ext v
  have hv : v = Fin.elim0 := Subsingleton.elim _ _
  rw [hv]
  have hcomp := basisTensor0S_component (I := I) basis slots slots
  have harg : (fun a : Fin 0 => basis (slots a)) = Fin.elim0 := Subsingleton.elim _ _
  change (basisTensor0S (I := I) basis slots) (fun a : Fin 0 => basis (slots a)) = 1
    at hcomp
  rw [harg] at hcomp
  rw [show (scalarOne0S (I := I) x) Fin.elim0 = 1 by
    exact ContinuousMultilinearMap.constOfIsEmpty_apply Real
      (fun _ : Fin 0 => TangentSpace I x) 1 Fin.elim0]
  exact hcomp

omit [DecidableEq Idx] in
theorem ricciCompAt_eq_contractTrace
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (Rm13 : Tensor13At (I := I) (M := M) x) (i j : Idx) :
    ricciCompAt (I := I) basis (ricciFromRm13At (I := I) (M := M) Rm13) i j =
      componentRSField (I := I) basis
        (contractTrace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 0 2 x Rm13)
        Fin.elim0 (slots2 i j) := by
  unfold ricciCompAt componentRSField ricciFromRm13At
    component0S
  rw [basisTensor0S_empty_eq_scalarOne (I := I) basis Fin.elim0]

omit [DecidableEq Idx] in
theorem contract_trace13_component_basis
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (Rm13 : Tensor13At (I := I) (M := M) x) (i j : Idx) :
    ((contractTrace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 0 2 x Rm13)
        (scalarOne0S (I := I) x)) (vec2 (basis i) (basis j)) =
      ∑ a : Idx,
        Rm13 (dualToCotangent (I := I) (basis.coord a))
          (vec3 (basis a) (basis i) (basis j)) := by
  have : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by simp)
  let := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 0
  let := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1
  let := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2
  let := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3
  let := tensorRSBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 0 2
  let := tensorRSBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 3
  let tangentModel := tangentSpaceModelContinuousLinearEquiv (I := I) x
  let basisModel : Module.Basis Idx Real E := basis.map tangentModel.toLinearEquiv
  unfold contractTrace
  change ((modelContractTrace (𝕜 := Real) (E := E) 0 2
      (TensorRSSpace.toModel (I := I) Rm13))
      (Tensor0SSpace.toModel (I := I) (scalarOne0S (I := I) x)))
      (fun k => tangentModel (vec2 (basis i) (basis j) k)) = _
  rw [model_contract_trace_apply_basis (𝕜 := Real) (E := E) basisModel 0 2]
  refine Finset.sum_congr rfl fun a _ => ?_
  let covM : Tensor0SModel 1 Real E :=
    (continuousMultilinearCurryFin1 Real E Real).symm
      (LinearMap.toContinuousLinearMap (basisModel.coord a))
  have hinput :
      Bundle.continuousMultilinearMap.modelProduct 1 0 covM
          (ContinuousMultilinearMap.constOfIsEmpty Real (fun _ : Fin 0 => E) 1) =
        covM := by
    ext v
    rw [Bundle.continuousMultilinearMap.modelProduct_apply]
    change (basisModel.coord a) (v 0) * 1 = (basisModel.coord a) (v 0)
    ring
  simp only [modelInteriorProduct, modelTensorWithCovectorFirst, modelCovectorOfCLM,
    scalarOne0S, TensorRSSpace.toModel, Tensor0SSpace.toModel,
    tensorRSSpaceContinuousLinearEquiv]
  change (Rm13
      (Bundle.continuousMultilinearMap.modelProduct 1 0 covM
        (ContinuousMultilinearMap.constOfIsEmpty Real (fun _ : Fin 0 => E) 1)))
      (Fin.cons (basis a) (vec2 (basis i) (basis j))) =
    Rm13 (dualToCotangent (I := I) (basis.coord a)) (vec3 (basis a) (basis i) (basis j))
  have hleft :
      (Rm13
        (Bundle.continuousMultilinearMap.modelProduct 1 0 covM
          (ContinuousMultilinearMap.constOfIsEmpty Real (fun _ : Fin 0 => E) 1)))
        (Fin.cons (basis a) (vec2 (basis i) (basis j))) =
      (Rm13 covM) (Fin.cons (basis a) (vec2 (basis i) (basis j))) := by
    exact congrArg
      (fun U => (Rm13 U) (Fin.cons (basis a) (vec2 (basis i) (basis j)))) hinput
  rw [hleft]
  change (Rm13 (dualToCotangent (I := I) (basis.coord a)))
      (Fin.cons (basis a) (vec2 (basis i) (basis j))) =
    Rm13 (dualToCotangent (I := I) (basis.coord a)) (vec3 (basis a) (basis i) (basis j))
  congr 1
  funext q
  fin_cases q
  · rfl
  · rfl
  · change vec2 (basis i) (basis j) 1 = basis j
    simp [vec2, DifferentialGeometry.Geometry.Curvature.vec2]

omit [DecidableEq Idx] in
theorem ricciFromRm13At_apply_basis_trace
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (Rm13 : Tensor13At (I := I) (M := M) x)
    (Y Z : TangentSpace I x) :
    ricciFromRm13At (I := I) (M := M) Rm13 (vec2 Y Z) =
      ∑ a : Idx,
        Rm13 (dualToCotangent (I := I) (basis.coord a))
          (vec3 (basis a) Y Z) := by
  have : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by simp)
  let := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 0
  let := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1
  let := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2
  let := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3
  let := tensorRSBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 0 2
  let := tensorRSBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 3
  let tangentModel := tangentSpaceModelContinuousLinearEquiv (I := I) x
  let basisModel : Module.Basis Idx Real E := basis.map tangentModel.toLinearEquiv
  change ((contractTrace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 0 2 x Rm13)
      (scalarOne0S (I := I) x)) (vec2 Y Z) = _
  unfold contractTrace
  change ((modelContractTrace (𝕜 := Real) (E := E) 0 2
      (TensorRSSpace.toModel (I := I) Rm13))
      (Tensor0SSpace.toModel (I := I) (scalarOne0S (I := I) x)))
      (fun k => tangentModel (vec2 Y Z k)) = _
  rw [model_contract_trace_apply_basis (𝕜 := Real) (E := E) basisModel 0 2]
  refine Finset.sum_congr rfl fun a _ => ?_
  let covM : Tensor0SModel 1 Real E :=
    (continuousMultilinearCurryFin1 Real E Real).symm
      (LinearMap.toContinuousLinearMap (basisModel.coord a))
  have hinput :
      Bundle.continuousMultilinearMap.modelProduct 1 0 covM
          (ContinuousMultilinearMap.constOfIsEmpty Real (fun _ : Fin 0 => E) 1) =
        covM := by
    ext v
    rw [Bundle.continuousMultilinearMap.modelProduct_apply]
    change (basisModel.coord a) (v 0) * 1 = (basisModel.coord a) (v 0)
    ring
  simp only [modelInteriorProduct, modelTensorWithCovectorFirst, modelCovectorOfCLM,
    scalarOne0S, TensorRSSpace.toModel, Tensor0SSpace.toModel,
    tensorRSSpaceContinuousLinearEquiv]
  change (Rm13
      (Bundle.continuousMultilinearMap.modelProduct 1 0 covM
        (ContinuousMultilinearMap.constOfIsEmpty Real (fun _ : Fin 0 => E) 1)))
      (Fin.cons (basis a) (vec2 Y Z)) =
    Rm13 (dualToCotangent (I := I) (basis.coord a)) (vec3 (basis a) Y Z)
  have hleft :
      (Rm13
        (Bundle.continuousMultilinearMap.modelProduct 1 0 covM
          (ContinuousMultilinearMap.constOfIsEmpty Real (fun _ : Fin 0 => E) 1)))
        (Fin.cons (basis a) (vec2 Y Z)) =
      (Rm13 covM) (Fin.cons (basis a) (vec2 Y Z)) := by
    exact congrArg
      (fun U => (Rm13 U) (Fin.cons (basis a) (vec2 Y Z))) hinput
  rw [hleft]
  change (Rm13 (dualToCotangent (I := I) (basis.coord a)))
      (Fin.cons (basis a) (vec2 Y Z)) =
    Rm13 (dualToCotangent (I := I) (basis.coord a)) (vec3 (basis a) Y Z)
  congr 1
  funext q
  fin_cases q
  · rfl
  · rfl
  · change vec2 Y Z 1 = Z
    simp [vec2, DifferentialGeometry.Geometry.Curvature.vec2]
end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Components/Basic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/Components/Lowering.lean ======
section

open DifferentialGeometry.Geometry.Curvature


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {x : M}

def Rm04LowersRm13At
    (g : SmoothRiemannianMetric I M) (x : M)
    (Rm13 : Tensor13At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x) : Prop :=
  forall X Y Z W : TangentSpace I x,
    Rm04 (vec4 X Y Z W) =
      Rm13 (dualToCotangent (I := I) ((tangentFlatLinear (I := I) g x) W))
        (vec3 X Y Z)

theorem rm04RealizesLower
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (Rm13 : Tensor13Section (I := I) (M := M))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (hRm13 : rm13RealizesConnection (I := I) cov Rm13)
    (hLower : forall x : M,
      Rm04LowersRm13At (I := I) g x (Rm13 x) (Rm04 x)) :
    rm04RealizesConnection (I := I) g cov Rm04 := by
  intro X Y Z W x
  rw [hLower x (X x) (Y x) (Z x) (W x)]
  have h := hRm13 X Y Z x
    (dualToCotangent (I := I) ((tangentFlatLinear (I := I) g x) (W x)))
  simpa [tangentFlatLinear_apply, cotangentToDual_apply] using h

theorem rm04LowersRm13At_of_realizes
    [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (Rm13 : Tensor13Section (I := I) (M := M))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (hRm13 : rm13RealizesConnection (I := I) cov Rm13)
    (hRm04 : rm04RealizesConnection (I := I) g cov Rm04)
    (x : M) :
    Rm04LowersRm13At (I := I) g x (Rm13 x) (Rm04 x) := by
  intro X Y Z W
  obtain ⟨Wsec, hWsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := (TangentSpace I : M -> Type _))
      (n := (⊤ : ℕ∞)) x W
  obtain ⟨Xsec, hXsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := (TangentSpace I : M -> Type _))
      (n := (⊤ : ℕ∞)) x X
  obtain ⟨Ysec, hYsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := (TangentSpace I : M -> Type _))
      (n := (⊤ : ℕ∞)) x Y
  obtain ⟨Zsec, hZsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := (TangentSpace I : M -> Type _))
      (n := (⊤ : ℕ∞)) x Z
  let alpha : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x :=
    dualToCotangent (I := I) ((tangentFlatLinear (I := I) g x) W)
  have h04 := hRm04 Xsec Ysec Zsec Wsec x
  have h13 := hRm13 Xsec Ysec Zsec x alpha
  have h04' :
      Rm04 x (vec4 X Y Z W) =
        g.inner x W
          ((connectionRiemannCurvatureField (I := I) cov
            (fun p : M => Xsec p) (fun p : M => Ysec p) (fun p : M => Zsec p)) x) := by
    simpa [hWsec, hXsec, hYsec, hZsec] using h04
  have h13' :
      Rm13 x
          (dualToCotangent (I := I) ((tangentFlatLinear (I := I) g x) W))
          (vec3 X Y Z) =
        g.inner x W
          ((connectionRiemannCurvatureField (I := I) cov
            (fun p : M => Xsec p) (fun p : M => Ysec p) (fun p : M => Zsec p)) x) := by
    simpa [alpha, hXsec, hYsec, hZsec, tangentFlatLinear_apply, cotangentToDual_apply] using
      h13
  exact h04'.trans h13'.symm

def Rm13MetricSkewAt
    (g : SmoothRiemannianMetric I M) (x : M)
    (Rm13 : Tensor13At (I := I) (M := M) x) : Prop :=
  forall W X Y Z : TangentSpace I x,
    Rm13 (dualToCotangent (I := I) ((tangentFlatLinear (I := I) g x) W))
        (vec3 X Y Z) =
      -Rm13 (dualToCotangent (I := I) ((tangentFlatLinear (I := I) g x) Z))
        (vec3 X Y W)

def Rm04OutputSkewAt
    (Rm04 : Tensor04At (I := I) (M := M) x) : Prop :=
  forall X Y Z W : TangentSpace I x,
    Rm04 (vec4 X Y Z W) = -Rm04 (vec4 X Y W Z)

theorem rm13MetricSkewAt_of_rm04_outputSkew
    (g : SmoothRiemannianMetric I M)
    (Rm13 : Tensor13At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (hLower : Rm04LowersRm13At (I := I) g x Rm13 Rm04)
    (hSkew : Rm04OutputSkewAt (I := I) Rm04) :
    Rm13MetricSkewAt (I := I) g x Rm13 := by
  intro W X Y Z
  calc
    Rm13 (dualToCotangent (I := I) ((tangentFlatLinear (I := I) g x) W))
        (vec3 X Y Z)
        = Rm04 (vec4 X Y Z W) := (hLower X Y Z W).symm
    _ = -Rm04 (vec4 X Y W Z) := hSkew X Y Z W
    _ = -Rm13 (dualToCotangent (I := I) ((tangentFlatLinear (I := I) g x) Z))
        (vec3 X Y W) := by rw [hLower X Y W Z]

theorem rm13MetricSkewAt_of_realizes_outputSkew
    [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (Rm13 : Tensor13Section (I := I) (M := M))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (hRm13 : rm13RealizesConnection (I := I) cov Rm13)
    (hRm04 : rm04RealizesConnection (I := I) g cov Rm04)
    {x : M}
    (hSkew : Rm04OutputSkewAt (I := I) (Rm04 x)) :
    Rm13MetricSkewAt (I := I) g x (Rm13 x) :=
  rm13MetricSkewAt_of_rm04_outputSkew (I := I) g (Rm13 x) (Rm04 x)
    (rm04LowersRm13At_of_realizes (I := I) g cov Rm13 Rm04 hRm13 hRm04 x)
    hSkew
end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Components/Lowering.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/Components/TraceOneForm.lean ======
section

open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {x : M}

def curvatureTraceOneFormAt
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (Y : TangentSpace I x) : Real :=
  -∑ i : Idx, ∑ j : Idx,
    gInv i j * Rm13 x alpha (vec3 (basis i) Y (basis j))

def CurvatureTraceOneFormEqRicVectorAt
    (Ric : Tensor02Section (I := I) (M := M))
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (curvatureVector : TangentSpace I x) : Prop :=
  ∀ Y : TangentSpace I x,
    curvatureTraceOneFormAt (I := I) Rm13 alpha basis gInv Y =
      Ric x (vec2 Y curvatureVector)

omit [DecidableEq Idx] in
theorem curvatureActionTraceEqualsRicVectorCoord_of_tensor
    (Ric : Tensor02Section (I := I) (M := M))
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (curvatureVector : TangentSpace I x)
    (hcurv : CurvatureTraceOneFormEqRicVectorAt (I := I) Ric Rm13 alpha
      basis gInv curvatureVector) :
    CurvatureActionTraceEqualsRicGradCoord gInv
      (fun i k j => -Rm13 x alpha (vec3 (basis i) (basis k) (basis j)))
      (fun k => Ric x (vec2 (basis k) curvatureVector)) := by
  intro k
  calc
    (∑ i : Idx, ∑ j : Idx,
        gInv i j * -Rm13 x alpha (vec3 (basis i) (basis k) (basis j)))
        = curvatureTraceOneFormAt (I := I) Rm13 alpha basis gInv (basis k) := by
          unfold curvatureTraceOneFormAt
          simp_rw [mul_neg, Finset.sum_neg_distrib]
    _ = Ric x (vec2 (basis k) curvatureVector) := hcurv (basis k)

omit [FiniteDimensional ℝ E] in
theorem basis_coord_eq_sum_inv_inner
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (a : Idx) (V : TangentSpace I x) :
    basis.coord a V =
      ∑ k : Idx, gInv a k * g.inner x (basis k) V := by
  symm
  calc
    (∑ k : Idx, gInv a k * g.inner x (basis k) V)
        = ∑ k : Idx, gInv a k *
            g.inner x (basis k) (∑ j : Idx, basis.coord j V • basis j) := by
          rw [show (∑ j : Idx, basis.coord j V • basis j) = V from basis.sum_repr V]
    _ = ∑ k : Idx, ∑ j : Idx,
          gInv a k * (basis.coord j V * g.inner x (basis k) (basis j)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_sum]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul]
          simp [smul_eq_mul]
    _ = ∑ j : Idx, basis.coord j V *
          (∑ k : Idx, gInv a k * g.inner x (basis k) (basis j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
    _ = ∑ j : Idx, basis.coord j V * (if a = j then 1 else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hinv a j).1]
    _ = basis.coord a V := by
          simp

theorem rm13_dualCoord_apply_eq_sum_inv_flat
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (Rm13 : Tensor13At (I := I) (M := M) x)
    (a : Idx) (X Y Z : TangentSpace I x) :
    Rm13 (dualToCotangent (I := I) (basis.coord a)) (vec3 X Y Z) =
      ∑ k : Idx,
        gInv a k *
          Rm13 (dualToCotangent (I := I) ((tangentFlatLinear (I := I) g x) (basis k)))
            (vec3 X Y Z) := by
  have hdual :
      dualToCotangent (I := I) (basis.coord a) =
        ∑ k : Idx, gInv a k •
          dualToCotangent (I := I) ((tangentFlatLinear (I := I) g x) (basis k)) := by
    apply cotangentToDualLinear_injective (I := I) (x := x)
    ext V
    simp [tangentFlatLinear_apply,
      basis_coord_eq_sum_inv_inner (I := I) g basis gInv hinv a V]
  rw [hdual]
  rw [_root_.map_sum Rm13]
  rw [tensor0SSpace_sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  rw [Tensor0SSpace.smul_apply]
  simp [smul_eq_mul]

theorem curvatureTraceOneFormEqRicVectorAt_of_metric_dual
    (g : SmoothRiemannianMetric I M)
    (Ric : Tensor02Section (I := I) (M := M))
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (curvatureVector : TangentSpace I x)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (hRic : ricciTensorRealizesRm13Trace (I := I) Ric Rm13)
    (hSkew : Rm13MetricSkewAt (I := I) g x (Rm13 x))
    (hAlpha :
      alpha =
        dualToCotangent (I := I)
          ((tangentFlatLinear (I := I) g x) curvatureVector)) :
    CurvatureTraceOneFormEqRicVectorAt (I := I) Ric Rm13 alpha basis gInv
      curvatureVector := by
  intro Y
  unfold curvatureTraceOneFormAt
  rw [hAlpha]
  calc
    -(∑ i : Idx, ∑ j : Idx,
        gInv i j *
          Rm13 x
            (dualToCotangent (I := I)
              ((tangentFlatLinear (I := I) g x) curvatureVector))
            (vec3 (basis i) Y (basis j)))
        = ∑ i : Idx, ∑ j : Idx,
            gInv i j *
              Rm13 x
                (dualToCotangent (I := I)
                  ((tangentFlatLinear (I := I) g x) (basis j)))
                (vec3 (basis i) Y curvatureVector) := by
          have hrewrite : ∀ i j : Idx,
              Rm13 x
                (dualToCotangent (I := I)
                  ((tangentFlatLinear (I := I) g x) curvatureVector))
                (vec3 (basis i) Y (basis j)) =
              -Rm13 x
                (dualToCotangent (I := I)
                  ((tangentFlatLinear (I := I) g x) (basis j)))
                (vec3 (basis i) Y curvatureVector) := by
            intro i j
            exact hSkew curvatureVector (basis i) Y (basis j)
          simp_rw [hrewrite]
          simp_rw [mul_neg, Finset.sum_neg_distrib]
          ring
    _ = ∑ i : Idx,
          Rm13 x (dualToCotangent (I := I) (basis.coord i))
            (vec3 (basis i) Y curvatureVector) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (rm13_dualCoord_apply_eq_sum_inv_flat (I := I) g basis gInv hinv
            (Rm13 x) i (basis i) Y curvatureVector).symm
    _ = ricciFromRm13At (I := I) (M := M) (Rm13 x)
          (vec2 Y curvatureVector) := by
          rw [ricciFromRm13At_apply_basis_trace (I := I) basis (Rm13 x)
            Y curvatureVector]
    _ = Ric x (vec2 Y curvatureVector) := by
          rw [hRic x]
end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Components/TraceOneForm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/Components/RicciTrace.lean ======
section

open DifferentialGeometry.Geometry.Curvature


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {x : M}

theorem ricciFromRm13_comp_eq_rm04_trace
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (Rm13 : Tensor13At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (hLower : Rm04LowersRm13At (I := I) g x Rm13 Rm04)
    (i j : Idx) :
    ricciCompAt (I := I) basis (ricciFromRm13At (I := I) (M := M) Rm13) i j =
      ∑ a : Idx, ∑ k : Idx,
        gInv a k * rm04CompAt (I := I) basis Rm04 a i j k := by
  rw [ricciCompAt_apply]
  change ((contractTrace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 0 2 x Rm13)
      (scalarOne0S (I := I) x)) (vec2 (basis i) (basis j)) = _
  rw [contract_trace13_component_basis (I := I) basis Rm13 i j]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hdual :
      dualToCotangent (I := I) (basis.coord a) =
        ∑ k : Idx, gInv a k •
          dualToCotangent (I := I) ((tangentFlatLinear (I := I) g x) (basis k)) := by
    apply cotangentToDualLinear_injective (I := I) (x := x)
    ext V
    simp [tangentFlatLinear_apply,
      basis_coord_eq_sum_inv_inner (I := I) g basis gInv hinv a V]
  rw [hdual]
  rw [_root_.map_sum Rm13]
  rw [tensor0SSpace_sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  rw [Tensor0SSpace.smul_apply]
  simp only [smul_eq_mul]
  rw [← hLower (basis a) (basis i) (basis j) (basis k)]
  rw [rm04CompAt_apply]

theorem ricciComp_eq_rm04_trace_of_rm13
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (Ric : Tensor02At (I := I) (M := M) x)
    (Rm13 : Tensor13At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (hRic : Ric = ricciFromRm13At (I := I) (M := M) Rm13)
    (hLower : Rm04LowersRm13At (I := I) g x Rm13 Rm04)
    (i j : Idx) :
    ricciCompAt (I := I) basis Ric i j =
      ∑ a : Idx, ∑ k : Idx,
        gInv a k * rm04CompAt (I := I) basis Rm04 a i j k := by
  rw [hRic]
  exact ricciFromRm13_comp_eq_rm04_trace (I := I) g basis gInv hinv Rm13 Rm04 hLower i j

theorem ricciComp_eq_rm04_trace_of_rm13_section
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (Ric : Tensor02Section (I := I) (M := M))
    (Rm13 : Tensor13Section (I := I) (M := M))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (hRic : ricciTensorRealizesRm13Trace (I := I) Ric Rm13)
    (hLower : Rm04LowersRm13At (I := I) g x (Rm13 x) (Rm04 x))
    (i j : Idx) :
    ricciCompAt (I := I) basis (Ric x) i j =
      ∑ a : Idx, ∑ k : Idx,
        gInv a k * rm04CompAt (I := I) basis (Rm04 x) a i j k := by
  exact ricciComp_eq_rm04_trace_of_rm13 (I := I) g basis gInv hinv (Ric x) (Rm13 x)
    (Rm04 x) (hRic x) hLower i j

theorem ricci_diag_eq_sum_rm04_diag_of_orthonormal
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (Ric : Tensor02Section (I := I) (M := M))
    (Rm13 : Tensor13Section (I := I) (M := M))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (hRic : ricciTensorRealizesRm13Trace (I := I) Ric Rm13)
    (hLower : Rm04LowersRm13At (I := I) g x (Rm13 x) (Rm04 x))
    (hON : forall i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (i j : Idx) :
    Ric x (vec2 (basis i) (basis j)) =
      ∑ a, Rm04 x (vec4 (basis a) (basis i) (basis j) (basis a)) := by
  classical
  have hinv : MetricInverseInBasis (I := I) g x basis
      (fun a k => if a = k then 1 else 0) :=
    metricInverseInBasis_of_orthonormal (I := I) g basis hON
  have hcomp :=
    ricciComp_eq_rm04_trace_of_rm13_section
      (I := I) g basis (fun a k => if a = k then 1 else 0) hinv
      Ric Rm13 Rm04 hRic hLower i j
  simpa [ricciCompAt_apply, rm04CompAt_apply] using hcomp

omit [DecidableEq Idx] in
theorem ricciCompAt_eq_contractTrace_of_realizes
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (Ric : Tensor02Section (I := I) (M := M))
    (Rm13 : Tensor13Section (I := I) (M := M))
    (hRic : ricciTensorRealizesRm13Trace (I := I) Ric Rm13)
    (i j : Idx) :
    ricciCompAt (I := I) basis (Ric x) i j =
      componentRSField (I := I) basis
        (contractTrace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 0 2 x (Rm13 x))
        Fin.elim0 (slots2 i j) := by
  rw [hRic x]
  exact ricciCompAt_eq_contractTrace (I := I) basis (Rm13 x) i j

def RicciRealizesRm04FirstTraceAt
    (Ric : Tensor02At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (gInv : Idx -> Idx -> Real)
    (basis : Module.Basis Idx Real (TangentSpace I x)) : Prop :=
  forall a b : Idx,
    Ric (vec2 (basis a) (basis b)) =
      ∑ k : Idx, ∑ l : Idx,
        gInv k l * Rm04 (vec4 (basis k) (basis a) (basis b) (basis l))

omit [FiniteDimensional ℝ E] [DecidableEq Idx] in
theorem ricciSymm_of_rm04
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (Ric : Tensor02At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (hTrace : RicciRealizesRm04FirstTraceAt (I := I) Ric Rm04 gInv basis)
    (hPair : forall X Y Z W : TangentSpace I x,
      Rm04 (vec4 X Y Z W) = Rm04 (vec4 Z W X Y))
    (hOutput : Rm04OutputSkewAt (I := I) Rm04)
    (hInput : forall X Y Z W : TangentSpace I x,
      Rm04 (vec4 Y X Z W) = -Rm04 (vec4 X Y Z W))
    (hInv : forall i j : Idx, gInv i j = gInv j i)
    (a b : Idx) :
    Ric (vec2 (basis a) (basis b)) =
      Ric (vec2 (basis b) (basis a)) := by
  classical
  rw [hTrace a b, hTrace b a]
  calc
    (∑ k : Idx, ∑ l : Idx,
        gInv k l * Rm04 (vec4 (basis k) (basis a) (basis b) (basis l)))
        =
      ∑ l : Idx, ∑ k : Idx,
        gInv k l * Rm04 (vec4 (basis k) (basis a) (basis b) (basis l)) := by
          rw [Finset.sum_comm]
    _ =
      ∑ k : Idx, ∑ l : Idx,
        gInv k l * Rm04 (vec4 (basis l) (basis a) (basis b) (basis k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hInv l k]
    _ =
      ∑ k : Idx, ∑ l : Idx,
        gInv k l * Rm04 (vec4 (basis k) (basis b) (basis a) (basis l)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          have hP := hPair (basis l) (basis a) (basis b) (basis k)
          have hI := hInput (basis k) (basis b) (basis l) (basis a)
          have hO := hOutput (basis k) (basis b) (basis l) (basis a)
          rw [hP, hI, hO]
          ring

theorem ricciFirstTraceAt_of_rm13
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (Ric : Tensor02At (I := I) (M := M) x)
    (Rm13 : Tensor13At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (hRic : Ric = ricciFromRm13At (I := I) (M := M) Rm13)
    (hLower : Rm04LowersRm13At (I := I) g x Rm13 Rm04) :
    RicciRealizesRm04FirstTraceAt (I := I) Ric Rm04 gInv basis := by
  intro i j
  have hcomp := ricciComp_eq_rm04_trace_of_rm13
    (I := I) g basis gInv hinv Ric Rm13 Rm04 hRic hLower i j
  rw [ricciCompAt_apply] at hcomp
  rw [hcomp]
  simp_rw [rm04CompAt_apply]


theorem ricciFirstTraceAt_of_rm13_section
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (Ric : Tensor02Section (I := I) (M := M))
    (Rm13 : Tensor13Section (I := I) (M := M))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (hRic : ricciTensorRealizesRm13Trace (I := I) Ric Rm13)
    (hLower : Rm04LowersRm13At (I := I) g x (Rm13 x) (Rm04 x)) :
    RicciRealizesRm04FirstTraceAt (I := I) (Ric x) (Rm04 x) gInv basis := by
  exact ricciFirstTraceAt_of_rm13 (I := I) g basis gInv hinv
    (Ric x) (Rm13 x) (Rm04 x) (hRic x) hLower

def RicciRealizesRm04TraceAt
    (Ric : Tensor02At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (gInv : Idx -> Idx -> Real)
    (basis : Module.Basis Idx Real (TangentSpace I x)) : Prop :=
  forall X Y : TangentSpace I x,
    Ric (vec2 X Y) =
      ∑ k : Idx, ∑ l : Idx,
        gInv k l * Rm04 (vec4 (basis k) X Y (basis l))

def ScalarRealizesRicciTraceAt
    (scalar : Real)
    (Ric : Tensor02At (I := I) (M := M) x)
    (gInv : Idx -> Idx -> Real)
    (basis : Module.Basis Idx Real (TangentSpace I x)) : Prop :=
  scalar =
    ∑ i : Idx, ∑ j : Idx, gInv i j * Ric (vec2 (basis i) (basis j))

open scoped Classical in
omit [FiniteDimensional ℝ E] [DecidableEq Idx] in
theorem ricciComp_eq_trace_rm04
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (Ric : Tensor02At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (gInv : Idx -> Idx -> Real)
    (hRic : RicciRealizesRm04TraceAt (I := I) Ric Rm04 gInv basis)
    (i j : Idx) :
    ricciCompAt (I := I) basis Ric i j =
      ∑ k : Idx, ∑ l : Idx,
        gInv k l * rm04CompAt (I := I) basis Rm04 k i j l := by
  rw [ricciCompAt_apply]
  simp_rw [rm04CompAt_apply]
  exact hRic (basis i) (basis j)

omit [FiniteDimensional ℝ E] [DecidableEq Idx] in
theorem scalar_eq_trace_ricci
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (scalar : Real)
    (Ric : Tensor02At (I := I) (M := M) x)
    (gInv : Idx -> Idx -> Real)
    (hScalar : ScalarRealizesRicciTraceAt (I := I) scalar Ric gInv basis) :
    scalar =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * ricciCompAt (I := I) basis Ric i j := by
  rw [hScalar]
  simp_rw [ricciCompAt_apply]
end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Components/RicciTrace.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/Components/LocalFrame.lean ======
section

open DifferentialGeometry.Geometry.Curvature


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {x : M}

section LocalFrame

variable {u : Set M}

omit [Fintype Idx] [DecidableEq Idx] in
theorem ricciCompAt_eq_frame
    (Ric : Tensor02Section (I := I) (M := M))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E ∞ frame u)
    {x : M} (hx : x ∈ u) (i j : Idx) :
    ricciCompAt (I := I) (hframe.toBasisAt hx) (Ric x) i j =
      ricciComp (I := I) Ric frame x i j := by
  unfold ricciCompAt ricciComp component0S slots2 vec2
  congr 1
  funext a
  fin_cases a <;> simp [IsLocalFrameOn.toBasisAt_coe]

omit [Fintype Idx] [DecidableEq Idx] in
theorem rm04CompAt_eq_frame
    (Rm04 : Tensor04Section (I := I) (M := M))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E ∞ frame u)
    {x : M} (hx : x ∈ u) (i j k l : Idx) :
    rm04CompAt (I := I) (hframe.toBasisAt hx) (Rm04 x) i j k l =
      rm04Comp (I := I) Rm04 frame x i j k l := by
  unfold rm04CompAt rm04Comp component0S slots4 vec4
  congr 1
  funext a
  fin_cases a <;> simp [IsLocalFrameOn.toBasisAt_coe]

omit [DecidableEq Idx] in
theorem ricciTraceAt_of_frame
    (Ric : Tensor02Section (I := I) (M := M))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (gInv : InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E ∞ frame u)
    (hRic : ricciTensorRealizesRm04TraceInFrame (I := I) Ric Rm04 gInv frame)
    {x : M} (hx : x ∈ u) :
    RicciRealizesRm04TraceAt (I := I) (Ric x) (Rm04 x) (gInv x)
      (hframe.toBasisAt hx) := by
  intro X Y
  simpa [ricciTensorRealizesRm04TraceInFrame, tensor02ToField, tensor04ToField,
    IsLocalFrameOn.toBasisAt_coe] using hRic x X Y

def RicciTensorRealizesRm04FirstTraceInFrame
    (Ric : Tensor02Section (I := I) (M := M))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (gInv : InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) : Prop :=
  forall x i j,
    Ric x (vec2 (frame i x) (frame j x)) =
      ∑ k : Idx, ∑ l : Idx,
        gInv x k l * Rm04 x (vec4 (frame k x) (frame i x) (frame j x) (frame l x))

omit [DecidableEq Idx] in
theorem ricciFirstTraceAt_of_frame
    (Ric : Tensor02Section (I := I) (M := M))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (gInv : InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E ∞ frame u)
    (hRic : RicciTensorRealizesRm04FirstTraceInFrame (I := I) Ric Rm04 gInv frame)
    {x : M} (hx : x ∈ u) :
    RicciRealizesRm04FirstTraceAt (I := I) (Ric x) (Rm04 x) (gInv x)
      (hframe.toBasisAt hx) := by
  intro i j
  simpa [RicciTensorRealizesRm04FirstTraceInFrame, IsLocalFrameOn.toBasisAt_coe]
    using hRic x i j


omit [DecidableEq Idx] in
theorem ricciComp_eq_firstTrace_rm04_frame
    (Ric : Tensor02Section (I := I) (M := M))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (gInv : InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E ∞ frame u)
    (hRic : RicciTensorRealizesRm04FirstTraceInFrame (I := I) Ric Rm04 gInv frame)
    {x : M} (hx : x ∈ u) (i j : Idx) :
    ricciCompAt (I := I) (hframe.toBasisAt hx) (Ric x) i j =
      ∑ k : Idx, ∑ l : Idx,
        gInv x k l *
          rm04CompAt (I := I) (hframe.toBasisAt hx) (Rm04 x) k i j l := by
  have hAt := ricciFirstTraceAt_of_frame
    (I := I) Ric Rm04 gInv frame hframe hRic hx
  rw [ricciCompAt_apply]
  simp_rw [rm04CompAt_apply]
  exact hAt i j

omit [DecidableEq Idx] in
theorem scalarTraceAt_of_frame
    (scalar : M -> Real)
    (Ric : Tensor02Section (I := I) (M := M))
    (gInv : InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E ∞ frame u)
    (hScalar : scalarSectionRealizesRicciTraceInFrame (I := I) scalar Ric gInv frame)
    {x : M} (hx : x ∈ u) :
    ScalarRealizesRicciTraceAt (I := I) (scalar x) (Ric x) (gInv x)
      (hframe.toBasisAt hx) := by
  simpa [ScalarRealizesRicciTraceAt, scalarSectionRealizesRicciTraceInFrame,
    tensor02ToField, IsLocalFrameOn.toBasisAt_coe] using hScalar x

omit [DecidableEq Idx] in
theorem ricciComp_eq_trace_rm04_frame
    (Ric : Tensor02Section (I := I) (M := M))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (gInv : InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E ∞ frame u)
    (hRic : ricciTensorRealizesRm04TraceInFrame (I := I) Ric Rm04 gInv frame)
    {x : M} (hx : x ∈ u) (i j : Idx) :
    ricciCompAt (I := I) (hframe.toBasisAt hx) (Ric x) i j =
      ∑ k : Idx, ∑ l : Idx,
        gInv x k l *
          rm04CompAt (I := I) (hframe.toBasisAt hx) (Rm04 x) k i j l := by
  exact ricciComp_eq_trace_rm04 (I := I) (hframe.toBasisAt hx) (Ric x) (Rm04 x)
    (gInv x) (ricciTraceAt_of_frame (I := I) Ric Rm04 gInv frame hframe hRic hx) i j

omit [DecidableEq Idx] in
theorem scalar_eq_trace_ricci_frame
    (scalar : M -> Real)
    (Ric : Tensor02Section (I := I) (M := M))
    (gInv : InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E ∞ frame u)
    (hScalar : scalarSectionRealizesRicciTraceInFrame (I := I) scalar Ric gInv frame)
    {x : M} (hx : x ∈ u) :
    scalar x =
      ∑ i : Idx, ∑ j : Idx,
        gInv x i j * ricciCompAt (I := I) (hframe.toBasisAt hx) (Ric x) i j := by
  exact scalar_eq_trace_ricci (I := I) (hframe.toBasisAt hx) (scalar x) (Ric x)
    (gInv x) (scalarTraceAt_of_frame (I := I) scalar Ric gInv frame hframe hScalar hx)

end LocalFrame
end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Components/LocalFrame.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/Components/Christoffel.lean ======
section

open DifferentialGeometry.Geometry.Curvature


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {x : M}

section CoordinateChristoffelCurvature

open DifferentialGeometry.Tensor.Coordinates

def christoffelCoordAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (i j k : CoordinateIdx (𝕜 := Real) E) : Real :=
  christoffelSymbolInFrame cov (coordinateFrameAt (I := I) x₀)
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x₀ i j k


def christoffelCoordFun
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (i j k : CoordinateIdx (𝕜 := Real) E) (x : M) : Real :=
  christoffelSymbolInFrame cov (coordinateFrameAt (I := I) x₀)
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x i j k


def christoffelCoordDerivAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (dir i j k : CoordinateIdx (𝕜 := Real) E) : Real :=
  mvfderiv (I := I) (christoffelCoordFun (I := I) cov x₀ i j k) x₀
    (coordinateFrameAt (I := I) x₀ dir x₀)

def christoffelCurvCoeffAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (i k j m : CoordinateIdx (𝕜 := Real) E) : Real :=
  christoffelCoordDerivAt (I := I) cov x₀ i k j m -
    christoffelCoordDerivAt (I := I) cov x₀ k i j m +
    (∑ a : CoordinateIdx (𝕜 := Real) E,
      christoffelCoordAt (I := I) cov x₀ k j a *
        christoffelCoordAt (I := I) cov x₀ i a m) -
    (∑ a : CoordinateIdx (𝕜 := Real) E,
      christoffelCoordAt (I := I) cov x₀ i j a *
        christoffelCoordAt (I := I) cov x₀ k a m)

def christoffelRicciCoeffAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (i j : CoordinateIdx (𝕜 := Real) E) : Real :=
  ∑ k : CoordinateIdx (𝕜 := Real) E,
    christoffelCurvCoeffAt (I := I) cov x₀ k i j k

theorem christoffelRicciCoeffAt_eq
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (i j : CoordinateIdx (𝕜 := Real) E) :
    christoffelRicciCoeffAt (I := I) cov x₀ i j =
      (∑ k : CoordinateIdx (𝕜 := Real) E,
        christoffelCoordDerivAt (I := I) cov x₀ k i j k) -
      (∑ k : CoordinateIdx (𝕜 := Real) E,
        christoffelCoordDerivAt (I := I) cov x₀ i k j k) +
      (∑ k : CoordinateIdx (𝕜 := Real) E,
        ∑ a : CoordinateIdx (𝕜 := Real) E,
          christoffelCoordAt (I := I) cov x₀ i j a *
            christoffelCoordAt (I := I) cov x₀ k a k) -
      (∑ k : CoordinateIdx (𝕜 := Real) E,
        ∑ a : CoordinateIdx (𝕜 := Real) E,
          christoffelCoordAt (I := I) cov x₀ k j a *
            christoffelCoordAt (I := I) cov x₀ i a k) := by
  classical
  simp [christoffelRicciCoeffAt, christoffelCurvCoeffAt,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

def ConnectionCurvatureCoordAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) : Prop :=
  ∀ i k j : CoordinateIdx (𝕜 := Real) E,
    (connectionRiemannCurvatureField (I := I) cov
      (coordinateFrameAt (I := I) x₀ i)
      (coordinateFrameAt (I := I) x₀ k)
      (coordinateFrameAt (I := I) x₀ j)) x₀ =
        ∑ m : CoordinateIdx (𝕜 := Real) E,
          christoffelCurvCoeffAt (I := I) cov x₀ i k j m •
            coordinateFrameAt (I := I) x₀ m x₀


omit [FiniteDimensional ℝ E] in
private theorem covariantDerivative_finset_sum
    {ι : Type*} (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (t : Finset ι) (σ : ι -> (x : M) -> TangentSpace I x)
    {x : M} (v : TangentSpace I x)
    (hσ : ∀ i, MDiffAt (T% (σ i)) x) :
    (cov (t.sum σ) x) v = t.sum (fun i => (cov (σ i) x) v) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp [cov.isCovariantDerivativeOnUniv.zero]
  | insert i t hit ih =>
      have hσi : MDiffAt (T% (σ i)) x := hσ i
      have hsum : MDiffAt (T% (t.sum σ)) x := by
        have hsum_raw := MDifferentiableAt.sum_section (s := t) (t := σ)
          (fun i _ => hσ i)
        simpa using hsum_raw
      calc
        (cov ((insert i t).sum σ) x) v
            = (cov (σ i + t.sum σ) x) v := by
              simp [Finset.sum_insert, hit]
        _ = ((cov (σ i) x + cov (t.sum σ) x) v) := by
              rw [cov.isCovariantDerivativeOnUniv.add hσi hsum]
        _ = (cov (σ i) x) v + (cov (t.sum σ) x) v := by
              simp
        _ = (insert i t).sum (fun j => (cov (σ j) x) v) := by
              rw [ih]
              simp [Finset.sum_insert, hit]

private theorem covariantDerivative_coordFrame_coeff
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (V : (x : M) -> TangentSpace I x)
    (i m : CoordinateIdx (𝕜 := Real) E)
    (hV : MDiffAt (T% V) x₀)
    (hcoeff : ∀ a : CoordinateIdx (𝕜 := Real) E,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M =>
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀).coeff a p (V p)) x₀) :
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀).coeff m x₀
        ((cov V x₀) (coordinateFrameAt (I := I) x₀ i x₀)) =
      mvfderiv (I := I)
        (fun p : M =>
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀).coeff m p (V p)) x₀
        (coordinateFrameAt (I := I) x₀ i x₀) +
        ∑ a : CoordinateIdx (𝕜 := Real) E,
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀).coeff a x₀ (V x₀) *
            christoffelCoordAt (I := I) cov x₀ i a m := by
  classical
  let frame := coordinateFrameAt (I := I) x₀
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x₀
  let z : CoordinateIdx (𝕜 := Real) E -> M -> Real :=
    fun a p => hframe.coeff a p (V p)
  let term : CoordinateIdx (𝕜 := Real) E -> (p : M) -> TangentSpace I p :=
    fun a => z a • frame a
  have hx₀ : x₀ ∈ coordinateFrameSet (I := I) x₀ :=
    coordinateFrameAt_mem (I := I) x₀
  have hframe_mdiff (a : CoordinateIdx (𝕜 := Real) E) :
      MDiffAt (T% (frame a)) x₀ :=
    coordinateFrameAt_mdifferentiableAt (I := I) x₀ a
  have hterm_diff (a : CoordinateIdx (𝕜 := Real) E) : MDiffAt (T% (term a)) x₀ := by
    exact (hcoeff a).smul_section (hframe_mdiff a)
  have hsum_diff : MDiffAt
      (T% ((Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)).sum term)) x₀ := by
    simpa using MDifferentiableAt.sum_section
      (s := (Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E))) (t := term)
      (fun a _ => hterm_diff a)
  have hV_ev :
      V =ᶠ[nhds x₀]
        fun p : M => ∑ a : CoordinateIdx (𝕜 := Real) E, z a p • frame a p := by
    filter_upwards
      [(coordinateFrameSet_open (I := I) x₀).mem_nhds hx₀] with p hp
    change V p = ∑ a, hframe.coeff a p (V p) • frame a p
    exact hframe.coeff_sum_eq V hp
  have hcov_congr :
      cov V x₀ = cov ((Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)).sum term) x₀ :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hV hsum_diff
      (by simp) (by
        filter_upwards [hV_ev] with p hp
        calc
          V p = ∑ a, z a p • frame a p := hp
          _ = ∑ a, (z a • frame a) p := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rfl
          _ = ((Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)).sum term) p := by
            rw [Finset.sum_apply])
  have hcov_sum :
      (cov V x₀) (frame i x₀) =
        ∑ a : CoordinateIdx (𝕜 := Real) E,
          (mvfderiv (I := I) (z a) x₀ (frame i x₀) • frame a x₀ +
            z a x₀ • (cov (frame a) x₀) (frame i x₀)) := by
    calc
      (cov V x₀) (frame i x₀)
          = (cov ((Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)).sum term) x₀)
              (frame i x₀) := by
            rw [hcov_congr]
      _ = ∑ a : CoordinateIdx (𝕜 := Real) E, (cov (term a) x₀) (frame i x₀) := by
            exact covariantDerivative_finset_sum (I := I) cov
              (Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)) term (frame i x₀) hterm_diff
      _ = ∑ a : CoordinateIdx (𝕜 := Real) E,
            (mvfderiv (I := I) (z a) x₀ (frame i x₀) • frame a x₀ +
              z a x₀ • (cov (frame a) x₀) (frame i x₀)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hleib := congr($(cov.isCovariantDerivativeOnUniv.leibniz
              (σ := frame a) (g := z a) (x := x₀)
              (hframe_mdiff a) (hcoeff a)) (frame i x₀))
            simpa [term, z, Pi.smul_apply, add_comm] using hleib
  rw [hcov_sum]
  rw [map_sum]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [Finset.sum_add_distrib]
  have hdiag :
      (∑ a : CoordinateIdx (𝕜 := Real) E,
          mvfderiv (I := I) (z a) x₀ (frame i x₀) *
            hframe.coeff m x₀ (frame a x₀)) =
        mvfderiv (I := I) (z m) x₀ (frame i x₀) := by
    have hcoeff_frame (a : CoordinateIdx (𝕜 := Real) E) :
        hframe.coeff m x₀ (frame a x₀) = if a = m then 1 else 0 := by
      rw [coordinateFrameAt_coeff_eq_toBasis_coord (I := I) x₀ (frame a x₀) m]
      rw [show frame a x₀ = coordinateFrameAtToBasis (I := I) x₀ a by
        simp [frame]]
      change ((coordinateFrameAtToBasis (I := I) x₀).repr
          ((coordinateFrameAtToBasis (I := I) x₀) a)) m =
        if a = m then 1 else 0
      by_cases ham : a = m
      · subst ham
        have hb := congrArg (fun f => f a)
          (Module.Basis.repr_self (coordinateFrameAtToBasis (I := I) x₀) a)
        simpa [coordinateFrameAt_toBasis_apply] using hb
      · have hb := congrArg (fun f => f m)
          (Module.Basis.repr_self (coordinateFrameAtToBasis (I := I) x₀) a)
        simpa [coordinateFrameAt_toBasis_apply, Finsupp.single_apply, ham] using hb
    rw [show
      (∑ a : CoordinateIdx (𝕜 := Real) E,
          mvfderiv (I := I) (z a) x₀ (frame i x₀) *
            hframe.coeff m x₀ (frame a x₀)) =
        ∑ a : CoordinateIdx (𝕜 := Real) E,
          (if a = m then mvfderiv (I := I) (z m) x₀ (frame i x₀) else 0) by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hcoeff_frame a]
        by_cases ham : a = m
        · subst ham
          simp
        · simp [ham]]
    simp
  have hconn :
      (∑ a : CoordinateIdx (𝕜 := Real) E,
          z a x₀ * hframe.coeff m x₀ ((cov (frame a) x₀) (frame i x₀))) =
        ∑ a : CoordinateIdx (𝕜 := Real) E,
          hframe.coeff a x₀ (V x₀) * christoffelCoordAt (I := I) cov x₀ i a m := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [z, christoffelCoordAt, frame]
  rw [hdiag, hconn]


private theorem coordinateFrame_covariantDeriv_contMDiffAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (x₀ : M) (k j : CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
      (fun p : M =>
        (⟨p, (cov (coordinateFrameAt (I := I) x₀ j) p)
          (coordinateFrameAt (I := I) x₀ k p)⟩ :
          TotalSpace E (TangentSpace I : M -> Type _))) x₀ := by
  let u := coordinateFrameSet (I := I) x₀
  let frame := coordinateFrameAt (I := I) x₀
  have hu : IsOpen u := coordinateFrameSet_open (I := I) x₀
  have hx₀ : x₀ ∈ u := coordinateFrameAt_mem (I := I) x₀
  have hframe_j :
      CMDiff[u] ((∞ : WithTop ℕ∞) + 1) (T% (frame j)) := by
    exact ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffOn j).of_le
      (by simp)
  have hcov_j :
      ContMDiffOn I (I.prod 𝓘(Real, E →L[Real] E)) (∞ : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, cov (frame j) p⟩ :
            TotalSpace (E →L[Real] E)
              (fun p : M => TangentSpace I p →L[Real] TangentSpace I p)))
        u := by
    simpa [u, frame] using (hcov hu).contMDiff hframe_j
  have hframe_k :
      CMDiff[u] (∞ : WithTop ℕ∞) (T% (frame k)) :=
    ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffOn k).of_le
      (by simp)
  have hW_on :
      ContMDiffOn I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, (cov (frame j) p) (frame k p)⟩ :
            TotalSpace E (TangentSpace I : M -> Type _)))
        u := by
    simpa [frame] using hcov_j.clm_bundle_apply hframe_k
  simpa [u, frame] using (hW_on x₀ hx₀).contMDiffAt (hu.mem_nhds hx₀)

private theorem coordinateFrame_covariantDeriv_mdiffAt_one
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (x₀ : M) (k j : CoordinateIdx (𝕜 := Real) E) :
    MDiffAt
      (T% (fun p : M =>
        (cov (coordinateFrameAt (I := I) x₀ j) p)
          (coordinateFrameAt (I := I) x₀ k p))) x₀ := by
  let u := coordinateFrameSet (I := I) x₀
  let frame := coordinateFrameAt (I := I) x₀
  have hu : IsOpen u := coordinateFrameSet_open (I := I) x₀
  have hx₀ : x₀ ∈ u := coordinateFrameAt_mem (I := I) x₀
  have hframe_j :
      CMDiff[u] ((1 : WithTop ℕ∞) + 1) (T% (frame j)) := by
    exact ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffOn j).of_le
      (by
        change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hcov_j :
      ContMDiffOn I (I.prod 𝓘(Real, E →L[Real] E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, cov (frame j) p⟩ :
            TotalSpace (E →L[Real] E)
              (fun p : M => TangentSpace I p →L[Real] TangentSpace I p)))
        u := by
    simpa [u, frame] using (hcov hu).contMDiff hframe_j
  have hframe_k :
      CMDiff[u] (1 : WithTop ℕ∞) (T% (frame k)) :=
    ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffOn k).of_le
      (by norm_num)
  have hW_on :
      ContMDiffOn I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, (cov (frame j) p) (frame k p)⟩ :
          TotalSpace E (TangentSpace I : M -> Type _)))
        u := by
    simpa [frame] using hcov_j.clm_bundle_apply hframe_k
  exact ((hW_on x₀ hx₀).contMDiffAt (hu.mem_nhds hx₀)).mdifferentiableAt
    (by norm_num)

theorem christoffelCoordFun_mdiffAt_one
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (x₀ : M) (i j k : CoordinateIdx (𝕜 := Real) E) :
    MDifferentiableAt I 𝓘(Real, Real)
      (christoffelCoordFun (I := I) cov x₀ i j k) x₀ := by
  let e := coordinateTrivializationAt (I := I) x₀
  let b := Module.finBasis Real E
  let frame := coordinateFrameAt (I := I) x₀
  let Z : (x : M) -> TangentSpace I x :=
    fun p => (cov (frame j) p) (frame i p)
  have hx : x₀ ∈ e.baseSet := by
    simp [e, coordinateTrivializationAt]
  have hZ : MDiffAt (T% Z) x₀ := by
    simpa [Z, frame] using
      coordinateFrame_covariantDeriv_mdiffAt_one (I := I) cov hcov x₀ i j
  have hcoeff :=
    mdifferentiableAt_localFrameCoeff
      (I := I) (e := e) (b := b) hx hZ k
  change MDifferentiableAt I 𝓘(Real, Real)
    (fun x => (Trivialization.localFrameCoeff I
      (trivializationAt E (TangentSpace I) x₀) (Module.finBasis ℝ E) k x)
      ((cov (coordinateFrameAt (I := I) x₀ j) x)
        (coordinateFrameAt (I := I) x₀ i x))) x₀
  exact hcoeff

private theorem coordinateFrame_coeff_contMDiffAt_of_contMDiffAt
    (Z : (x : M) -> TangentSpace I x) {x₀ : M}
    (hZ : ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
      (fun y : M => (⟨y, Z y⟩ :
        TotalSpace E (TangentSpace I : M -> Type _))) x₀)
    (j : CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun y : M =>
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀).coeff j y (Z y)) x₀ := by
  let e := coordinateTrivializationAt (I := I) x₀
  have hx : x₀ ∈ e.baseSet := by
    simp [e, coordinateTrivializationAt]
  have hcoeff :=
    contMDiffAt_localFrameCoeff
      (I := I) (V := TangentSpace I) (e := e)
      (b := Module.finBasis Real E) (s := Z)
      (k := (∞ : WithTop ℕ∞)) hx hZ j
  change ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
    (fun y => (Trivialization.localFrameCoeff I
      (trivializationAt E (TangentSpace I) x₀) (Module.finBasis ℝ E) j y) (Z y)) x₀
  exact hcoeff

theorem connection_curvature_coord_of_christoffel
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (x₀ : M) :
    ConnectionCurvatureCoordAt (I := I) cov x₀ := by
  classical
  intro i k j
  let frame := coordinateFrameAt (I := I) x₀
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x₀
  let Vkj : (x : M) -> TangentSpace I x :=
    fun p => (cov (frame j) p) (frame k p)
  let Vij : (x : M) -> TangentSpace I x :=
    fun p => (cov (frame j) p) (frame i p)
  have hVkj_smooth :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, Vkj p⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x₀ := by
    simpa [Vkj, frame] using
      coordinateFrame_covariantDeriv_contMDiffAt (I := I) cov hcov x₀ k j
  have hVij_smooth :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, Vij p⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x₀ := by
    simpa [Vij, frame] using
      coordinateFrame_covariantDeriv_contMDiffAt (I := I) cov hcov x₀ i j
  have hVkj : MDiffAt (T% Vkj) x₀ :=
    hVkj_smooth.mdifferentiableAt (by simp)
  have hVij : MDiffAt (T% Vij) x₀ :=
    hVij_smooth.mdifferentiableAt (by simp)
  have hcoeff_kj (a : CoordinateIdx (𝕜 := Real) E) :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M => hframe.coeff a p (Vkj p)) x₀ :=
    (coordinateFrame_coeff_contMDiffAt_of_contMDiffAt (I := I) Vkj
      hVkj_smooth a).mdifferentiableAt (by simp)
  have hcoeff_ij (a : CoordinateIdx (𝕜 := Real) E) :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M => hframe.coeff a p (Vij p)) x₀ :=
    (coordinateFrame_coeff_contMDiffAt_of_contMDiffAt (I := I) Vij
      hVij_smooth a).mdifferentiableAt (by simp)
  have hcov_i (m : CoordinateIdx (𝕜 := Real) E) :=
    covariantDerivative_coordFrame_coeff (I := I) cov x₀ Vkj i m hVkj
      hcoeff_kj
  have hcov_k (m : CoordinateIdx (𝕜 := Real) E) :=
    covariantDerivative_coordFrame_coeff (I := I) cov x₀ Vij k m hVij
      hcoeff_ij
  have hbracket :
      (cov (frame j) x₀) (VectorField.mlieBracket I (frame i) (frame k) x₀) = 0 := by
    rw [coordinateFrameAt_bracket_zero (I := I) x₀ i k]
    simp
  calc
    (connectionRiemannCurvatureField (I := I) cov (frame i) (frame k) (frame j)) x₀
        = (cov Vkj x₀) (frame i x₀) - (cov Vij x₀) (frame k x₀) := by
          simp [connectionRiemannCurvatureField,
            DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField, Vkj, Vij,
              frame, hbracket]
    _ = ∑ m : CoordinateIdx (𝕜 := Real) E,
          christoffelCurvCoeffAt (I := I) cov x₀ i k j m • frame m x₀ := by
          have hx₀ : x₀ ∈ coordinateFrameSet (I := I) x₀ :=
            coordinateFrameAt_mem (I := I) x₀
          rw [show
            (cov Vkj x₀) (frame i x₀) - (cov Vij x₀) (frame k x₀) =
              ∑ m : CoordinateIdx (𝕜 := Real) E,
                hframe.coeff m x₀
                  ((cov Vkj x₀) (frame i x₀) - (cov Vij x₀) (frame k x₀)) •
                  frame m x₀ by
            simpa [frame, hframe] using
              (hframe.coeff_sum_eq
                (fun _ : M => (cov Vkj x₀) (frame i x₀) -
                  (cov Vij x₀) (frame k x₀)) hx₀)]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_sub]
          rw [hcov_i m, hcov_k m]
          unfold christoffelCurvCoeffAt
          unfold christoffelCoordDerivAt
          unfold christoffelCoordFun
          unfold christoffelSymbolInFrame
          congr 1
          have hVkj_coeff (a : CoordinateIdx (𝕜 := Real) E) :
              hframe.coeff a x₀ (Vkj x₀) =
                christoffelCoordAt (I := I) cov x₀ k j a := by
            simp [Vkj, christoffelCoordAt, frame]
          have hVij_coeff (a : CoordinateIdx (𝕜 := Real) E) :
              hframe.coeff a x₀ (Vij x₀) =
                christoffelCoordAt (I := I) cov x₀ i j a := by
            simp [Vij, christoffelCoordAt, frame]
          simp_rw [hVkj_coeff, hVij_coeff]
          simp
          ring

omit [FiniteDimensional ℝ E] in
private theorem smoothSections_cov_apply_mdiffAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (X Y : SmoothTangentSection (I := I) (M := M)) (x : M) :
    MDiffAt (T% (fun p : M => (cov (fun q : M => Y q) p) (X p))) x := by
  exact (CovariantDerivative.smoothSections_cov_contMDiffAt_one
    (𝕜 := Real) (I := I) cov hcov X Y x).mdifferentiableAt
      (by norm_num)

private theorem connectionRiemannCurvatureField_eq_smooth_of_coordFrame
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    {x₀ : M} (i k j : CoordinateIdx (𝕜 := Real) E)
    (Xs Ys Zs : SmoothTangentSection (I := I) (M := M))
    (hX : (fun p : M => Xs p) =ᶠ[nhds x₀] coordinateFrameAt (I := I) x₀ i)
    (hY : (fun p : M => Ys p) =ᶠ[nhds x₀] coordinateFrameAt (I := I) x₀ k)
    (hZ : (fun p : M => Zs p) =ᶠ[nhds x₀] coordinateFrameAt (I := I) x₀ j) :
    connectionRiemannCurvatureField (I := I) cov
        (coordinateFrameAt (I := I) x₀ i)
        (coordinateFrameAt (I := I) x₀ k)
        (coordinateFrameAt (I := I) x₀ j) x₀ =
      connectionRiemannCurvatureField (I := I) cov
        (fun p : M => Xs p) (fun p : M => Ys p) (fun p : M => Zs p) x₀ := by
  classical
  let Xc : (p : M) -> TangentSpace I p := coordinateFrameAt (I := I) x₀ i
  let Yc : (p : M) -> TangentSpace I p := coordinateFrameAt (I := I) x₀ k
  let Zc : (p : M) -> TangentSpace I p := coordinateFrameAt (I := I) x₀ j
  have hX' : Xc =ᶠ[nhds x₀] fun p : M => Xs p := by
    simpa [Xc] using hX.symm
  have hY' : Yc =ᶠ[nhds x₀] fun p : M => Ys p := by
    simpa [Yc] using hY.symm
  have hZ' : Zc =ᶠ[nhds x₀] fun p : M => Zs p := by
    simpa [Zc] using hZ.symm
  have hXx : Xc x₀ = Xs x₀ := hX'.self_of_nhds
  have hYx : Yc x₀ = Ys x₀ := hY'.self_of_nhds
  have hbr :
      VectorField.mlieBracket I Xc Yc x₀ =
        VectorField.mlieBracket I (fun p : M => Xs p) (fun p : M => Ys p) x₀ := by
    exact hX'.mlieBracket_vectorField_eq (I := I) hY'
  have hZ_at :
      cov Zc x₀ = cov (fun p : M => Zs p) x₀ := by
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (by simpa [Zc] using coordinateFrameAt_mdifferentiableAt (I := I) x₀ j)
      (Zs.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (by simp) hZ'
  have hx₀ : x₀ ∈ coordinateFrameSet (I := I) x₀ :=
    coordinateFrameAt_mem (I := I) x₀
  have hinnerY :
      (fun p : M => (cov Zc p) (Yc p)) =ᶠ[nhds x₀]
        (fun p : M => (cov (fun q : M => Zs q) p) (Ys p)) := by
    rcases mem_nhds_iff.mp (hZ' : {p : M | Zc p = Zs p} ∈ nhds x₀) with
      ⟨U, hUsub, hUopen, hxU⟩
    filter_upwards [hUopen.mem_nhds hxU, hY',
      (coordinateFrameSet_open (I := I) x₀).mem_nhds hx₀] with p hpU hYp hpFrame
    have hZp : Zc =ᶠ[nhds p] fun q : M => Zs q :=
      Filter.eventuallyEq_of_mem (hUopen.mem_nhds hpU) fun q hq => hUsub hq
    have hZc_md : MDiffAt (T% Zc) p := by
      exact ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
        (coordinateFrameSet_open (I := I) x₀) hpFrame j).mdifferentiableAt (by simp)
    have hcovp :
        cov Zc p = cov (fun q : M => Zs q) p := by
      exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hZc_md (Zs.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        (by simp) hZp
    rw [hcovp, hYp]
  have hinnerX :
      (fun p : M => (cov Zc p) (Xc p)) =ᶠ[nhds x₀]
        (fun p : M => (cov (fun q : M => Zs q) p) (Xs p)) := by
    rcases mem_nhds_iff.mp (hZ' : {p : M | Zc p = Zs p} ∈ nhds x₀) with
      ⟨U, hUsub, hUopen, hxU⟩
    filter_upwards [hUopen.mem_nhds hxU, hX',
      (coordinateFrameSet_open (I := I) x₀).mem_nhds hx₀] with p hpU hXp hpFrame
    have hZp : Zc =ᶠ[nhds p] fun q : M => Zs q :=
      Filter.eventuallyEq_of_mem (hUopen.mem_nhds hpU) fun q hq => hUsub hq
    have hZc_md : MDiffAt (T% Zc) p := by
      exact ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
        (coordinateFrameSet_open (I := I) x₀) hpFrame j).mdifferentiableAt (by simp)
    have hcovp :
        cov Zc p = cov (fun q : M => Zs q) p := by
      exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hZc_md (Zs.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        (by simp) hZp
    rw [hcovp, hXp]
  have hcovZY :
      cov (fun p : M => (cov Zc p) (Yc p)) x₀ =
        cov (fun p : M => (cov (fun q : M => Zs q) p) (Ys p)) x₀ := by
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (by
        simpa [Zc, Yc] using
          coordinateFrame_covariantDeriv_mdiffAt_one (I := I) cov hcov x₀ k j)
      (smoothSections_cov_apply_mdiffAt (I := I) cov hcov Ys Zs x₀)
      (by simp) hinnerY
  have hcovZX :
      cov (fun p : M => (cov Zc p) (Xc p)) x₀ =
        cov (fun p : M => (cov (fun q : M => Zs q) p) (Xs p)) x₀ := by
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (by
        simpa [Zc, Xc] using
          coordinateFrame_covariantDeriv_mdiffAt_one (I := I) cov hcov x₀ i j)
      (smoothSections_cov_apply_mdiffAt (I := I) cov hcov Xs Zs x₀)
      (by simp) hinnerX
  have hXval : coordinateFrameAt (I := I) x₀ i x₀ = Xs x₀ := by
    simpa [Xc] using hXx
  have hYval : coordinateFrameAt (I := I) x₀ k x₀ = Ys x₀ := by
    simpa [Yc] using hYx
  simp only [connectionRiemannCurvatureField,
    DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField]
  rw [hcovZY, hcovZX, hZ_at, hbr]
  rw [hXval, hYval]

theorem rm13_eval_eq_christoffelCurvCoord
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (Rm13 : Tensor13Section (I := I) (M := M))
    (x₀ : M)
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x₀)
    (hRm : rm13RealizesConnection (I := I) cov Rm13)
    (hcurv : ConnectionCurvatureCoordAt (I := I) cov x₀)
    (i k j : CoordinateIdx (𝕜 := Real) E) :
    Rm13 x₀ alpha
        (vec3 (coordinateFrameAt (I := I) x₀ i x₀)
          (coordinateFrameAt (I := I) x₀ k x₀)
          (coordinateFrameAt (I := I) x₀ j x₀)) =
      ∑ m : CoordinateIdx (𝕜 := Real) E,
        christoffelCurvCoeffAt (I := I) cov x₀ i k j m *
          alpha (fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ m x₀) := by
  classical
  let frame := coordinateFrameAt (I := I) x₀
  let hframe := coordinateFrameAt_isLocalFrame (I := I) x₀
  obtain ⟨s', hs'⟩ := hframe.exists_contMDiffSection_eqOn_nhd
    (coordinateFrameSet_open (I := I) x₀) (coordinateFrameAt_mem (I := I) x₀)
  let Xs : SmoothTangentSection (I := I) (M := M) := s' i
  let Ys : SmoothTangentSection (I := I) (M := M) := s' k
  let Zs : SmoothTangentSection (I := I) (M := M) := s' j
  have hXnear : (fun p : M => Xs p) =ᶠ[nhds x₀] frame i := by
    filter_upwards [hs'] with p hp
    exact hp i
  have hYnear : (fun p : M => Ys p) =ᶠ[nhds x₀] frame k := by
    filter_upwards [hs'] with p hp
    exact hp k
  have hZnear : (fun p : M => Zs p) =ᶠ[nhds x₀] frame j := by
    filter_upwards [hs'] with p hp
    exact hp j
  have hXx : Xs x₀ = frame i x₀ := hXnear.self_of_nhds
  have hYx : Ys x₀ = frame k x₀ := hYnear.self_of_nhds
  have hZx : Zs x₀ = frame j x₀ := hZnear.self_of_nhds
  have hcurv_smooth :
      connectionRiemannCurvatureField (I := I) cov
          (fun p : M => Xs p) (fun p : M => Ys p) (fun p : M => Zs p) x₀ =
        connectionRiemannCurvatureField (I := I) cov
          (frame i) (frame k) (frame j) x₀ := by
    exact (connectionRiemannCurvatureField_eq_smooth_of_coordFrame
      (I := I) cov hcov i k j Xs Ys Zs hXnear hYnear hZnear).symm
  have hRm_eval := hRm Xs Ys Zs x₀ alpha
  have hcurv_raw := hcurv i k j
  calc
    Rm13 x₀ alpha (vec3 (frame i x₀) (frame k x₀) (frame j x₀))
        = Rm13 x₀ alpha (vec3 (Xs x₀) (Ys x₀) (Zs x₀)) := by
          simp [hXx, hYx, hZx]
    _ = cotangentToDual (I := I) alpha
        ((connectionRiemannCurvatureField (I := I) cov
          (fun p : M => Xs p) (fun p : M => Ys p) (fun p : M => Zs p)) x₀) := hRm_eval
    _ = cotangentToDual (I := I) alpha
        ((connectionRiemannCurvatureField (I := I) cov
          (frame i) (frame k) (frame j)) x₀) := by
          rw [hcurv_smooth]
    _ = ∑ m : CoordinateIdx (𝕜 := Real) E,
        christoffelCurvCoeffAt (I := I) cov x₀ i k j m *
          alpha (fun _ : Fin 1 => frame m x₀) := by
          rw [hcurv_raw]
          simp [cotangentToDual_apply, map_sum, frame]

theorem rm13_coord_expand
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (Rm13 : Tensor13Section (I := I) (M := M))
    (x₀ : M)
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x₀)
    (hRm : rm13RealizesConnection (I := I) cov Rm13)
    (hcurv : ConnectionCurvatureCoordAt (I := I) cov x₀)
    (X Y Z : TangentSpace I x₀) :
    Rm13 x₀ alpha (vec3 X Y Z) =
      ∑ r : Fin 3 -> CoordinateIdx (𝕜 := Real) E,
        (∏ q : Fin 3,
          (coordinateFrameAtToBasis (I := I) x₀).repr
            (vec3 X Y Z q) (r q)) *
          (∑ m : CoordinateIdx (𝕜 := Real) E,
            christoffelCurvCoeffAt (I := I) cov x₀ (r 0) (r 1) (r 2) m *
              alpha (fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ m x₀)) := by
  classical
  let basis := coordinateFrameAtToBasis (I := I) x₀
  let slot : Fin 3 -> TangentSpace I x₀ := vec3 X Y Z
  let g : (q : Fin 3) -> CoordinateIdx (𝕜 := Real) E -> TangentSpace I x₀ :=
    fun q i => basis.repr (slot q) i • basis i
  have hslot : (fun q : Fin 3 => ∑ i : CoordinateIdx (𝕜 := Real) E, g q i) = slot := by
    funext q
    simp [g]
  calc
    Rm13 x₀ alpha (vec3 X Y Z) =
        Rm13 x₀ alpha (fun q : Fin 3 => ∑ i : CoordinateIdx (𝕜 := Real) E, g q i) := by
          rw [hslot]
    _ = ∑ r : Fin 3 -> CoordinateIdx (𝕜 := Real) E,
        Rm13 x₀ alpha (fun q : Fin 3 => g q (r q)) := by
          rw [Tensor0SSpace.map_sum (Rm13 x₀ alpha) g]
    _ =
      ∑ r : Fin 3 -> CoordinateIdx (𝕜 := Real) E,
        (∏ q : Fin 3,
          (coordinateFrameAtToBasis (I := I) x₀).repr
            (vec3 X Y Z q) (r q)) *
          (∑ m : CoordinateIdx (𝕜 := Real) E,
            christoffelCurvCoeffAt (I := I) cov x₀ (r 0) (r 1) (r 2) m *
              alpha (fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ m x₀)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hsmul :
              Rm13 x₀ alpha (fun q : Fin 3 => g q (r q)) =
                (∏ q : Fin 3, basis.repr (slot q) (r q)) *
                  Rm13 x₀ alpha (fun q : Fin 3 => basis (r q)) := by
            rw [(Rm13 x₀ alpha).map_smul_univ]
            simp [smul_eq_mul]
          have hbasisSlots :
              (fun q : Fin 3 => basis (r q)) =
                vec3 (basis (r 0)) (basis (r 1)) (basis (r 2)) := by
            funext q
            fin_cases q <;> simp [DifferentialGeometry.Geometry.Curvature.vec3]
          have hbasisEval :
              Rm13 x₀ alpha (fun q : Fin 3 => basis (r q)) =
                ∑ m : CoordinateIdx (𝕜 := Real) E,
                  christoffelCurvCoeffAt (I := I) cov x₀ (r 0) (r 1) (r 2) m *
                    alpha (fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ m x₀) := by
            rw [hbasisSlots]
            simpa [basis, coordinateFrameAt_toBasis_apply] using
              rm13_eval_eq_christoffelCurvCoord
                (I := I) cov hcov Rm13 x₀ alpha hRm hcurv (r 0) (r 1) (r 2)
          rw [hsmul, hbasisEval]

theorem ricciFromRm13At_coordFrame_eq_christoffelRicciCoeffAt
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (Rm13 : Tensor13Section (I := I) (M := M))
    (x₀ : M)
    (hRm : rm13RealizesConnection (I := I) cov Rm13)
    (hcurv : ConnectionCurvatureCoordAt (I := I) cov x₀)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    ricciFromRm13At (I := I) (M := M) (Rm13 x₀)
        (vec2 (coordinateFrameAt (I := I) x₀ i x₀)
          (coordinateFrameAt (I := I) x₀ j x₀)) =
      christoffelRicciCoeffAt (I := I) cov x₀ i j := by
  classical
  let basis := coordinateFrameAtToBasis (I := I) x₀
  rw [show coordinateFrameAt (I := I) x₀ i x₀ = basis i by
    simp [basis, coordinateFrameAt_toBasis_apply]]
  rw [show coordinateFrameAt (I := I) x₀ j x₀ = basis j by
    simp [basis, coordinateFrameAt_toBasis_apply]]
  rw [ricciFromRm13At_apply_basis_trace (I := I) basis (Rm13 x₀) (basis i) (basis j)]
  unfold christoffelRicciCoeffAt
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := rm13_eval_eq_christoffelCurvCoord (I := I) cov hcov Rm13 x₀
    (dualToCotangent (I := I) (basis.coord a)) hRm hcurv a i j
  have hcoord (m : CoordinateIdx (𝕜 := Real) E) :
      ((coordinateFrameAtToBasis (I := I) x₀).repr
          (coordinateFrameAt (I := I) x₀ m x₀)) a =
        if m = a then 1 else 0 := by
    rw [show coordinateFrameAt (I := I) x₀ m x₀ =
        (coordinateFrameAtToBasis (I := I) x₀) m by
      simp [coordinateFrameAt_toBasis_apply]]
    by_cases hma : m = a
    · rw [hma]
      have hb := congrArg (fun f => f a)
        (Module.Basis.repr_self (coordinateFrameAtToBasis (I := I) x₀) a)
      simpa [coordinateFrameAt_toBasis_apply] using hb
    · have hb := congrArg (fun f => f a)
        (Module.Basis.repr_self (coordinateFrameAtToBasis (I := I) x₀) m)
      simpa [coordinateFrameAt_toBasis_apply, Finsupp.single_apply, hma] using hb
  have hsum :
      (∑ m : CoordinateIdx (𝕜 := Real) E,
          christoffelCurvCoeffAt (I := I) cov x₀ a i j m *
            ((coordinateFrameAtToBasis (I := I) x₀).repr
              (coordinateFrameAt (I := I) x₀ m x₀)) a) =
        christoffelCurvCoeffAt (I := I) cov x₀ a i j a := by
    rw [show
        (∑ m : CoordinateIdx (𝕜 := Real) E,
            christoffelCurvCoeffAt (I := I) cov x₀ a i j m *
              ((coordinateFrameAtToBasis (I := I) x₀).repr
                (coordinateFrameAt (I := I) x₀ m x₀)) a) =
          ∑ m : CoordinateIdx (𝕜 := Real) E,
            (if m = a then christoffelCurvCoeffAt (I := I) cov x₀ a i j a
              else 0) by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hcoord m]
      by_cases hma : m = a
      · subst hma
        simp
      · simp [hma]]
    simp
  have h' :
      ((Rm13 x₀) (dualToCotangent (I := I) (basis.coord a)))
          (vec3 (basis a) (basis i) (basis j)) =
        ∑ m : CoordinateIdx (𝕜 := Real) E,
          christoffelCurvCoeffAt (I := I) cov x₀ a i j m *
            ((coordinateFrameAtToBasis (I := I) x₀).repr
              (coordinateFrameAt (I := I) x₀ m x₀)) a := by
    calc
      ((Rm13 x₀) (dualToCotangent (I := I) (basis.coord a)))
          (vec3 (basis a) (basis i) (basis j)) =
        ∑ m : CoordinateIdx (𝕜 := Real) E,
          christoffelCurvCoeffAt (I := I) cov x₀ a i j m *
            (dualToCotangent (I := I) (basis.coord a))
              (fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ m x₀) := by
        simpa [basis, coordinateFrameAt_toBasis_apply] using h
      _ = ∑ m : CoordinateIdx (𝕜 := Real) E,
          christoffelCurvCoeffAt (I := I) cov x₀ a i j m *
            ((coordinateFrameAtToBasis (I := I) x₀).repr
              (coordinateFrameAt (I := I) x₀ m x₀)) a := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        congr 1
  rw [h']
  exact hsum

end CoordinateChristoffelCurvature
end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Components/Christoffel.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/Components/RicciIdentity.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature


set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {x : M}

section CoordinateChristoffelCurvature

open DifferentialGeometry.Tensor.Coordinates

def tensor0SRicciIdentityCoordInput {s : ℕ}
    (i j : CoordinateIdx (𝕜 := Real) E)
    (ks : Fin s -> CoordinateIdx (𝕜 := Real) E) :
    Fin (s + 2) -> CoordinateIdx (𝕜 := Real) E :=
  Fin.cases i (Fin.cases j ks)

omit [FiniteDimensional ℝ E] in
theorem curvatureAction0SAt_coordFrame_of_christoffelCurv
    [T2Space M]
    (_h : FiniteDimensional ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (Rm13 : Tensor13Section (I := I) (M := M))
    (x0 : M) {s : ℕ}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x0)
    (hRm : rm13RealizesConnection (I := I) cov Rm13)
    (hcurv : ConnectionCurvatureCoordAt (I := I) cov x0)
    (i j : CoordinateIdx (𝕜 := Real) E)
    (ks : Fin s -> CoordinateIdx (𝕜 := Real) E) :
    curvatureAction0SAt (I := I) Rm13 alpha
        (coordinateFrameAt (I := I) x0 i x0)
        (coordinateFrameAt (I := I) x0 j x0)
        (fun q : Fin s => coordinateFrameAt (I := I) x0 (ks q) x0)
      =
        -∑ q : Fin s, ∑ m : CoordinateIdx (𝕜 := Real) E,
          christoffelCurvCoeffAt (I := I) cov x0 i j (ks q) m *
            coordComponent0SAt (I := I) alpha (Function.update ks q m) := by
  let := _h
  classical
  let slots : Fin s -> TangentSpace I x0 :=
    fun q => coordinateFrameAt (I := I) x0 (ks q) x0
  have hslot (q : Fin s) (m : CoordinateIdx (𝕜 := Real) E) :
      oneFormAtSlot0S (I := I) alpha slots q
          (fun _ : Fin 1 => coordinateFrameAt (I := I) x0 m x0) =
        coordComponent0SAt (I := I) alpha (Function.update ks q m) := by
    rw [oneFormAtSlot0S_apply, coordComponent0SAt_apply]
    congr 1
    funext a
    by_cases ha : a = q
    · subst ha
      simp [slots]
    · simp [slots, Function.update, ha]
  change
    -∑ q : Fin s,
      Rm13 x0 (oneFormAtSlot0S (I := I) alpha slots q)
        (vec3 (coordinateFrameAt (I := I) x0 i x0)
          (coordinateFrameAt (I := I) x0 j x0) (slots q))
      =
        -∑ q : Fin s, ∑ m : CoordinateIdx (𝕜 := Real) E,
          christoffelCurvCoeffAt (I := I) cov x0 i j (ks q) m *
            coordComponent0SAt (I := I) alpha (Function.update ks q m)
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [rm13_eval_eq_christoffelCurvCoord
    (I := I) cov hcov Rm13 x0 (oneFormAtSlot0S (I := I) alpha slots q)
    hRm hcurv i j (ks q)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hslot q m]

omit [FiniteDimensional ℝ E] in
theorem tensor0S_ricciIdentity_coordFrame_of_christoffelCurv
    [T2Space M]
    (_h : FiniteDimensional ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (Rm13 : Tensor13Section (I := I) (M := M))
    (x0 : M) {s : ℕ}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x0)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (s + 2) x0)
    (hRm : rm13RealizesConnection (I := I) cov Rm13)
    (hcurv : ConnectionCurvatureCoordAt (I := I) cov x0)
    (hRicci : Tensor0SRicciIdentityAt (I := I) Rm13 alpha nabla2Alpha)
    (i j : CoordinateIdx (𝕜 := Real) E)
    (ks : Fin s -> CoordinateIdx (𝕜 := Real) E) :
    coordComponent0SAt (I := I) nabla2Alpha
        (tensor0SRicciIdentityCoordInput (E := E) i j ks) -
      coordComponent0SAt (I := I) nabla2Alpha
        (tensor0SRicciIdentityCoordInput (E := E) j i ks)
      =
        -∑ q : Fin s, ∑ m : CoordinateIdx (𝕜 := Real) E,
          christoffelCurvCoeffAt (I := I) cov x0 i j (ks q) m *
            coordComponent0SAt (I := I) alpha (Function.update ks q m) := by
  let := _h
  classical
  let slots : Fin s -> TangentSpace I x0 :=
    fun q => coordinateFrameAt (I := I) x0 (ks q) x0
  have hleft :
      coordComponent0SAt (I := I) nabla2Alpha
          (tensor0SRicciIdentityCoordInput (E := E) i j ks) =
        nabla2Alpha
          (metricTraceInput (I := I) (coordinateFrameAt (I := I) x0 i x0)
            (coordinateFrameAt (I := I) x0 j x0) slots) := by
    rw [coordComponent0SAt_apply]
    congr 1
    funext a
    refine Fin.cases ?_ ?_ a
    · simp [tensor0SRicciIdentityCoordInput, metricTraceInput, slots]
    · intro a
      refine Fin.cases ?_ ?_ a
      · change (coordinateFrameAtToBasis (I := I) x0) j =
          coordinateFrameAt (I := I) x0 j x0
        rw [coordinateFrameAt_toBasis_apply]
      · intro a
        simp [tensor0SRicciIdentityCoordInput, metricTraceInput, slots]
  have hright :
      coordComponent0SAt (I := I) nabla2Alpha
          (tensor0SRicciIdentityCoordInput (E := E) j i ks) =
        nabla2Alpha
          (metricTraceInput (I := I) (coordinateFrameAt (I := I) x0 j x0)
            (coordinateFrameAt (I := I) x0 i x0) slots) := by
    rw [coordComponent0SAt_apply]
    congr 1
    funext a
    refine Fin.cases ?_ ?_ a
    · simp [tensor0SRicciIdentityCoordInput, metricTraceInput, slots]
    · intro a
      refine Fin.cases ?_ ?_ a
      · change (coordinateFrameAtToBasis (I := I) x0) i =
          coordinateFrameAt (I := I) x0 i x0
        rw [coordinateFrameAt_toBasis_apply]
      · intro a
        simp [tensor0SRicciIdentityCoordInput, metricTraceInput, slots]
  calc
    coordComponent0SAt (I := I) nabla2Alpha
        (tensor0SRicciIdentityCoordInput (E := E) i j ks) -
      coordComponent0SAt (I := I) nabla2Alpha
        (tensor0SRicciIdentityCoordInput (E := E) j i ks)
        = curvatureAction0SAt (I := I) Rm13 alpha
            (coordinateFrameAt (I := I) x0 i x0)
            (coordinateFrameAt (I := I) x0 j x0) slots := by
          rw [hleft, hright]
          exact hRicci (coordinateFrameAt (I := I) x0 i x0)
            (coordinateFrameAt (I := I) x0 j x0) slots
    _ = -∑ q : Fin s, ∑ m : CoordinateIdx (𝕜 := Real) E,
          christoffelCurvCoeffAt (I := I) cov x0 i j (ks q) m *
            coordComponent0SAt (I := I) alpha (Function.update ks q m) := by
          simpa [slots] using
            curvatureAction0SAt_coordFrame_of_christoffelCurv
              (I := I) inferInstance cov hcov Rm13 x0 alpha hRm hcurv i j ks

def OneFormThirdCommChristoffelCoordAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M)
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x₀)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x₀) :
    Prop :=
  ∀ i k j : CoordinateIdx (𝕜 := Real) E,
    nabla2Alpha
        (vec3 (coordinateFrameAt (I := I) x₀ i x₀)
          (coordinateFrameAt (I := I) x₀ k x₀)
          (coordinateFrameAt (I := I) x₀ j x₀)) -
      nabla2Alpha
        (vec3 (coordinateFrameAt (I := I) x₀ k x₀)
          (coordinateFrameAt (I := I) x₀ i x₀)
          (coordinateFrameAt (I := I) x₀ j x₀)) =
        -∑ m : CoordinateIdx (𝕜 := Real) E,
          christoffelCurvCoeffAt (I := I) cov x₀ i k j m *
            alpha (fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ m x₀)

omit [FiniteDimensional ℝ E] in
theorem one_form_third_comm_coord_of_christoffelCurv
    [T2Space M]
    (_h : FiniteDimensional ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (Rm13 : Tensor13Section (I := I) (M := M))
    (x₀ : M)
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x₀)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x₀)
    (hRm : rm13RealizesConnection (I := I) cov Rm13)
    (hcurv : ConnectionCurvatureCoordAt (I := I) cov x₀)
    (hcoord : OneFormThirdCommChristoffelCoordAt (I := I) cov x₀ alpha nabla2Alpha) :
    OneFormThirdCovDerivCommAt (I := I) Rm13 alpha nabla2Alpha := by
  let := _h
  refine one_form_third_comm_of_coord_ijk (I := I) Rm13 alpha
    (coordinateFrameAtToBasis (I := I) x₀) nabla2Alpha ?_
  intro i k j
  have hRmCoord := rm13_eval_eq_christoffelCurvCoord
    (I := I) cov hcov Rm13 x₀ alpha hRm hcurv i k j
  have hcoord' := hcoord i k j
  simp only [coordinateFrameAt_toBasis_apply]
  rw [hRmCoord]
  exact hcoord'

end CoordinateChristoffelCurvature
end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Components/RicciIdentity.lean ======
