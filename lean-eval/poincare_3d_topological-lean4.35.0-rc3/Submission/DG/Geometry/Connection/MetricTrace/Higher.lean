-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/MetricTrace/CovariantTwoTensor.lean, DifferentialGeometry/Geometry/Connection/MetricTrace/Higher.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.MetricTrace.CovariantFourTensor
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization
import Submission.DG.Geometry.Operator.Laplacian.Rough

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/MetricTrace/CovariantTwoTensor.lean ======
section

open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Tensor.RSTensor

noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle Filter
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem metricTrace_input_vec2_eq_vec4 {x : M}
    (X Y Z U : TangentSpace I x) :
    metricTraceInput (I := I) X Y (vec2 (I := I) Z U) =
      vec4 (I := I) X Y Z U := by
  funext a
  fin_cases a <;> rfl

private def freezeHead03Slots
    (x₀ : M) (σ : Fin 2 -> CoordinateIdx (𝕜 := Real) E)
    (Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) :
    Fin 3 -> (y : M) -> TangentSpace I y
  | ⟨0, _⟩ => fun y => Y y
  | ⟨1, _⟩ => coordinateFrameAt (I := I) x₀ (σ 0)
  | ⟨2, _⟩ => coordinateFrameAt (I := I) x₀ (σ 1)

private theorem freezeHead03Slots_vec3
    (x₀ y : M) (σ : Fin 2 -> CoordinateIdx (𝕜 := Real) E)
    (Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) :
    (fun q : Fin 3 => freezeHead03Slots (I := I) x₀ σ Y q y) =
      vec3 (I := I) (Y y)
        (coordinateFrameAt (I := I) x₀ (σ 0) y)
        (coordinateFrameAt (I := I) x₀ (σ 1) y) := by
  funext q
  fin_cases q <;> rfl

noncomputable def freezeHead03Field
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3)
    (Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 := by
  letI := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
    (M := M) 2
  let F : (p : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 p :=
    fun p : M => tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 p (A p) (Y p)
  refine ⟨F, ?_⟩
  let d := Module.finrank Real E
  let b : Module.Basis (Fin d) Real E := Module.finBasis Real E
  refine (contMDiff_multilinearSection_iff_coord (TangentSpace I)
    (∞ : WithTop ℕ∞) b F).mpr ?_
  intro σ x₀
  have hcoeff :
      ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M =>
          A y (fun q : Fin 3 => freezeHead03Slots (I := I) x₀ σ Y q y))
        x₀ := by
    let v : Fin 3 -> (y : M) -> TangentSpace I y :=
      fun q y => freezeHead03Slots (I := I) x₀ σ Y q y
    have hv : ∀ q : Fin 3,
        ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
          (fun y : M =>
            TotalSpace.mk' E (E := fun x : M => TangentSpace I x) y (v q y)) x₀ := by
      intro q
      fin_cases q
      · exact Y.contMDiff x₀
      · exact (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
          (coordinateFrameSet_open (I := I) x₀)
          (coordinateFrameAt_mem (I := I) x₀) (σ 0)
      · exact (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
          (coordinateFrameSet_open (I := I) x₀)
          (coordinateFrameAt_mem (I := I) x₀) (σ 1)
    have hA := TensorMultilinear.contMDiffAt_section_apply
      (𝕜 := Real) (I := I) (M := M) (n := 3)
      (T := fun y : M => A y) (A.contMDiff x₀) v hv
    change ContMDiffAt I (modelWithCornersSelf ℝ ℝ) (∞ : WithTop ℕ∞)
      (fun y : M => A y (fun q : Fin 3 => v q y)) x₀ at hA
    simpa only [v] using hA
  refine hcoeff.congr_of_eventuallyEq ?_
  let e := coordinateTrivializationAt (𝕜 := Real) (I := I) x₀
  have hx₀ : x₀ ∈ coordinateFrameSet (𝕜 := Real) (I := I) x₀ :=
    coordinateFrameAt_mem (𝕜 := Real) (I := I) x₀
  filter_upwards [(coordinateFrameSet_open (𝕜 := Real) (I := I) x₀).mem_nhds hx₀]
    with y hy
  rw [continuousMultilinearMap_basis_repr]
  change ((trivializationAt (Tensor0SModel 2 Real E)
      (Bundle.continuousMultilinearMap Real 2 E
        (TangentSpace I : M -> Type _)) x₀
      ⟨y, F y⟩).2)
      (fun a : Fin 2 => b (σ a)) =
    A y (fun q : Fin 3 => freezeHead03Slots (I := I) x₀ σ Y q y)
  change (tensor0SSpaceFiberContinuousLinearEquiv
      (I := I) (M := M) 2 y (F y)).compContinuousLinearMap
      (fun _ : Fin 2 =>
        (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real y)
      (fun a : Fin 2 => b (σ a)) =
    A y (fun q : Fin 3 => freezeHead03Slots (I := I) x₀ σ Y q y)
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change F y (fun a : Fin 2 =>
      (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real y
        (b (σ a))) = _
  have hye : y ∈ e.baseSet := by
    simpa [e, coordinateFrameSet] using hy
  have hslot :
      (fun a : Fin 2 =>
        (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real y
          (b (σ a))) =
        vec2 (I := I)
          (coordinateFrameAt (I := I) x₀ (σ 0) y)
          (coordinateFrameAt (I := I) x₀ (σ 1) y) := by
    funext q
    fin_cases q
    · change
        (coordinateTrivializationAt (𝕜 := Real) (I := I) x₀).symmL Real y
            (b (σ 0)) =
          coordinateFrameAt (I := I) x₀ (σ 0) y
      change e.symmL Real y (b (σ 0)) = e.localFrame b (σ 0) y
      rw [Bundle.Trivialization.localFrame_apply_of_mem_baseSet
        (e := e) (b := b) (i := σ 0) hye]
      change e.symmL Real y (b (σ 0)) =
        (e.linearEquivAt Real y hye).symm (b (σ 0))
      rw [e.symmL_apply hye, e.linearEquivAt_symm_apply]
    · change
        (coordinateTrivializationAt (𝕜 := Real) (I := I) x₀).symmL Real y
            (b (σ 1)) =
          coordinateFrameAt (I := I) x₀ (σ 1) y
      change e.symmL Real y (b (σ 1)) = e.localFrame b (σ 1) y
      rw [Bundle.Trivialization.localFrame_apply_of_mem_baseSet
        (e := e) (b := b) (i := σ 1) hye]
      change e.symmL Real y (b (σ 1)) =
        (e.linearEquivAt Real y hye).symm (b (σ 1))
      rw [e.symmL_apply hye, e.linearEquivAt_symm_apply]
  rw [hslot]
  rw [metricTrace_tensor0S_curry_apply_cons]
  rw [metricTrace_finCons_vec2_eq_vec3]
  rw [freezeHead03Slots_vec3]

@[simp] theorem freezeHead03Field_apply
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3)
    (Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (x : M) :
    freezeHead03Field (I := I) (M := M) A Y x =
      tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x (A x) (Y x) := by
  unfold freezeHead03Field
  rfl

private def freezeTail04Slots
    (x₀ : M) (σ : Fin 2 -> CoordinateIdx (𝕜 := Real) E)
    (Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) :
    Fin 4 -> (y : M) -> TangentSpace I y
  | ⟨0, _⟩ => coordinateFrameAt (I := I) x₀ (σ 0)
  | ⟨1, _⟩ => coordinateFrameAt (I := I) x₀ (σ 1)
  | ⟨2, _⟩ => fun y => Y y
  | ⟨3, _⟩ => fun y => Z y

private theorem freezeTail04Slots_vec4
    (x₀ y : M) (σ : Fin 2 -> CoordinateIdx (𝕜 := Real) E)
    (Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) :
    (fun q : Fin 4 => freezeTail04Slots (I := I) x₀ σ Y Z q y) =
      vec4 (I := I)
        (coordinateFrameAt (I := I) x₀ (σ 0) y)
        (coordinateFrameAt (I := I) x₀ (σ 1) y)
        (Y y) (Z y) := by
  funext q
  fin_cases q <;> rfl

noncomputable def freezeTail04Field
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 := by
  letI := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
    (M := M) 2
  let F : (p : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 p :=
    fun p : M => freezeFirstTwo0S (I := I) (A p)
      (vec2 (I := I) (Y p) (Z p))
  refine ⟨F, ?_⟩
  let d := Module.finrank Real E
  let b : Module.Basis (Fin d) Real E := Module.finBasis Real E
  refine (contMDiff_multilinearSection_iff_coord (TangentSpace I)
    (∞ : WithTop ℕ∞) b F).mpr ?_
  intro σ x₀
  have hcoeff :
      ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M =>
          A y (fun q : Fin 4 => freezeTail04Slots (I := I) x₀ σ Y Z q y))
        x₀ := by
    let v : Fin 4 -> (y : M) -> TangentSpace I y :=
      fun q y => freezeTail04Slots (I := I) x₀ σ Y Z q y
    have hv : ∀ q : Fin 4,
        ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
          (fun y : M =>
            TotalSpace.mk' E (E := fun x : M => TangentSpace I x) y (v q y)) x₀ := by
      intro q
      fin_cases q
      · exact (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
          (coordinateFrameSet_open (I := I) x₀)
          (coordinateFrameAt_mem (I := I) x₀) (σ 0)
      · exact (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
          (coordinateFrameSet_open (I := I) x₀)
          (coordinateFrameAt_mem (I := I) x₀) (σ 1)
      · exact Y.contMDiff x₀
      · exact Z.contMDiff x₀
    have hA := TensorMultilinear.contMDiffAt_section_apply
      (𝕜 := Real) (I := I) (M := M) (n := 4)
      (T := fun y : M => A y) (A.contMDiff x₀) v hv
    change ContMDiffAt I (modelWithCornersSelf ℝ ℝ) (∞ : WithTop ℕ∞)
      (fun y : M => A y (fun q : Fin 4 => v q y)) x₀ at hA
    simpa only [v] using hA
  refine hcoeff.congr_of_eventuallyEq ?_
  let e := coordinateTrivializationAt (𝕜 := Real) (I := I) x₀
  have hx₀ : x₀ ∈ coordinateFrameSet (𝕜 := Real) (I := I) x₀ :=
    coordinateFrameAt_mem (𝕜 := Real) (I := I) x₀
  filter_upwards [(coordinateFrameSet_open (𝕜 := Real) (I := I) x₀).mem_nhds hx₀]
    with y hy
  rw [continuousMultilinearMap_basis_repr]
  change ((trivializationAt (Tensor0SModel 2 Real E)
      (Bundle.continuousMultilinearMap Real 2 E
        (TangentSpace I : M -> Type _)) x₀
      ⟨y, F y⟩).2)
      (fun a : Fin 2 => b (σ a)) =
    A y (fun q : Fin 4 => freezeTail04Slots (I := I) x₀ σ Y Z q y)
  change (tensor0SSpaceFiberContinuousLinearEquiv
      (I := I) (M := M) 2 y (F y)).compContinuousLinearMap
      (fun _ : Fin 2 =>
        (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real y)
      (fun a : Fin 2 => b (σ a)) =
    A y (fun q : Fin 4 => freezeTail04Slots (I := I) x₀ σ Y Z q y)
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change F y (fun a : Fin 2 =>
      (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real y
        (b (σ a))) = _
  have hye : y ∈ e.baseSet := by
    simpa [e, coordinateFrameSet] using hy
  have hslot :
      (fun a : Fin 2 =>
        (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real y
          (b (σ a))) =
        vec2 (I := I)
          (coordinateFrameAt (I := I) x₀ (σ 0) y)
          (coordinateFrameAt (I := I) x₀ (σ 1) y) := by
    funext q
    fin_cases q
    · change
        (coordinateTrivializationAt (𝕜 := Real) (I := I) x₀).symmL Real y
            (b (σ 0)) =
          coordinateFrameAt (I := I) x₀ (σ 0) y
      change e.symmL Real y (b (σ 0)) = e.localFrame b (σ 0) y
      rw [Bundle.Trivialization.localFrame_apply_of_mem_baseSet
        (e := e) (b := b) (i := σ 0) hye]
      change e.symmL Real y (b (σ 0)) =
        (e.linearEquivAt Real y hye).symm (b (σ 0))
      rw [e.symmL_apply hye, e.linearEquivAt_symm_apply]
    · change
        (coordinateTrivializationAt (𝕜 := Real) (I := I) x₀).symmL Real y
            (b (σ 1)) =
          coordinateFrameAt (I := I) x₀ (σ 1) y
      change e.symmL Real y (b (σ 1)) = e.localFrame b (σ 1) y
      rw [Bundle.Trivialization.localFrame_apply_of_mem_baseSet
        (e := e) (b := b) (i := σ 1) hye]
      change e.symmL Real y (b (σ 1)) =
        (e.linearEquivAt Real y hye).symm (b (σ 1))
      rw [e.symmL_apply hye, e.linearEquivAt_symm_apply]
  rw [hslot]
  rw [freezeFirstTwo0S_apply]
  rw [metricTrace_input_vec2_eq_vec4]
  rw [freezeTail04Slots_vec4]

@[simp] theorem freezeTail04Field_apply
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (x : M) :
    freezeTail04Field (I := I) (M := M) A Y Z x =
      freezeFirstTwo0S (I := I) (A x) (vec2 (I := I) (Y x) (Z x)) := by
  unfold freezeTail04Field
  rfl

private def freezeMiddle04Slots
    (x₀ : M) (σ : Fin 2 -> CoordinateIdx (𝕜 := Real) E)
    (Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) :
    Fin 4 -> (y : M) -> TangentSpace I y
  | ⟨0, _⟩ => coordinateFrameAt (I := I) x₀ (σ 0)
  | ⟨1, _⟩ => fun y => Y y
  | ⟨2, _⟩ => fun y => Z y
  | ⟨3, _⟩ => coordinateFrameAt (I := I) x₀ (σ 1)

private theorem freezeMiddle04Slots_vec4
    (x₀ y : M) (σ : Fin 2 -> CoordinateIdx (𝕜 := Real) E)
    (Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) :
    (fun q : Fin 4 => freezeMiddle04Slots (I := I) x₀ σ Y Z q y) =
      vec4 (I := I)
        (coordinateFrameAt (I := I) x₀ (σ 0) y)
        (Y y) (Z y)
        (coordinateFrameAt (I := I) x₀ (σ 1) y) := by
  funext q
  fin_cases q <;> rfl

noncomputable def freezeMiddle04Field
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 := by
  letI := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
    (M := M) 2
  let F : (p : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 p :=
    fun p : M => freezeFirstTwo0S (I := I)
      ((A p).domDomCongr covariantFourTracePerm)
      (vec2 (I := I) (Y p) (Z p))
  refine ⟨F, ?_⟩
  let d := Module.finrank Real E
  let b : Module.Basis (Fin d) Real E := Module.finBasis Real E
  refine (contMDiff_multilinearSection_iff_coord (TangentSpace I)
    (∞ : WithTop ℕ∞) b F).mpr ?_
  intro σ x₀
  have hcoeff :
      ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M =>
          A y (fun q : Fin 4 => freezeMiddle04Slots (I := I) x₀ σ Y Z q y))
        x₀ := by
    let v : Fin 4 -> (y : M) -> TangentSpace I y :=
      fun q y => freezeMiddle04Slots (I := I) x₀ σ Y Z q y
    have hv : ∀ q : Fin 4,
        ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
          (fun y : M =>
            TotalSpace.mk' E (E := fun x : M => TangentSpace I x) y (v q y)) x₀ := by
      intro q
      fin_cases q
      · exact (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
          (coordinateFrameSet_open (I := I) x₀)
          (coordinateFrameAt_mem (I := I) x₀) (σ 0)
      · exact Y.contMDiff x₀
      · exact Z.contMDiff x₀
      · exact (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
          (coordinateFrameSet_open (I := I) x₀)
          (coordinateFrameAt_mem (I := I) x₀) (σ 1)
    have hA := TensorMultilinear.contMDiffAt_section_apply
      (𝕜 := Real) (I := I) (M := M) (n := 4)
      (T := fun y : M => A y) (A.contMDiff x₀) v hv
    change ContMDiffAt I (modelWithCornersSelf ℝ ℝ) (∞ : WithTop ℕ∞)
      (fun y : M => A y (fun q : Fin 4 => v q y)) x₀ at hA
    simpa only [v] using hA
  refine hcoeff.congr_of_eventuallyEq ?_
  let e := coordinateTrivializationAt (𝕜 := Real) (I := I) x₀
  have hx₀ : x₀ ∈ coordinateFrameSet (𝕜 := Real) (I := I) x₀ :=
    coordinateFrameAt_mem (𝕜 := Real) (I := I) x₀
  filter_upwards [(coordinateFrameSet_open (𝕜 := Real) (I := I) x₀).mem_nhds hx₀]
    with y hy
  rw [continuousMultilinearMap_basis_repr]
  change ((trivializationAt (Tensor0SModel 2 Real E)
      (Bundle.continuousMultilinearMap Real 2 E
        (TangentSpace I : M -> Type _)) x₀
      ⟨y, F y⟩).2)
      (fun a : Fin 2 => b (σ a)) =
    A y (fun q : Fin 4 => freezeMiddle04Slots (I := I) x₀ σ Y Z q y)
  change (tensor0SSpaceFiberContinuousLinearEquiv
      (I := I) (M := M) 2 y (F y)).compContinuousLinearMap
      (fun _ : Fin 2 =>
        (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real y)
      (fun a : Fin 2 => b (σ a)) =
    A y (fun q : Fin 4 => freezeMiddle04Slots (I := I) x₀ σ Y Z q y)
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change F y (fun a : Fin 2 =>
      (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real y
        (b (σ a))) = _
  have hye : y ∈ e.baseSet := by
    simpa [e, coordinateFrameSet] using hy
  have hslot :
      (fun a : Fin 2 =>
        (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real y
          (b (σ a))) =
        vec2 (I := I)
          (coordinateFrameAt (I := I) x₀ (σ 0) y)
          (coordinateFrameAt (I := I) x₀ (σ 1) y) := by
    funext q
    fin_cases q
    · change
        (coordinateTrivializationAt (𝕜 := Real) (I := I) x₀).symmL Real y
            (b (σ 0)) =
          coordinateFrameAt (I := I) x₀ (σ 0) y
      change e.symmL Real y (b (σ 0)) = e.localFrame b (σ 0) y
      rw [Bundle.Trivialization.localFrame_apply_of_mem_baseSet
        (e := e) (b := b) (i := σ 0) hye]
      change e.symmL Real y (b (σ 0)) =
        (e.linearEquivAt Real y hye).symm (b (σ 0))
      rw [e.symmL_apply hye, e.linearEquivAt_symm_apply]
    · change
        (coordinateTrivializationAt (𝕜 := Real) (I := I) x₀).symmL Real y
            (b (σ 1)) =
          coordinateFrameAt (I := I) x₀ (σ 1) y
      change e.symmL Real y (b (σ 1)) = e.localFrame b (σ 1) y
      rw [Bundle.Trivialization.localFrame_apply_of_mem_baseSet
        (e := e) (b := b) (i := σ 1) hye]
      change e.symmL Real y (b (σ 1)) =
        (e.linearEquivAt Real y hye).symm (b (σ 1))
      rw [e.symmL_apply hye, e.linearEquivAt_symm_apply]
  rw [hslot]
  rw [freezeFirstTwo0S_apply]
  rw [Tensor0SSpace.domDomCongr_apply]
  rw [metricTrace_input_vec2_eq_vec4]
  rw [freezeMiddle04Slots_vec4]
  congr 1
  funext q
  fin_cases q <;> simp [covariantFourTracePerm, DifferentialGeometry.Geometry.Curvature.vec4]

@[simp] theorem freezeMiddle04Field_apply
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (x : M) :
    freezeMiddle04Field (I := I) (M := M) A Y Z x =
      freezeFirstTwo0S (I := I)
        ((A x).domDomCongr covariantFourTracePerm)
        (vec2 (I := I) (Y x) (Z x)) := by
  unfold freezeMiddle04Field
  rfl

theorem differential_metricTrace_eq_trace_totalNabla_inBasis
    [T2Space M] [IsManifold I 1 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (X : TangentSpace I x) :
    let traceA : M -> Real := fun y => metricTracePair0SAt (I := I) g (A y)
    let nablaA :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov A x
    let dTrace := differential1FormFun (I := I) traceA x
    dTrace (fun _ : Fin 1 => X) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * nablaA (vec3 (I := I) X (basis i) (basis j)) := by
  classical
  let traceA : M -> Real := fun y => metricTracePair0SAt (I := I) g (A y)
  let nablaA :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov A x
  let dTrace := differential1FormFun (I := I) traceA x
  let Xsec : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x X).choose
  have hXsec : Xsec x = X :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x X).choose_spec
  have hinner :=
    inner0S_two_nabla (I := I) cov g hmc
      (Tensor0SBundle.metricTensorField (I := I) g) A Xsec x
  have hmetric :
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 cov Xsec
        (Tensor0SBundle.metricTensorField (I := I) g) x = 0 :=
    Tensor0SBundle.nabla_metric_zero (I := I) cov g hmc Xsec x
  have htrace :
      mvfderiv (I := I) traceA x (Xsec x) =
        metricTracePair0SAt (I := I) g
          (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov Xsec A x) := by
    have hfun :
        traceA =
          fun y : M =>
            inner0S (I := I) g y 2
              (Tensor0SBundle.metricTensorField (I := I) g y) (A y) := by
      funext y
      simp [traceA, metricTracePair0SAt, metricTrace_metricField_eq0S]
    have hzero :
        inner0S (I := I) g x 2
          (0 : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
          (A x) = 0 := by
      change (((tensor0SMetricData (I := I) g x 2).flat)
          (0 : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x))
          (A x) = 0
      have hflat :
          (tensor0SMetricData (I := I) g x 2).flat
            (0 : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
              2 x) = 0 := by
        exact LinearMap.map_zero
          ((tensor0SMetricData (I := I) g x 2).flat.toLinearMap :
            Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
              2 x →ₗ[Real]
            Module.Dual Real
              (Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                2 x))
      rw [hflat]
      rfl
    rw [hfun]
    rw [hinner, hmetric]
    rw [hzero]
    simp [metricTracePair0SAt, metricTrace_metricField_eq0S]
  have hnabla :
      ∀ i j : Idx,
        nablaA (vec3 (I := I) X (basis i) (basis j)) =
          nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov Xsec A x (vec2 (I := I) (basis i) (basis j)) := by
    intro i j
    have h :=
      totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 2 cov Xsec A x
        (vec2 (I := I) (basis i) (basis j))
    simpa [nablaA, hXsec, metricTrace_finCons_vec2_eq_vec3 (I := I)] using h
  calc
    dTrace (fun _ : Fin 1 => X)
        = mvfderiv (I := I) traceA x X := by
            simp [dTrace, differential1FormFun_apply_eq_mvfderiv]
    _ = mvfderiv (I := I) traceA x (Xsec x) := by
            rw [hXsec]
    _ = metricTracePair0SAt (I := I) g
          (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov Xsec A x) := htrace
    _ = ∑ i : Idx, ∑ j : Idx,
          gInv i j *
            nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
              2 cov Xsec A x (vec2 (I := I) (basis i) (basis j)) := by
            exact metricTracePair0SAt_eq_sum_basis
              (I := I) g basis gInv hinv
              (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                2 cov Xsec A x)
    _ = ∑ i : Idx, ∑ j : Idx,
          gInv i j * nablaA (vec3 (I := I) X (basis i) (basis j)) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            rw [hnabla i j]

theorem differential_metricTrace_eq_metricTrace_nabla
    [T2Space M] [IsManifold I 1 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (x : M) :
    let traceA : M -> Real := fun y => metricTracePair0SAt (I := I) g (A y)
    differential1FormFun (I := I) traceA x (fun _ : Fin 1 => X x) =
      metricTracePair0SAt (I := I) g
        (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          2 cov X A x) := by
  classical
  let traceA : M -> Real := fun y => metricTracePair0SAt (I := I) g (A y)
  let basis := coordinateFrameAtToBasis (I := I) x
  let gInv : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun i j =>
      inverseMetricFlatModelInChartComponent (I := I) g x i j
        (extChartAt I x x)
  have hinv :
      MetricInverseInBasis (I := I) (M := M) g x basis gInv := by
    simpa [basis, gInv] using
      (inverseMetricFlatModelInChart_metricInverseInBasis_center (I := I) g x)
  have htrace :=
    differential_metricTrace_eq_trace_totalNabla_inBasis (I := I) (M := M) cov g hmc A basis gInv hinv (X x)
  have htot :
      ∀ i j : CoordinateIdx (𝕜 := Real) E,
        totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov A x (vec3 (I := I) (X x) (basis i) (basis j)) =
          nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov X A x (vec2 (I := I) (basis i) (basis j)) := by
    intro i j
    have h :=
      totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 2 cov X A x
        (vec2 (I := I) (basis i) (basis j))
    simpa [metricTrace_finCons_vec2_eq_vec3 (I := I)] using h
  have hsum :
      metricTracePair0SAt (I := I) g
          (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov X A x) =
        ∑ i : CoordinateIdx (𝕜 := Real) E,
          ∑ j : CoordinateIdx (𝕜 := Real) E,
            gInv i j *
              nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                2 cov X A x (vec2 (I := I) (basis i) (basis j)) := by
    exact metricTracePair0SAt_eq_sum_basis
      (I := I) g basis gInv hinv
      (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov X A x)
  dsimp [traceA] at htrace ⊢
  calc
    differential1FormFun (I := I)
        (fun y : M => metricTracePair0SAt (I := I) g (A y)) x
        (fun _ : Fin 1 => X x)
        =
      ∑ i : CoordinateIdx (𝕜 := Real) E,
        ∑ j : CoordinateIdx (𝕜 := Real) E,
          gInv i j *
            totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
              2 cov A x (vec3 (I := I) (X x) (basis i) (basis j)) := htrace
    _ =
      ∑ i : CoordinateIdx (𝕜 := Real) E,
        ∑ j : CoordinateIdx (𝕜 := Real) E,
          gInv i j *
            nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
              2 cov X A x (vec2 (I := I) (basis i) (basis j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [htot i j]
    _ =
      metricTracePair0SAt (I := I) g
        (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          2 cov X A x) := hsum.symm

end

end DifferentialGeometry.Tensor.RSTensor
end
-- ====== end DifferentialGeometry/Geometry/Connection/MetricTrace/CovariantTwoTensor.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/MetricTrace/Higher.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Tensor.RSTensor

noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle Filter
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem headFreezeNabla
    [T2Space M] [IsManifold I 1 M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3)
    (X Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    {x : M}
    (hYzero : ((cov (fun p : M => Y p) x) (X x)) = 0)
    (U V : TangentSpace I x) :
    let B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2 :=
      freezeHead03Field (I := I) (M := M) A Y
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov B x (vec3 (I := I) (X x) U V) =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 cov A x (vec4 (I := I) (X x) (Y x) U V) := by
  classical
  let B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
    freezeHead03Field (I := I) (M := M) A Y
  obtain ⟨Usec, hUsec, hUcov⟩ :=
    TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x U
  obtain ⟨Vsec, hVsec, hVcov⟩ :=
    TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x V
  let V2 : Fin 2 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)
    | ⟨0, _⟩ => Usec
    | ⟨1, _⟩ => Vsec
  let V3 : Fin 3 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)
    | ⟨0, _⟩ => Y
    | ⟨1, _⟩ => Usec
    | ⟨2, _⟩ => Vsec
  have hBtot :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov X B x (vec2 (I := I) U V)
  have hAtot :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 3 cov X A x (vec3 (I := I) (Y x) U V)
  have hBeval :=
    nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V2 B x
  have hAeval :=
    nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V3 A x
  have hderiv :
      mvfderiv (I := I)
          (fun p : M => B p (fun a : Fin 2 => V2 a p)) x (X x) =
        mvfderiv (I := I)
          (fun p : M => A p (fun a : Fin 3 => V3 a p)) x (X x) := by
    have hfun :
        (fun p : M => B p (fun a : Fin 2 => V2 a p)) =
          fun p : M => A p (fun a : Fin 3 => V3 a p) := by
      funext p
      have hV2p :
          (fun a : Fin 2 => V2 a p) =
            vec2 (I := I) (Usec p) (Vsec p) := by
        funext a
        fin_cases a <;> rfl
      have hV3p :
          (fun a : Fin 3 => V3 a p) =
            vec3 (I := I) (Y p) (Usec p) (Vsec p) := by
        funext a
        fin_cases a <;> rfl
      rw [hV2p, hV3p]
      simp [B, metricTrace_tensor0S_curry_apply_cons, metricTrace_finCons_vec2_eq_vec3]
    rw [hfun]
  have hBcorr :
      (∑ a : Fin 2,
        B x
          (Function.update (fun b : Fin 2 => V2 b x) a
            ((cov (fun p : M => V2 a p) x) (X x)))) = 0 := by
    rw [Fin.sum_univ_two]
    simp [V2, hUcov X, hVcov X, metricTrace_tensor0S_update_zero]
  have hAcorr :
      (∑ a : Fin 3,
        A x
          (Function.update (fun b : Fin 3 => V3 b x) a
            ((cov (fun p : M => V3 a p) x) (X x)))) = 0 := by
    rw [Fin.sum_univ_three]
    simp [V3, hYzero, hUcov X, hVcov X, metricTrace_tensor0S_update_zero]
  calc
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov B x (vec3 (I := I) (X x) U V)
        =
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov X B x (vec2 (I := I) U V) := by
        simpa [metricTrace_finCons_vec2_eq_vec3 (I := I), hUsec, hVsec] using hBtot
    _ =
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 cov X A x (vec3 (I := I) (Y x) U V) := by
        have hV2x :
            (fun a : Fin 2 => V2 a x) = vec2 (I := I) U V := by
          funext a
          fin_cases a <;> simp [V2, hUsec, hVsec, DifferentialGeometry.Geometry.Curvature.vec2]
        have hV3x :
            (fun a : Fin 3 => V3 a x) =
              vec3 (I := I) (Y x) U V := by
          funext a
          fin_cases a <;> simp [V3, hUsec, hVsec, DifferentialGeometry.Geometry.Curvature.vec3]
        rw [← hV2x, ← hV3x]
        rw [hBeval, hAeval, hderiv, hBcorr, hAcorr]
    _ =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 cov A x (vec4 (I := I) (X x) (Y x) U V) := by
        simpa [metricTrace_finCons_vec3_eq_vec4 (I := I)] using hAtot.symm

theorem nabla2Trace02
    [T2Space M] [IsManifold I 1 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (X Y : TangentSpace I x) :
    let traceA : M -> Real := fun y => metricTracePair0SAt (I := I) g (A y)
    let htrace : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) traceA :=
      trace02_smooth (I := I) g A
    let HessTrace := hessianSec (I := I) cov hcov traceA htrace
    let nablaA :=
      totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov A (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          2 cov hcov A)
    let nabla2A :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 cov nablaA x
    HessTrace x (vec2 (I := I) X Y) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * nabla2A (vec4 (I := I) X Y (basis i) (basis j)) := by
  classical
  let traceA : M -> Real := fun y => metricTracePair0SAt (I := I) g (A y)
  let htrace : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) traceA :=
    trace02_smooth (I := I) g A
  let HessTrace := hessianSec (I := I) cov hcov traceA htrace
  let nablaA :=
    totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov A (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
        2 cov hcov A)
  let nabla2A :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      3 cov nablaA x
  obtain ⟨Xsec, hXsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x X
  obtain ⟨Ysec, hYsec, hYcov⟩ :=
    TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x Y
  let B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
    freezeHead03Field (I := I) (M := M) nablaA Ysec
  have hfirst :
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov A nablaA := by
    simpa [nablaA] using
      (totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov A
        (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          2 cov hcov A))
  have hB_eq_nabla (p : M) :
      B p =
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          2 cov Ysec A p := by
    let basisp := coordinateFrameAtToBasis (I := I) p
    apply ext0S_basis (I := I) basisp
    intro slots
    have hslots :
        (fun a : Fin 2 => basisp (slots a)) =
          vec2 (I := I) (basisp (slots 0)) (basisp (slots 1)) := by
      funext a
      fin_cases a <;> rfl
    simp only [component0S_apply]
    rw [hslots]
    have hreal := hfirst Ysec p
      (vec2 (I := I) (basisp (slots 0)) (basisp (slots 1)))
    have hcurry :
        B p (vec2 (I := I) (basisp (slots 0)) (basisp (slots 1))) =
          nablaA p (vec3 (I := I) (Ysec p)
            (basisp (slots 0)) (basisp (slots 1))) := by
      simp [B, metricTrace_tensor0S_curry_apply_cons, metricTrace_finCons_vec2_eq_vec3]
    rw [hcurry]
    simpa [metricTrace_finCons_vec2_eq_vec3 (I := I)] using hreal
  have hdu_fun :
      (fun p : M =>
          duSec (I := I) traceA htrace p (fun _ : Fin 1 => Ysec p)) =
        fun p : M => metricTracePair0SAt (I := I) g (B p) := by
    funext p
    have hd := differential_metricTrace_eq_metricTrace_nabla (I := I) (M := M) cov g hmc A Ysec p
    dsimp [traceA] at hd
    rw [duSec_apply]
    change differential1FormFun (I := I)
        (fun y : M => metricTracePair0SAt (I := I) g (A y)) p
        (fun _ : Fin 1 => Ysec p) =
      metricTracePair0SAt (I := I) g (B p)
    rw [hd]
    rw [hB_eq_nabla p]
    rfl
  have hHessEval :=
    hessianSec_nabla (I := I) cov hcov traceA htrace x Xsec (Ysec x)
  let V1 : Fin 1 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)
    | _ => Ysec
  have heval :=
    nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov Xsec V1 (duSec (I := I) traceA htrace) x
  have hcorr :
      (∑ a : Fin 1,
        duSec (I := I) traceA htrace x
          (Function.update (fun b : Fin 1 => V1 b x) a
            ((cov (fun p : M => V1 a p) x) (Xsec x)))) = 0 := by
    rw [Fin.sum_univ_one]
    simp [V1, hYcov Xsec, metricTrace_tensor0S_update_zero]
  have hleft :
      HessTrace x (vec2 (I := I) X Y) =
        differential1FormFun (I := I)
          (fun y : M => metricTracePair0SAt (I := I) g (B y)) x
          (fun _ : Fin 1 => X) := by
    calc
      HessTrace x (vec2 (I := I) X Y)
          = HessTrace x (vec2 (I := I) (Xsec x) (Ysec x)) := by
              rw [hXsec, hYsec]
      _ =
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          1 cov Xsec (duSec (I := I) traceA htrace) x
          (fun _ : Fin 1 => Ysec x) := by
          simpa [HessTrace] using hHessEval
      _ =
        mvfderiv (I := I)
            (fun p : M =>
              duSec (I := I) traceA htrace p (fun a : Fin 1 => V1 a p))
            x (Xsec x) := by
          have hV1x :
              (fun a : Fin 1 => V1 a x) = fun _ : Fin 1 => Ysec x := by
            funext a
            fin_cases a
            rfl
          rw [← hV1x]
          rw [heval, hcorr]
          ring
      _ =
        mvfderiv (I := I)
            (fun y : M => metricTracePair0SAt (I := I) g (B y))
            x (Xsec x) := by
          rw [hdu_fun]
      _ =
        differential1FormFun (I := I)
          (fun y : M => metricTracePair0SAt (I := I) g (B y)) x
          (fun _ : Fin 1 => X) := by
          simp [differential1FormFun_apply_eq_mvfderiv, hXsec]
  have htraceB := differential_metricTrace_eq_metricTrace_nabla (I := I) (M := M) cov g hmc B Xsec x
  have htraceB_sum :
      metricTracePair0SAt (I := I) g
          (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov Xsec B x) =
        ∑ i : Idx, ∑ j : Idx,
          gInv i j *
            nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
              2 cov Xsec B x (vec2 (I := I) (basis i) (basis j)) := by
    exact metricTracePair0SAt_eq_sum_basis
      (I := I) g basis gInv hinv
      (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov Xsec B x)
  calc
    HessTrace x (vec2 (I := I) X Y)
        =
      differential1FormFun (I := I)
        (fun y : M => metricTracePair0SAt (I := I) g (B y)) x
        (fun _ : Fin 1 => X) := hleft
    _ =
      metricTracePair0SAt (I := I) g
        (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          2 cov Xsec B x) := by
        simpa [hXsec] using htraceB
    _ =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov Xsec B x (vec2 (I := I) (basis i) (basis j)) :=
        htraceB_sum
    _ =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * nabla2A (vec4 (I := I) X Y (basis i) (basis j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hfreeze :=
          headFreezeNabla (I := I) (M := M) cov nablaA Xsec Ysec
            (hYcov Xsec) (basis i) (basis j)
        have hBtot :=
          totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
            (I := I) (M := M) 2 cov Xsec B x
            (vec2 (I := I) (basis i) (basis j))
        have hBtot' :
            nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                2 cov Xsec B x (vec2 (I := I) (basis i) (basis j)) =
              totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I)
                (M := M) 2 cov B x
                (vec3 (I := I) (Xsec x) (basis i) (basis j)) := by
          simpa [metricTrace_finCons_vec2_eq_vec3 (I := I)] using hBtot.symm
        have h := hBtot'.trans hfreeze
        simpa [B, nabla2A, hXsec, hYsec, metricTrace_finCons_vec2_eq_vec3 (I := I)] using h

private theorem tailFreezeNabla
    [T2Space M] [IsManifold I 1 M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (X Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    {x : M}
    (hYzero : ((cov (fun p : M => Y p) x) (X x)) = 0)
    (hZzero : ((cov (fun p : M => Z p) x) (X x)) = 0)
    (U V : TangentSpace I x) :
    let B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2 :=
      freezeTail04Field (I := I) (M := M) A Y Z
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov B x (vec3 (I := I) (X x) U V) =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov A x (Fin.cons (X x) (vec4 (I := I) U V (Y x) (Z x))) := by
  classical
  let B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
    freezeTail04Field (I := I) (M := M) A Y Z
  obtain ⟨Usec, hUsec, hUcov⟩ :=
    TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x U
  obtain ⟨Vsec, hVsec, hVcov⟩ :=
    TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x V
  let V2 : Fin 2 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)
    | ⟨0, _⟩ => Usec
    | ⟨1, _⟩ => Vsec
  let V4 : Fin 4 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)
    | ⟨0, _⟩ => Usec
    | ⟨1, _⟩ => Vsec
    | ⟨2, _⟩ => Y
    | ⟨3, _⟩ => Z
  have hBtot :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov X B x (vec2 (I := I) U V)
  have hAtot :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 4 cov X A x
      (vec4 (I := I) U V (Y x) (Z x))
  have hBeval :=
    nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V2 B x
  have hAeval :=
    nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V4 A x
  have hderiv :
      mvfderiv (I := I)
          (fun p : M => B p (fun a : Fin 2 => V2 a p)) x (X x) =
        mvfderiv (I := I)
          (fun p : M => A p (fun a : Fin 4 => V4 a p)) x (X x) := by
    have hfun :
        (fun p : M => B p (fun a : Fin 2 => V2 a p)) =
          fun p : M => A p (fun a : Fin 4 => V4 a p) := by
      funext p
      have hV2p :
          (fun a : Fin 2 => V2 a p) =
            vec2 (I := I) (Usec p) (Vsec p) := by
        funext a
        fin_cases a <;> rfl
      have hV4p :
          (fun a : Fin 4 => V4 a p) =
            vec4 (I := I) (Usec p) (Vsec p) (Y p) (Z p) := by
        funext a
        fin_cases a <;> rfl
      rw [hV2p, hV4p]
      simp [B, metricTrace_input_vec2_eq_vec4]
    rw [hfun]
  have hBcorr :
      (∑ a : Fin 2,
        B x
          (Function.update (fun b : Fin 2 => V2 b x) a
            ((cov (fun p : M => V2 a p) x) (X x)))) = 0 := by
    rw [Fin.sum_univ_two]
    simp [V2, hUcov X, hVcov X, metricTrace_tensor0S_update_zero]
  have hAcorr :
      (∑ a : Fin 4,
        A x
          (Function.update (fun b : Fin 4 => V4 b x) a
            ((cov (fun p : M => V4 a p) x) (X x)))) = 0 := by
    rw [Fin.sum_univ_four]
    simp [V4, hUcov X, hVcov X, hYzero, hZzero, metricTrace_tensor0S_update_zero]
  calc
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov B x (vec3 (I := I) (X x) U V)
        =
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov X B x (vec2 (I := I) U V) := by
        simpa [metricTrace_finCons_vec2_eq_vec3 (I := I), hUsec, hVsec] using hBtot
    _ =
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov X A x (vec4 (I := I) U V (Y x) (Z x)) := by
        have hV2x :
            (fun a : Fin 2 => V2 a x) = vec2 (I := I) U V := by
          funext a
          fin_cases a <;> simp [V2, hUsec, hVsec, DifferentialGeometry.Geometry.Curvature.vec2]
        have hV4x :
            (fun a : Fin 4 => V4 a x) =
              vec4 (I := I) U V (Y x) (Z x) := by
          funext a
          fin_cases a <;> simp [V4, hUsec, hVsec, DifferentialGeometry.Geometry.Curvature.vec4]
        rw [← hV2x, ← hV4x]
        rw [hBeval, hAeval, hderiv, hBcorr, hAcorr]
    _ =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov A x (Fin.cons (X x) (vec4 (I := I) U V (Y x) (Z x))) := by
        simpa [hUsec, hVsec] using hAtot.symm

private theorem middleFreezeNabla
    [T2Space M] [IsManifold I 1 M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (X Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    {x : M}
    (hYzero : ((cov (fun p : M => Y p) x) (X x)) = 0)
    (hZzero : ((cov (fun p : M => Z p) x) (X x)) = 0)
    (U V : TangentSpace I x) :
    let B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2 :=
      freezeMiddle04Field (I := I) (M := M) A Y Z
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov B x (vec3 (I := I) (X x) U V) =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov A x (Fin.cons (X x) (vec4 (I := I) U (Y x) (Z x) V)) := by
  classical
  let B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
    freezeMiddle04Field (I := I) (M := M) A Y Z
  obtain ⟨Usec, hUsec, hUcov⟩ :=
    TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x U
  obtain ⟨Vsec, hVsec, hVcov⟩ :=
    TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x V
  let V2 : Fin 2 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)
    | ⟨0, _⟩ => Usec
    | ⟨1, _⟩ => Vsec
  let V4 : Fin 4 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)
    | ⟨0, _⟩ => Usec
    | ⟨1, _⟩ => Y
    | ⟨2, _⟩ => Z
    | ⟨3, _⟩ => Vsec
  have hBtot :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov X B x (vec2 (I := I) U V)
  have hAtot :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 4 cov X A x
      (vec4 (I := I) U (Y x) (Z x) V)
  have hBeval :=
    nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V2 B x
  have hAeval :=
    nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V4 A x
  have hderiv :
      mvfderiv (I := I)
          (fun p : M => B p (fun a : Fin 2 => V2 a p)) x (X x) =
        mvfderiv (I := I)
          (fun p : M => A p (fun a : Fin 4 => V4 a p)) x (X x) := by
    have hfun :
        (fun p : M => B p (fun a : Fin 2 => V2 a p)) =
          fun p : M => A p (fun a : Fin 4 => V4 a p) := by
      funext p
      have hV2p :
          (fun a : Fin 2 => V2 a p) =
            vec2 (I := I) (Usec p) (Vsec p) := by
        funext a
        fin_cases a <;> rfl
      have hV4p :
          (fun a : Fin 4 => V4 a p) =
            vec4 (I := I) (Usec p) (Y p) (Z p) (Vsec p) := by
        funext a
        fin_cases a <;> rfl
      rw [hV2p, hV4p]
      simp only [B, freezeMiddle04Field_apply, freezeFirstTwo0S_apply]
      rw [metricTrace_input_vec2_eq_vec4]
      change (A p) (fun i =>
        vec4 (I := I) (Usec p) (Vsec p) (Y p) (Z p) (covariantFourTracePerm i)) = _
      apply congrArg (A p)
      funext q
      fin_cases q <;> simp [covariantFourTracePerm, DifferentialGeometry.Geometry.Curvature.vec4]
    rw [hfun]
  have hBcorr :
      (∑ a : Fin 2,
        B x
          (Function.update (fun b : Fin 2 => V2 b x) a
            ((cov (fun p : M => V2 a p) x) (X x)))) = 0 := by
    rw [Fin.sum_univ_two]
    simp [V2, hUcov X, hVcov X, metricTrace_tensor0S_update_zero]
  have hAcorr :
      (∑ a : Fin 4,
        A x
          (Function.update (fun b : Fin 4 => V4 b x) a
            ((cov (fun p : M => V4 a p) x) (X x)))) = 0 := by
    rw [Fin.sum_univ_four]
    simp [V4, hUcov X, hYzero, hZzero, hVcov X, metricTrace_tensor0S_update_zero]
  calc
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov B x (vec3 (I := I) (X x) U V)
        =
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov X B x (vec2 (I := I) U V) := by
        simpa [metricTrace_finCons_vec2_eq_vec3 (I := I), hUsec, hVsec] using hBtot
    _ =
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov X A x (vec4 (I := I) U (Y x) (Z x) V) := by
        have hV2x :
            (fun a : Fin 2 => V2 a x) = vec2 (I := I) U V := by
          funext a
          fin_cases a <;> simp [V2, hUsec, hVsec, DifferentialGeometry.Geometry.Curvature.vec2]
        have hV4x :
            (fun a : Fin 4 => V4 a x) =
              vec4 (I := I) U (Y x) (Z x) V := by
          funext a
          fin_cases a <;> simp [V4, hUsec, hVsec, DifferentialGeometry.Geometry.Curvature.vec4]
        rw [← hV2x, ← hV4x]
        rw [hBeval, hAeval, hderiv, hBcorr, hAcorr]
    _ =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov A x (Fin.cons (X x) (vec4 (I := I) U (Y x) (Z x) V)) := by
        simpa [hUsec, hVsec] using hAtot.symm

theorem nabla_metricTraceCovariantFourField
    [T2Space M] [IsManifold I 1 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (X Y Z : TangentSpace I x) :
    let traceA := metricTraceCovariantFourField (I := I) (M := M) g A
    let nablaA :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov A x
    let nablaTraceA :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov traceA x
    nablaTraceA (vec3 (I := I) X Y Z) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * nablaA (Fin.cons X (vec4 (I := I) (basis i) Y Z (basis j))) := by
  classical
  let traceA := metricTraceCovariantFourField (I := I) (M := M) g A
  let nablaA :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 cov A x
  let nablaTraceA :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov traceA x
  obtain ⟨Xsec, hXsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x X
  obtain ⟨Ysec, hYsec, hYcov⟩ :=
    TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x Y
  obtain ⟨Zsec, hZsec, hZcov⟩ :=
    TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x Z
  let B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
    freezeMiddle04Field (I := I) (M := M) A Ysec Zsec
  let traceB : M -> Real := fun y => metricTracePair0SAt (I := I) g (B y)
  let dTraceB := differential1FormFun (I := I) traceB x
  let V2 : Fin 2 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)
    | ⟨0, _⟩ => Ysec
    | ⟨1, _⟩ => Zsec
  have htot :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov Xsec traceA x (vec2 (I := I) Y Z)
  have heval :=
    nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov Xsec V2 traceA x
  have hfun :
      (fun p : M => traceA p (fun a : Fin 2 => V2 a p)) = traceB := by
    funext p
    have hV2p :
        (fun a : Fin 2 => V2 a p) = vec2 (I := I) (Ysec p) (Zsec p) := by
      funext a
      fin_cases a <;> rfl
    rw [hV2p]
    simp [traceA, traceB, B, metricTraceFirstTwo0SAt]
  have hcorr :
      (∑ a : Fin 2,
        traceA x
          (Function.update (fun b : Fin 2 => V2 b x) a
            ((cov (fun p : M => V2 a p) x) (Xsec x)))) = 0 := by
    rw [Fin.sum_univ_two]
    simp [traceA, V2, hYcov Xsec, hZcov Xsec, metricTrace_tensor0S_update_zero]
  have hleft :
      nablaTraceA (vec3 (I := I) X Y Z) =
        dTraceB (fun _ : Fin 1 => X) := by
    calc
      nablaTraceA (vec3 (I := I) X Y Z)
          =
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          2 cov Xsec traceA x (vec2 (I := I) Y Z) := by
          simpa [nablaTraceA, hXsec, metricTrace_finCons_vec2_eq_vec3 (I := I)] using htot
      _ = mvfderiv (I := I) traceB x (Xsec x) := by
          have hV2x :
              (fun a : Fin 2 => V2 a x) = vec2 (I := I) Y Z := by
            funext a
            fin_cases a <;> simp [V2, hYsec, hZsec, DifferentialGeometry.Geometry.Curvature.vec2]
          rw [← hV2x]
          rw [heval, hcorr]
          rw [hfun]
          ring
      _ = dTraceB (fun _ : Fin 1 => X) := by
          simp [dTraceB, differential1FormFun_apply_eq_mvfderiv, hXsec]
  have htrace02 :
      dTraceB (fun _ : Fin 1 => X) =
        ∑ i : Idx, ∑ j : Idx,
          gInv i j *
            (totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
              2 cov B x) (vec3 (I := I) X (basis i) (basis j)) := by
    simpa [B, traceB, dTraceB] using
      differential_metricTrace_eq_trace_totalNabla_inBasis (I := I) (M := M) cov g hmc B basis gInv hinv X
  dsimp
  rw [hleft, htrace02]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun z : ℝ => gInv i j * z)
  have hfreeze :=
    middleFreezeNabla (I := I) (M := M) cov A Xsec Ysec Zsec
      (hYcov Xsec) (hZcov Xsec) (basis i) (basis j)
  simpa [B, nablaA, hXsec, hYsec, hZsec] using hfreeze

end

end DifferentialGeometry.Tensor.RSTensor
end
-- ====== end DifferentialGeometry/Geometry/Connection/MetricTrace/Higher.lean ======
