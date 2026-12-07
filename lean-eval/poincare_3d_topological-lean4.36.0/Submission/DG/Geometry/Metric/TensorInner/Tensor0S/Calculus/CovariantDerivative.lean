-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Coordinates/NablaComponents/TwoTensor.lean, DifferentialGeometry/Geometry/Metric/TensorInner/Tensor0S/Algebra/Product.lean, DifferentialGeometry/Geometry/Metric/TensorInner/Tensor0S/Calculus/CovariantDerivative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Coordinates.NablaComponents.Basic
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.Expansion
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import Submission.DG.Geometry.Coordinates.MetricCompatibility.Coordinate
import Submission.DG.Geometry.Coordinates.NablaComponents.Tensor0S

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Coordinates/NablaComponents/TwoTensor.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Tensor.Coordinates

open Bundle Set DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorLieDeriv
open scoped BigOperators Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I 1 M] [IsManifold I 2 M] [h_mfd : IsManifold I ∞ M]

omit [CompleteSpace 𝕜] [IsManifold I 2 M] in
theorem tensor0S_two_eval_coordFrame_sum
    {x₀ : M}
    (Ax : Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) 2 x₀)
    (Y Z : TangentSpace I x₀) :
    Ax (fun q : Fin 2 => if q = 0 then Y else Z) =
      ∑ i : CoordinateIdx (𝕜 := 𝕜) E, ∑ j : CoordinateIdx (𝕜 := 𝕜) E,
        (coordinateFrameAtToBasis (I := I) x₀).coord i Y *
          (coordinateFrameAtToBasis (I := I) x₀).coord j Z *
          Ax (fun q : Fin 2 =>
            if q = 0 then coordinateFrameAt (I := I) x₀ i x₀
            else coordinateFrameAt (I := I) x₀ j x₀) := by
  classical
  let b := coordinateFrameAtToBasis (I := I) x₀
  let pair : TangentSpace I x₀ -> TangentSpace I x₀ -> Fin 2 -> TangentSpace I x₀ :=
    fun U V q => if q = 0 then U else V
  have hslot0 (W : TangentSpace I x₀) :
      Ax (pair Y W) =
        ∑ i : CoordinateIdx (𝕜 := 𝕜) E, b.coord i Y * Ax (pair (b i) W) := by
    have hupdate (w : TangentSpace I x₀) :
        Function.update (pair Y W) (0 : Fin 2) w = pair w W := by
      funext q
      fin_cases q <;> simp [pair]
    have hmap :=
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x₀ Ax).toMultilinearMap.map_update_sum
      (Finset.univ : Finset (CoordinateIdx (𝕜 := 𝕜) E)) (0 : Fin 2)
      (fun i : CoordinateIdx (𝕜 := 𝕜) E => b.coord i Y • b i) (pair Y W)
    change
      tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x₀ Ax
          (Function.update (pair Y W) 0
            (∑ i : CoordinateIdx (𝕜 := 𝕜) E, b.coord i Y • b i)) =
        ∑ i : CoordinateIdx (𝕜 := 𝕜) E,
          tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x₀ Ax
            (Function.update (pair Y W) 0 (b.coord i Y • b i)) at hmap
    calc
      Ax (pair Y W)
          = Ax (Function.update (pair Y W) (0 : Fin 2)
              (∑ i : CoordinateIdx (𝕜 := 𝕜) E, b.coord i Y • b i)) := by
            rw [hupdate]
            congr 1
            funext q
            fin_cases q
            · exact (b.sum_repr Y).symm
            · simp [pair]
      _ = ∑ i : CoordinateIdx (𝕜 := 𝕜) E,
            b.coord i Y *
              Ax (Function.update (pair Y W) (0 : Fin 2) (b i)) := by
            simpa [tensor0SSpaceFiberContinuousLinearEquiv_apply_apply] using hmap
      _ = ∑ i : CoordinateIdx (𝕜 := 𝕜) E, b.coord i Y * Ax (pair (b i) W) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hupdate]
  have hslot1 (V : TangentSpace I x₀) :
      Ax (pair V Z) =
        ∑ j : CoordinateIdx (𝕜 := 𝕜) E, b.coord j Z * Ax (pair V (b j)) := by
    have hupdate (w : TangentSpace I x₀) :
        Function.update (pair V Z) (1 : Fin 2) w = pair V w := by
      funext q
      fin_cases q <;> simp [pair]
    have hmap :=
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x₀ Ax).toMultilinearMap.map_update_sum
      (Finset.univ : Finset (CoordinateIdx (𝕜 := 𝕜) E)) (1 : Fin 2)
      (fun j : CoordinateIdx (𝕜 := 𝕜) E => b.coord j Z • b j) (pair V Z)
    change
      tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x₀ Ax
          (Function.update (pair V Z) 1
            (∑ j : CoordinateIdx (𝕜 := 𝕜) E, b.coord j Z • b j)) =
        ∑ j : CoordinateIdx (𝕜 := 𝕜) E,
          tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x₀ Ax
            (Function.update (pair V Z) 1 (b.coord j Z • b j)) at hmap
    calc
      Ax (pair V Z)
          = Ax (Function.update (pair V Z) (1 : Fin 2)
              (∑ j : CoordinateIdx (𝕜 := 𝕜) E, b.coord j Z • b j)) := by
            rw [hupdate]
            congr 1
            funext q
            fin_cases q
            · simp [pair]
            · exact (b.sum_repr Z).symm
      _ = ∑ j : CoordinateIdx (𝕜 := 𝕜) E,
            b.coord j Z *
              Ax (Function.update (pair V Z) (1 : Fin 2) (b j)) := by
            simpa [tensor0SSpaceFiberContinuousLinearEquiv_apply_apply] using hmap
      _ = ∑ j : CoordinateIdx (𝕜 := 𝕜) E, b.coord j Z * Ax (pair V (b j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hupdate]
  calc
    Ax (fun q : Fin 2 => if q = 0 then Y else Z)
        = Ax (pair Y Z) := by
          rfl
    _ = ∑ i : CoordinateIdx (𝕜 := 𝕜) E, b.coord i Y * Ax (pair (b i) Z) := by
          exact hslot0 Z
    _ = ∑ i : CoordinateIdx (𝕜 := 𝕜) E,
          b.coord i Y * (∑ j : CoordinateIdx (𝕜 := 𝕜) E, b.coord j Z * Ax (pair (b i) (b j))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hslot1 (b i)]
    _ = ∑ i : CoordinateIdx (𝕜 := 𝕜) E, ∑ j : CoordinateIdx (𝕜 := 𝕜) E,
          b.coord i Y * (b.coord j Z * Ax (pair (b i) (b j))) := by
          simp [Finset.mul_sum]
    _ = ∑ i : CoordinateIdx (𝕜 := 𝕜) E, ∑ j : CoordinateIdx (𝕜 := 𝕜) E,
          b.coord i Y * b.coord j Z * Ax (pair (b i) (b j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = ∑ i : CoordinateIdx (𝕜 := 𝕜) E, ∑ j : CoordinateIdx (𝕜 := 𝕜) E,
          (coordinateFrameAtToBasis (I := I) x₀).coord i Y *
            (coordinateFrameAtToBasis (I := I) x₀).coord j Z *
            Ax (fun q : Fin 2 =>
              if q = 0 then coordinateFrameAt (I := I) x₀ i x₀
              else coordinateFrameAt (I := I) x₀ j x₀) := by
          simp [b, pair]

omit [IsManifold I 2 M] in
omit h_mfd in
theorem tensor0S_two_symm_of_coordFrame
    {Idx : Type*} [Finite Idx]
    {x₀ : M}
    (basis : Module.Basis Idx 𝕜 (TangentSpace I x₀))
    (A : Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) 2 x₀)
    (hcoord : ∀ i j : Idx,
      A (fun q : Fin 2 => if q = 0 then basis i else basis j) =
        A (fun q : Fin 2 => if q = 0 then basis j else basis i)) :
    ∀ Y Z : TangentSpace I x₀,
      A (fun q : Fin 2 => if q = 0 then Y else Z) =
        A (fun q : Fin 2 => if q = 0 then Z else Y) := by
  classical
  let : Fintype Idx := Fintype.ofFinite Idx
  let swapped :
      Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) 2 x₀ :=
    A.domDomCongr (Equiv.swap (0 : Fin 2) 1)
  have htensor : A = swapped := by
    apply ext0S_basis (I := I) basis
    intro slots
    have h := hcoord (slots 0) (slots 1)
    have hslots :
        (fun a => basis (slots a)) =
          fun q : Fin 2 => if q = 0 then basis (slots 0) else basis (slots 1) := by
      funext q
      fin_cases q <;> simp
    have hswap :
        (fun a : Fin 2 =>
            (fun q : Fin 2 => if q = 0 then basis (slots 0) else basis (slots 1))
              ((Equiv.swap (0 : Fin 2) 1) a)) =
          (fun q : Fin 2 => if q = 0 then basis (slots 1) else basis (slots 0)) := by
      funext q
      fin_cases q <;> simp
    change
      A (fun a => basis (slots a)) =
        A (fun a : Fin 2 =>
          (fun b => basis (slots b)) ((Equiv.swap (0 : Fin 2) 1) a))
    rw [hslots, hswap]
    exact h
  intro Y Z
  have h_eval := congrArg
    (fun B :
      Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) 2 x₀ =>
        B (fun q : Fin 2 => if q = 0 then Y else Z)) htensor
  have hswapYZ :
      (fun i : Fin 2 =>
          if (Equiv.swap (0 : Fin 2) 1 i) = 0 then Y else Z) =
        fun q : Fin 2 => if q = 0 then Z else Y := by
    funext q
    fin_cases q <;> simp
  have hswapped_eval :
      swapped (fun q : Fin 2 => if q = 0 then Y else Z) =
        A (fun i : Fin 2 =>
          (fun q : Fin 2 => if q = 0 then Y else Z)
            ((Equiv.swap (0 : Fin 2) 1) i)) := by
    unfold swapped
    exact Tensor0SSpace.domDomCongr_apply (I := I)
      (Equiv.swap (0 : Fin 2) 1) A
      (fun q : Fin 2 => if q = 0 then Y else Z)
  rw [hswapped_eval, hswapYZ] at h_eval
  exact h_eval

section TopRegularity

omit h_mfd in
theorem nabla0S_two_model_coord [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (A : Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (x₀ : M) (j l : CoordinateIdx (𝕜 := 𝕜) E) :
    coordComponent0SAt (I := I)
        (nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
          2 cov X A x₀)
        (fun q : Fin 2 => if q = 0 then j else l) =
      modelDeriv0SAt (I := I) X x₀ (fun x => A x)
        (fun q : Fin 2 => if q = 0 then j else l) -
        ∑ k : CoordinateIdx (𝕜 := 𝕜) E,
          christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
            x₀ (X x₀) j k *
            coordComponent0SAt (I := I) (A x₀)
              (fun q : Fin 2 => if q = 0 then k else l) -
        ∑ k : CoordinateIdx (𝕜 := 𝕜) E,
          christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
            x₀ (X x₀) l k *
            coordComponent0SAt (I := I) (A x₀)
              (fun q : Fin 2 => if q = 0 then j else k) := by
  classical
  let slots : Fin 2 -> CoordinateIdx (𝕜 := 𝕜) E := fun q => if q = 0 then j else l
  have h := nabla0S_model_coordFrame_slots
    (I := I) cov X A x₀ slots
  have hupdate0 (k : CoordinateIdx (𝕜 := 𝕜) E) :
      Function.update slots 0 k = (fun q : Fin 2 => if q = 0 then k else l) := by
    funext q
    fin_cases q <;> simp [slots]
  have hupdate1 (k : CoordinateIdx (𝕜 := 𝕜) E) :
      Function.update slots 1 k = (fun q : Fin 2 => if q = 0 then j else k) := by
    funext q
    fin_cases q <;> simp [slots]
  rw [h]
  simp [slots, Fin.sum_univ_two, hupdate0, hupdate1]
  ring_nf

omit h_mfd in
theorem nabla0S_two_coord [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (A : Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (x₀ : M) (hderiv : ModelDerivEqCoordDeriv0SAt (I := I) X x₀ (fun x => A x))
    (j l : CoordinateIdx (𝕜 := 𝕜) E) :
    coordComponent0SAt (I := I)
        (nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
          2 cov X A x₀)
        (fun q : Fin 2 => if q = 0 then j else l) =
      coordDeriv0SAt (I := I) (fun x => X x) x₀ (fun x => A x)
        (fun q : Fin 2 => if q = 0 then j else l) -
        ∑ k : CoordinateIdx (𝕜 := 𝕜) E,
          christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
            x₀ (X x₀) j k *
            coordComponent0SAt (I := I) (A x₀)
              (fun q : Fin 2 => if q = 0 then k else l) -
        ∑ k : CoordinateIdx (𝕜 := 𝕜) E,
          christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
            x₀ (X x₀) l k *
          coordComponent0SAt (I := I) (A x₀)
              (fun q : Fin 2 => if q = 0 then j else k) := by
  classical
  let slots : Fin 2 -> CoordinateIdx (𝕜 := 𝕜) E := fun q => if q = 0 then j else l
  have h := nabla0S_coordFrame_slots
    (I := I) cov X A x₀ hderiv slots
  have hupdate0 (k : CoordinateIdx (𝕜 := 𝕜) E) :
      Function.update slots 0 k = (fun q : Fin 2 => if q = 0 then k else l) := by
    funext q
    fin_cases q <;> simp [slots]
  have hupdate1 (k : CoordinateIdx (𝕜 := 𝕜) E) :
      Function.update slots 1 k = (fun q : Fin 2 => if q = 0 then j else k) := by
    funext q
    fin_cases q <;> simp [slots]
  rw [h]
  simp [slots, Fin.sum_univ_two, hupdate0, hupdate1]
  ring_nf

omit h_mfd in
theorem nabla0SFun_two_eval_coordFrame [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (A : Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (x₀ : M) (hderiv : ModelDerivEqCoordDeriv0SAt (I := I) X x₀ (fun x => A x))
    (j l : CoordinateIdx (𝕜 := 𝕜) E) :
    (nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      2 cov X A x₀)
        (fun q : Fin 2 =>
          if q = 0 then coordinateFrameAt (I := I) x₀ j x₀
          else coordinateFrameAt (I := I) x₀ l x₀) =
      coordDeriv0SAt (I := I) (fun x => X x) x₀ (fun x => A x)
        (fun q : Fin 2 => if q = 0 then j else l) -
        ∑ k : CoordinateIdx (𝕜 := 𝕜) E,
          christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
            x₀ (X x₀) j k *
            coordComponent0SAt (I := I) (A x₀)
              (fun q : Fin 2 => if q = 0 then k else l) -
        ∑ k : CoordinateIdx (𝕜 := 𝕜) E,
          christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
            x₀ (X x₀) l k *
            coordComponent0SAt (I := I) (A x₀)
              (fun q : Fin 2 => if q = 0 then j else k) := by
  have hslots :
      (fun a : Fin 2 => coordinateFrameAt (I := I) x₀ (if a = 0 then j else l) x₀) =
        fun q : Fin 2 =>
          if q = 0 then coordinateFrameAt (I := I) x₀ j x₀
          else coordinateFrameAt (I := I) x₀ l x₀ := by
    funext q
    by_cases hq : q = 0 <;> simp [hq]
  simpa [coordComponent0SAt, component0S, hslots] using
    nabla0S_two_coord (I := I) cov X A x₀ hderiv j l

omit h_mfd in
theorem nabla0SFun_two_eval_coordFrame_symm_of_symm [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (A : Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (x₀ : M) (hderiv : ModelDerivEqCoordDeriv0SAt (I := I) X x₀ (fun x => A x))
    (hsymm : ∀ y : M, ∀ U V : TangentSpace I y,
      A y (fun q : Fin 2 => if q = 0 then U else V) =
        A y (fun q : Fin 2 => if q = 0 then V else U))
    (j l : CoordinateIdx (𝕜 := 𝕜) E) :
    (nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      2 cov X A x₀)
        (fun q : Fin 2 =>
          if q = 0 then coordinateFrameAt (I := I) x₀ j x₀
          else coordinateFrameAt (I := I) x₀ l x₀) =
      (nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        2 cov X A x₀)
          (fun q : Fin 2 =>
            if q = 0 then coordinateFrameAt (I := I) x₀ l x₀
            else coordinateFrameAt (I := I) x₀ j x₀) := by
  classical
  have hleft := nabla0SFun_two_eval_coordFrame (I := I) cov X A x₀ hderiv j l
  have hright := nabla0SFun_two_eval_coordFrame (I := I) cov X A x₀ hderiv l j
  have hD :
      coordDeriv0SAt (I := I) (fun x => X x) x₀ (fun x => A x)
          (fun q : Fin 2 => if q = 0 then j else l) =
        coordDeriv0SAt (I := I) (fun x => X x) x₀ (fun x => A x)
          (fun q : Fin 2 => if q = 0 then l else j) := by
    unfold coordDeriv0SAt
    congr 2
    funext y
    have hslots :
        (fun a : Fin 2 => coordinateFrameAt (I := I) x₀ (if a = 0 then j else l) y) =
          (fun q : Fin 2 =>
            if q = 0 then coordinateFrameAt (I := I) x₀ j y
            else coordinateFrameAt (I := I) x₀ l y) := by
      funext q
      by_cases hq : q = 0 <;> simp [hq]
    have hslots' :
        (fun a : Fin 2 => coordinateFrameAt (I := I) x₀ (if a = 0 then l else j) y) =
          (fun q : Fin 2 =>
            if q = 0 then coordinateFrameAt (I := I) x₀ l y
            else coordinateFrameAt (I := I) x₀ j y) := by
      funext q
      by_cases hq : q = 0 <;> simp [hq]
    rw [hslots, hslots']
    exact hsymm y _ _
  have hcomp (a b : CoordinateIdx (𝕜 := 𝕜) E) :
      coordComponent0SAt (I := I) (A x₀)
          (fun q : Fin 2 => if q = 0 then a else b) =
        coordComponent0SAt (I := I) (A x₀)
          (fun q : Fin 2 => if q = 0 then b else a) := by
    simp only [coordComponent0SAt, component0S]
    have hslots :
        (fun q : Fin 2 => coordinateFrameAtToBasis (I := I) x₀ (if q = 0 then a else b)) =
          (fun q : Fin 2 =>
            if q = 0 then coordinateFrameAtToBasis (I := I) x₀ a
            else coordinateFrameAtToBasis (I := I) x₀ b) := by
      funext q
      by_cases hq : q = 0 <;> simp [hq]
    have hslots' :
        (fun q : Fin 2 => coordinateFrameAtToBasis (I := I) x₀ (if q = 0 then b else a)) =
          (fun q : Fin 2 =>
            if q = 0 then coordinateFrameAtToBasis (I := I) x₀ b
            else coordinateFrameAtToBasis (I := I) x₀ a) := by
      funext q
      by_cases hq : q = 0 <;> simp [hq]
    rw [hslots, hslots']
    exact hsymm x₀ _ _
  have hsum_left :
      (∑ k : CoordinateIdx (𝕜 := 𝕜) E,
        christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
          x₀ (X x₀) j k *
          coordComponent0SAt (I := I) (A x₀)
            (fun q : Fin 2 => if q = 0 then k else l)) =
      (∑ k : CoordinateIdx (𝕜 := 𝕜) E,
        christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
          x₀ (X x₀) j k *
          coordComponent0SAt (I := I) (A x₀)
            (fun q : Fin 2 => if q = 0 then l else k)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcomp k l]
  have hsum_right :
      (∑ k : CoordinateIdx (𝕜 := 𝕜) E,
        christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
          x₀ (X x₀) l k *
          coordComponent0SAt (I := I) (A x₀)
            (fun q : Fin 2 => if q = 0 then j else k)) =
      (∑ k : CoordinateIdx (𝕜 := 𝕜) E,
        christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
          x₀ (X x₀) l k *
          coordComponent0SAt (I := I) (A x₀)
            (fun q : Fin 2 => if q = 0 then k else j)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcomp j k]
  rw [hleft, hright]
  rw [hD, hsum_left, hsum_right]
  ring

omit h_mfd in
theorem nabla0SFun_two_symm_of_symm [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (A : Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (x₀ : M)
    (hsymm : ∀ y : M, ∀ U V : TangentSpace I y,
      A y (fun q : Fin 2 => if q = 0 then U else V) =
        A y (fun q : Fin 2 => if q = 0 then V else U))
    (Y Z : TangentSpace I x₀) :
    (nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      2 cov X A x₀) (fun q : Fin 2 => if q = 0 then Y else Z) =
      (nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        2 cov X A x₀) (fun q : Fin 2 => if q = 0 then Z else Y) := by
  apply tensor0S_two_symm_of_coordFrame (I := I)
    (coordinateFrameAtToBasis (I := I) x₀)
  intro j l
  simpa [coordinateFrameAt_toBasis_apply] using
    nabla0SFun_two_eval_coordFrame_symm_of_symm
      (I := I) cov X A x₀ (modelDeriv_eq_coordDeriv0SAt (I := I) X x₀ A) hsymm j l

omit h_mfd in
theorem nabla0SFun_two_eval_coordFrame_expanded [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (A : Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (x₀ : M) (hderiv : ModelDerivEqCoordDeriv0SAt (I := I) X x₀ (fun x => A x))
    (Y Z : TangentSpace I x₀) :
    (nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      2 cov X A x₀) (fun q : Fin 2 => if q = 0 then Y else Z) =
      ∑ j : CoordinateIdx (𝕜 := 𝕜) E, ∑ l : CoordinateIdx (𝕜 := 𝕜) E,
        (coordinateFrameAtToBasis (I := I) x₀).coord j Y *
          (coordinateFrameAtToBasis (I := I) x₀).coord l Z *
          (coordDeriv0SAt (I := I) (fun x => X x) x₀ (fun x => A x)
              (fun q : Fin 2 => if q = 0 then j else l) -
            ∑ k : CoordinateIdx (𝕜 := 𝕜) E,
              christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
                (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
                x₀ (X x₀) j k *
                coordComponent0SAt (I := I) (A x₀)
                  (fun q : Fin 2 => if q = 0 then k else l) -
            ∑ k : CoordinateIdx (𝕜 := 𝕜) E,
              christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
                (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
                x₀ (X x₀) l k *
                coordComponent0SAt (I := I) (A x₀)
                  (fun q : Fin 2 => if q = 0 then j else k)) := by
  classical
  rw [tensor0S_two_eval_coordFrame_sum (I := I)
    ((nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      2 cov X A x₀)) Y Z]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [nabla0SFun_two_eval_coordFrame (I := I) cov X A x₀ hderiv j l]

end TopRegularity

end DifferentialGeometry.Tensor.Coordinates
end
end
-- ====== end DifferentialGeometry/Geometry/Coordinates/NablaComponents/TwoTensor.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/TensorInner/Tensor0S/Algebra/Product.lean ======
section


set_option autoImplicit false

namespace DifferentialGeometry
namespace Tensor0SBundle

noncomputable section

open scoped Manifold ContDiff BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem inner0S_product_one_two
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (α β : Tensor0SSpace 1 I x)
    (A B : Tensor0SSpace 2 I x) :
    inner0S (I := I) g x 3
        (Tensor0SSpace.product (r := 1) (s := 2) α A)
        (Tensor0SSpace.product (r := 1) (s := 2) β B) =
      inner0S (I := I) g x 1 α β *
        inner0S (I := I) g x 2 A B := by
  classical
  rw [inner0S_eq_coord (I := I) g x 3 basis gInv hinv,
    inner0S_eq_coord (I := I) g x 1 basis gInv hinv,
    inner0S_eq_coord (I := I) g x 2 basis gInv hinv]
  rw [coordInner0S_succ_eq (I := I) 2 gInv
    (Tensor0SSpace.product (r := 1) (s := 2) α A)
    (Tensor0SSpace.product (r := 1) (s := 2) β B) basis]
  simp_rw [tensor0S_curry_product_one_two (I := I)]
  simp_rw [coordInner0S_smul_smul (I := I) 2 gInv A B basis]
  rw [coordInner0S_one_eq (I := I) gInv α β basis]
  simp only [cotangentToDual_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem inner0S_three_product_right
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (N : Tensor0SSpace 3 I x)
    (α : Tensor0SSpace 1 I x)
    (A : Tensor0SSpace 2 I x) :
    inner0S (I := I) g x 3 N
        (Tensor0SSpace.product (r := 1) (s := 2) α A) =
      inner0S (I := I) g x 2
        ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x N)
          (cotangentSharp (I := I) g x α))
        A := by
  classical
  rw [inner0S_eq_coord (I := I) g x 3 basis gInv hinv,
    inner0S_eq_coord (I := I) g x 2 basis gInv hinv]
  rw [coordInner0S_succ_eq (I := I) 2 gInv N
    (Tensor0SSpace.product (r := 1) (s := 2) α A) basis]
  simp_rw [tensor0S_curry_product_one_two (I := I)]
  simp_rw [coordInner0S_smul_right (I := I) 2 gInv _ A basis]
  rw [cotangentSharp_eq_sum_inv (I := I) g x basis gInv hinv α]
  simp_rw [cotangentToDual_apply]
  rw [map_sum]
  simp_rw [map_smul]
  rw [coordInner0S_sum_left (I := I) 2 gInv
    (fun i : Idx =>
      ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x N) (basis i)))
    A basis
    (fun i : Idx =>
      ∑ j : Idx, gInv i j * α (fun _ : Fin 1 => basis j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem normSq0S_smul_sub_product_one_two
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (r : Real)
    (N : Tensor0SSpace 3 I x)
    (α : Tensor0SSpace 1 I x)
    (A : Tensor0SSpace 2 I x) :
    normSq0S (I := I) g x 3
        (r • N -
          Tensor0SSpace.product (r := 1) (s := 2) α A) =
      r ^ 2 * normSq0S (I := I) g x 3 N -
        2 * r * inner0S (I := I) g x 3 N
          (Tensor0SSpace.product (r := 1) (s := 2) α A) +
        inner0S (I := I) g x 1 α α *
          normSq0S (I := I) g x 2 A := by
  classical
  let P : Tensor0SSpace 3 I x :=
    Tensor0SSpace.product (r := 1) (s := 2) α A
  have hprod :
      inner0S (I := I) g x 3 P P =
        inner0S (I := I) g x 1 α α *
          inner0S (I := I) g x 2 A A := by
    simpa [P] using
      inner0S_product_one_two (I := I) g x basis gInv hinv α α A A
  have hsymm :
      inner0S (I := I) g x 3 P N =
        inner0S (I := I) g x 3 N P := by
    simpa [inner0S] using
      (MetricFiberData.inner_comm
        (tensor0SMetricData (I := I) g x 3) P N)
  unfold normSq0S
  change inner0S (I := I) g x 3 (r • N - P) (r • N - P) =
      r ^ 2 * inner0S (I := I) g x 3 N N -
        2 * r * inner0S (I := I) g x 3 N P +
        inner0S (I := I) g x 1 α α *
          inner0S (I := I) g x 2 A A
  rw [← hprod]
  have hsymmFlat :
      ((tensor0SMetricData (I := I) g x 3).flat P) N =
        ((tensor0SMetricData (I := I) g x 3).flat N) P := by
    simpa [inner0S, MetricFiberData.inner] using hsymm
  change
    ((tensor0SMetricData (I := I) g x 3).flat (r • N - P)) (r • N - P) =
      r ^ 2 * ((tensor0SMetricData (I := I) g x 3).flat N) N -
        2 * r * ((tensor0SMetricData (I := I) g x 3).flat N) P +
        ((tensor0SMetricData (I := I) g x 3).flat P) P
  have hflatSub :
      ((tensor0SMetricData (I := I) g x 3).flat (r • N - P)) (r • N - P) =
        (((tensor0SMetricData (I := I) g x 3).flat (r • N)) -
          ((tensor0SMetricData (I := I) g x 3).flat P)) (r • N - P) := by
    exact congrArg (fun L : Module.Dual Real (Tensor0SSpace 3 I x) =>
      L (r • N - P))
      ((tensor0SMetricData (I := I) g x 3).flat.map_sub (r • N) P)
  rw [hflatSub]
  rw [((tensor0SMetricData (I := I) g x 3).flat.map_smul r N)]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply]
  have hNapp :
      ((tensor0SMetricData (I := I) g x 3).flat N) (r • N - P) =
        r * ((tensor0SMetricData (I := I) g x 3).flat N) N -
          ((tensor0SMetricData (I := I) g x 3).flat N) P := by
    calc
      ((tensor0SMetricData (I := I) g x 3).flat N) (r • N - P)
          = ((tensor0SMetricData (I := I) g x 3).flat N) (r • N) -
              ((tensor0SMetricData (I := I) g x 3).flat N) P := by
            exact ((tensor0SMetricData (I := I) g x 3).flat N).map_sub (r • N) P
      _ = r * ((tensor0SMetricData (I := I) g x 3).flat N) N -
            ((tensor0SMetricData (I := I) g x 3).flat N) P := by
            rw [((tensor0SMetricData (I := I) g x 3).flat N).map_smul r N]
            rfl
  have hPapp :
      ((tensor0SMetricData (I := I) g x 3).flat P) (r • N - P) =
        r * ((tensor0SMetricData (I := I) g x 3).flat P) N -
          ((tensor0SMetricData (I := I) g x 3).flat P) P := by
    calc
      ((tensor0SMetricData (I := I) g x 3).flat P) (r • N - P)
          = ((tensor0SMetricData (I := I) g x 3).flat P) (r • N) -
              ((tensor0SMetricData (I := I) g x 3).flat P) P := by
            exact ((tensor0SMetricData (I := I) g x 3).flat P).map_sub (r • N) P
      _ = r * ((tensor0SMetricData (I := I) g x 3).flat P) N -
            ((tensor0SMetricData (I := I) g x 3).flat P) P := by
            rw [((tensor0SMetricData (I := I) g x 3).flat P).map_smul r N]
            rfl
  rw [hNapp, hPapp, hsymmFlat]
  simp only [smul_eq_mul]
  ring_nf

theorem sum5_swap_first_last
    {Idx : Type*} [Fintype Idx]
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ a : Idx, F i j k l a) =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ a : Idx, F a j k l i) := by
  classical
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [show
      (∑ x : ((((Idx × Idx) × Idx) × Idx) × Idx),
        F x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2) =
      (∑ x : ((((Idx × Idx) × Idx) × Idx) × Idx),
        F x.2 x.1.1.1.2 x.1.1.2 x.1.2 x.1.1.1.1) by
        let e : ((((Idx × Idx) × Idx) × Idx) × Idx) ≃
            ((((Idx × Idx) × Idx) × Idx) × Idx) :=
          { toFun := fun p => ((((p.2, p.1.1.1.2), p.1.1.2), p.1.2), p.1.1.1.1)
            invFun := fun p => ((((p.2, p.1.1.1.2), p.1.1.2), p.1.2), p.1.1.1.1)
            left_inv := by
              intro p
              rcases p with ⟨⟨⟨⟨i, j⟩, k⟩, l⟩, a⟩
              rfl
            right_inv := by
              intro p
              rcases p with ⟨⟨⟨⟨i, j⟩, k⟩, l⟩, a⟩
              rfl }
        simpa [e] using
          (Fintype.sum_equiv e
            (fun p => F p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
            (fun p => F p.2 p.1.1.1.2 p.1.1.2 p.1.2 p.1.1.1.1)
            (by intro p; rfl))]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]

theorem sum5_swap_second_last
    {Idx : Type*} [Fintype Idx]
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ a : Idx, F i j k l a) =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ a : Idx, F i a k l j) := by
  classical
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [show
      (∑ x : ((((Idx × Idx) × Idx) × Idx) × Idx),
        F x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2) =
      (∑ x : ((((Idx × Idx) × Idx) × Idx) × Idx),
        F x.1.1.1.1 x.2 x.1.1.2 x.1.2 x.1.1.1.2) by
        let e : ((((Idx × Idx) × Idx) × Idx) × Idx) ≃
            ((((Idx × Idx) × Idx) × Idx) × Idx) :=
          { toFun := fun p => ((((p.1.1.1.1, p.2), p.1.1.2), p.1.2), p.1.1.1.2)
            invFun := fun p => ((((p.1.1.1.1, p.2), p.1.1.2), p.1.2), p.1.1.1.2)
            left_inv := by
              intro p
              rcases p with ⟨⟨⟨⟨i, j⟩, k⟩, l⟩, a⟩
              rfl
            right_inv := by
              intro p
              rcases p with ⟨⟨⟨⟨i, j⟩, k⟩, l⟩, a⟩
              rfl }
        simpa [e] using
          (Fintype.sum_equiv e
            (fun p => F p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
            (fun p => F p.1.1.1.1 p.2 p.1.1.2 p.1.2 p.1.1.1.2)
            (by intro p; rfl))]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]

theorem sum5_swap_third_last
    {Idx : Type*} [Fintype Idx]
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ a : Idx, F i j k l a) =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ a : Idx, F i j a l k) := by
  classical
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [show
      (∑ x : ((((Idx × Idx) × Idx) × Idx) × Idx),
        F x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2) =
      (∑ x : ((((Idx × Idx) × Idx) × Idx) × Idx),
        F x.1.1.1.1 x.1.1.1.2 x.2 x.1.2 x.1.1.2) by
        let e : ((((Idx × Idx) × Idx) × Idx) × Idx) ≃
            ((((Idx × Idx) × Idx) × Idx) × Idx) :=
          { toFun := fun p => ((((p.1.1.1.1, p.1.1.1.2), p.2), p.1.2), p.1.1.2)
            invFun := fun p => ((((p.1.1.1.1, p.1.1.1.2), p.2), p.1.2), p.1.1.2)
            left_inv := by
              intro p
              rcases p with ⟨⟨⟨⟨i, j⟩, k⟩, l⟩, a⟩
              rfl
            right_inv := by
              intro p
              rcases p with ⟨⟨⟨⟨i, j⟩, k⟩, l⟩, a⟩
              rfl }
        simpa [e] using
          (Fintype.sum_equiv e
            (fun p => F p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
            (fun p => F p.1.1.1.1 p.1.1.1.2 p.2 p.1.2 p.1.1.2)
            (by intro p; rfl))]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]

theorem sum5_swap_fourth_last
    {Idx : Type*} [Fintype Idx]
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ a : Idx, F i j k l a) =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ a : Idx, F i j k a l) := by
  classical
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [show
      (∑ x : ((((Idx × Idx) × Idx) × Idx) × Idx),
        F x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2) =
      (∑ x : ((((Idx × Idx) × Idx) × Idx) × Idx),
        F x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.2 x.1.2) by
        let e : ((((Idx × Idx) × Idx) × Idx) × Idx) ≃
            ((((Idx × Idx) × Idx) × Idx) × Idx) :=
          { toFun := fun p => ((((p.1.1.1.1, p.1.1.1.2), p.1.1.2), p.2), p.1.2)
            invFun := fun p => ((((p.1.1.1.1, p.1.1.1.2), p.1.1.2), p.2), p.1.2)
            left_inv := by
              intro p
              rcases p with ⟨⟨⟨⟨i, j⟩, k⟩, l⟩, a⟩
              rfl
            right_inv := by
              intro p
              rcases p with ⟨⟨⟨⟨i, j⟩, k⟩, l⟩, a⟩
              rfl }
        simpa [e] using
          (Fintype.sum_equiv e
            (fun p => F p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
            (fun p => F p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2 p.1.2)
            (by intro p; rfl))]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]

theorem inner0S_two_metricCompatible_coord_correctionA1
    {Idx : Type*} [Fintype Idx]
    (U Γ A B : Idx -> Idx -> Real) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * ((∑ a : Idx, Γ i a * A a j) * B k l)) =
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      (∑ a : Idx, Γ a i * U a k) * U j l * A i j * B k l) := by
  classical
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * ((∑ a : Idx, Γ i a * A a j) * B k l))
        = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ a : Idx,
            U i k * U j l * ((Γ i a * A a j) * B k l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          rw [Finset.mul_sum]
    _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ a : Idx,
            U a k * U j l * ((Γ a i * A i j) * B k l) := by
          simpa using sum5_swap_first_last (fun i j k l a : Idx =>
            U i k * U j l * ((Γ i a * A a j) * B k l))
    _ = (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      (∑ a : Idx, Γ a i * U a k) * U j l * A i j * B k l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          calc
            (∑ a : Idx, U a k * U j l * (Γ a i * A i j * B k l))
                = (∑ a : Idx, Γ a i * U a k) * (U j l * A i j * B k l) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  ring
            _ = (∑ a : Idx, Γ a i * U a k) * U j l * A i j * B k l := by
                  ring

theorem inner0S_two_metricCompatible_coord_correctionA2
    {Idx : Type*} [Fintype Idx]
    (U Γ A B : Idx -> Idx -> Real) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * ((∑ a : Idx, Γ j a * A i a) * B k l)) =
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * (∑ a : Idx, Γ a j * U a l) * A i j * B k l) := by
  classical
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * ((∑ a : Idx, Γ j a * A i a) * B k l))
        = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ a : Idx,
            U i k * U j l * ((Γ j a * A i a) * B k l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          rw [Finset.mul_sum]
    _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ a : Idx,
            U i k * U a l * ((Γ a j * A i j) * B k l) := by
          simpa using sum5_swap_second_last (fun i j k l a : Idx =>
            U i k * U j l * ((Γ j a * A i a) * B k l))
    _ = (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * (∑ a : Idx, Γ a j * U a l) * A i j * B k l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          calc
            (∑ a : Idx, U i k * U a l * (Γ a j * A i j * B k l))
                = U i k * (∑ a : Idx, Γ a j * U a l * (A i j * B k l)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  ring
            _ = U i k * ((∑ a : Idx, Γ a j * U a l) * (A i j * B k l)) := by
                  rw [Finset.sum_mul]
            _ = U i k * (∑ a : Idx, Γ a j * U a l) * (A i j * B k l) := by
                  ring
            _ = U i k * (∑ a : Idx, Γ a j * U a l) * A i j * B k l := by
                  ring

theorem inner0S_two_metricCompatible_coord_correctionB1
    {Idx : Type*} [Fintype Idx]
    (U Γ A B : Idx -> Idx -> Real) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * (A i j * (∑ a : Idx, Γ k a * B a l))) =
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      (∑ a : Idx, Γ a k * U i a) * U j l * A i j * B k l) := by
  classical
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * (A i j * (∑ a : Idx, Γ k a * B a l)))
        = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ a : Idx,
            U i k * U j l * (A i j * (Γ k a * B a l)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum]
          rw [Finset.mul_sum]
    _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ a : Idx,
            U i a * U j l * (A i j * (Γ a k * B k l)) := by
          simpa using sum5_swap_third_last (fun i j k l a : Idx =>
            U i k * U j l * (A i j * (Γ k a * B a l)))
    _ = (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      (∑ a : Idx, Γ a k * U i a) * U j l * A i j * B k l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          calc
            (∑ a : Idx, U i a * U j l * (A i j * (Γ a k * B k l)))
                = (∑ a : Idx, Γ a k * U i a) * (U j l * A i j * B k l) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  ring
            _ = (∑ a : Idx, Γ a k * U i a) * U j l * A i j * B k l := by
                  ring

theorem inner0S_two_metricCompatible_coord_correctionB2
    {Idx : Type*} [Fintype Idx]
    (U Γ A B : Idx -> Idx -> Real) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * (A i j * (∑ a : Idx, Γ l a * B k a))) =
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * (∑ a : Idx, Γ a l * U j a) * A i j * B k l) := by
  classical
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * (A i j * (∑ a : Idx, Γ l a * B k a)))
        = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ a : Idx,
            U i k * U j l * (A i j * (Γ l a * B k a)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum]
          rw [Finset.mul_sum]
    _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ a : Idx,
            U i k * U j a * (A i j * (Γ a l * B k l)) := by
          simpa using sum5_swap_fourth_last (fun i j k l a : Idx =>
            U i k * U j l * (A i j * (Γ l a * B k a)))
    _ = (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * (∑ a : Idx, Γ a l * U j a) * A i j * B k l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          calc
            (∑ a : Idx, U i k * U j a * (A i j * (Γ a l * B k l)))
                = U i k * (∑ a : Idx, Γ a l * U j a * (A i j * B k l)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  ring
            _ = U i k * ((∑ a : Idx, Γ a l * U j a) * (A i j * B k l)) := by
                  rw [Finset.sum_mul]
            _ = U i k * (∑ a : Idx, Γ a l * U j a) * (A i j * B k l) := by
                  ring
            _ = U i k * (∑ a : Idx, Γ a l * U j a) * A i j * B k l := by
                  ring

private theorem sum_four_sub {Idx : Type*} [Fintype Idx]
    (f h : Idx → Idx → Idx → Idx → Real) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, (f i j k l - h i j k l)) =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, f i j k l) -
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, h i j k l := by
  calc
    _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx,
          ((∑ l : Idx, f i j k l) - ∑ l : Idx, h i j k l) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        simpa only using (Finset.sum_sub_distrib (s := Finset.univ)
          (fun l : Idx => f i j k l) (fun l : Idx => h i j k l))
    _ = ∑ i : Idx, ∑ j : Idx,
          ((∑ k : Idx, ∑ l : Idx, f i j k l) - ∑ k : Idx, ∑ l : Idx, h i j k l) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simpa only using (Finset.sum_sub_distrib (s := Finset.univ)
          (fun k : Idx => ∑ l : Idx, f i j k l)
          (fun k : Idx => ∑ l : Idx, h i j k l))
    _ = ∑ i : Idx,
          ((∑ j : Idx, ∑ k : Idx, ∑ l : Idx, f i j k l) -
            ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, h i j k l) := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only using (Finset.sum_sub_distrib (s := Finset.univ)
          (fun j : Idx => ∑ k : Idx, ∑ l : Idx, f i j k l)
          (fun j : Idx => ∑ k : Idx, ∑ l : Idx, h i j k l))
    _ = _ := by
      simpa only using (Finset.sum_sub_distrib (s := Finset.univ)
        (fun i : Idx => ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, f i j k l)
        (fun i : Idx => ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, h i j k l))

private theorem sum_four_neg {Idx : Type*} [Fintype Idx]
    (f : Idx → Idx → Idx → Idx → Real) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, -f i j k l) =
      -(∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, f i j k l) := by
  calc
    _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, -(∑ l : Idx, f i j k l) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        simpa only using (Finset.sum_neg_distrib (s := Finset.univ)
          (fun l : Idx => f i j k l))
    _ = ∑ i : Idx, ∑ j : Idx, -(∑ k : Idx, ∑ l : Idx, f i j k l) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simpa only using (Finset.sum_neg_distrib (s := Finset.univ)
          (fun k : Idx => ∑ l : Idx, f i j k l))
    _ = ∑ i : Idx, -(∑ j : Idx, ∑ k : Idx, ∑ l : Idx, f i j k l) := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only using (Finset.sum_neg_distrib (s := Finset.univ)
          (fun j : Idx => ∑ k : Idx, ∑ l : Idx, f i j k l))
    _ = _ := by
      simpa only using (Finset.sum_neg_distrib (s := Finset.univ)
        (fun i : Idx => ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, f i j k l))

theorem inner0S_two_metricCompatible_coord_DU_first
    {Idx : Type*} [Fintype Idx]
    (U Γ A B DU : Idx -> Idx -> Real)
    (hDU : ∀ p q : Idx,
      DU p q =
        - ((∑ a : Idx, Γ a p * U a q) + (∑ a : Idx, Γ a q * U p a))) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      DU i k * U j l * A i j * B k l) =
      - (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U i k * U j l * ((∑ a : Idx, Γ i a * A a j) * B k l)) -
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U i k * U j l * (A i j * (∑ a : Idx, Γ k a * B a l))) := by
  classical
  have hA1 := inner0S_two_metricCompatible_coord_correctionA1 (U := U) (Γ := Γ) (A := A) (B := B)
  have hB1 := inner0S_two_metricCompatible_coord_correctionB1 (U := U) (Γ := Γ) (A := A) (B := B)
  rw [hA1, hB1]
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      DU i k * U j l * A i j * B k l)
        =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        (-((∑ a : Idx, Γ a i * U a k) * U j l * A i j * B k l) -
          (∑ a : Idx, Γ a k * U i a) * U j l * A i j * B k l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hDU i k]
          ring
    _ =
      - (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          (∑ a : Idx, Γ a i * U a k) * U j l * A i j * B k l) -
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          (∑ a : Idx, Γ a k * U i a) * U j l * A i j * B k l) := by
          rw [sum_four_sub]
          rw [sum_four_neg]

theorem inner0S_two_metricCompatible_coord_DU_second
    {Idx : Type*} [Fintype Idx]
    (U Γ A B DU : Idx -> Idx -> Real)
    (hDU : ∀ p q : Idx,
      DU p q =
        - ((∑ a : Idx, Γ a p * U a q) + (∑ a : Idx, Γ a q * U p a))) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * DU j l * A i j * B k l) =
      - (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U i k * U j l * ((∑ a : Idx, Γ j a * A i a) * B k l)) -
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U i k * U j l * (A i j * (∑ a : Idx, Γ l a * B k a))) := by
  classical
  have hA2 := inner0S_two_metricCompatible_coord_correctionA2 (U := U) (Γ := Γ) (A := A) (B := B)
  have hB2 := inner0S_two_metricCompatible_coord_correctionB2 (U := U) (Γ := Γ) (A := A) (B := B)
  rw [hA2, hB2]
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * DU j l * A i j * B k l)
        =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        (-(U i k * (∑ a : Idx, Γ a j * U a l) * A i j * B k l) -
          U i k * (∑ a : Idx, Γ a l * U j a) * A i j * B k l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hDU j l]
          ring
    _ =
      - (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U i k * (∑ a : Idx, Γ a j * U a l) * A i j * B k l) -
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U i k * (∑ a : Idx, Γ a l * U j a) * A i j * B k l) := by
          rw [sum_four_sub]
          rw [sum_four_neg]

theorem inner0S_two_metricCompatible_coord_NA_sum
    {Idx : Type*} [Fintype Idx]
    (U Γ A B DA NA : Idx -> Idx -> Real)
    (hNA : ∀ p q : Idx,
      NA p q =
        DA p q - (∑ a : Idx, Γ p a * A a q) -
          (∑ a : Idx, Γ q a * A p a)) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * (NA i j * B k l)) =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * (DA i j * B k l)) -
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * ((∑ a : Idx, Γ i a * A a j) * B k l)) -
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * ((∑ a : Idx, Γ j a * A i a) * B k l)) := by
  classical
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * (NA i j * B k l))
        =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        (U i k * U j l * (DA i j * B k l) -
          U i k * U j l * ((∑ a : Idx, Γ i a * A a j) * B k l) -
          U i k * U j l * ((∑ a : Idx, Γ j a * A i a) * B k l)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hNA i j]
          ring
    _ =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * (DA i j * B k l)) -
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * ((∑ a : Idx, Γ i a * A a j) * B k l)) -
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * ((∑ a : Idx, Γ j a * A i a) * B k l)) := by
          rw [sum_four_sub]
          rw [sum_four_sub]

theorem inner0S_two_metricCompatible_coord_NB_sum
    {Idx : Type*} [Fintype Idx]
    (U Γ A B DB NB : Idx -> Idx -> Real)
    (hNB : ∀ p q : Idx,
      NB p q =
        DB p q - (∑ a : Idx, Γ p a * B a q) -
          (∑ a : Idx, Γ q a * B p a)) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * (A i j * NB k l)) =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * (A i j * DB k l)) -
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * (A i j * (∑ a : Idx, Γ k a * B a l))) -
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * (A i j * (∑ a : Idx, Γ l a * B k a))) := by
  classical
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * (A i j * NB k l))
        =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        (U i k * U j l * (A i j * DB k l) -
          U i k * U j l * (A i j * (∑ a : Idx, Γ k a * B a l)) -
          U i k * U j l * (A i j * (∑ a : Idx, Γ l a * B k a))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hNB k l]
          ring
    _ =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * (A i j * DB k l)) -
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * (A i j * (∑ a : Idx, Γ k a * B a l))) -
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * (A i j * (∑ a : Idx, Γ l a * B k a))) := by
          rw [sum_four_sub]
          rw [sum_four_sub]

theorem inner0S_two_metricCompatible_scalar_sum_algebra
    (P Q A1 A2 B1 B2 : Real) :
    (-A1 - B1) + (-A2 - B2) + P + Q =
      (P - A1 - A2) + (Q - B1 - B2) := by
  ring

theorem inner0S_two_metricCompatible_coord_algebra
    {Idx : Type*} [Fintype Idx]
    (U Γ A B DA DB NA NB DU : Idx -> Idx -> Real)
    (hDU : ∀ p q : Idx,
      DU p q =
        - ((∑ a : Idx, Γ a p * U a q) + (∑ a : Idx, Γ a q * U p a)))
    (hNA : ∀ p q : Idx,
      NA p q =
        DA p q - (∑ a : Idx, Γ p a * A a q) -
          (∑ a : Idx, Γ q a * A p a))
    (hNB : ∀ p q : Idx,
      NB p q =
        DB p q - (∑ a : Idx, Γ p a * B a q) -
          (∑ a : Idx, Γ q a * B p a)) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      ((DU i k * U j l + U i k * DU j l) * A i j * B k l +
        U i k * U j l * (DA i j * B k l + A i j * DB k l))) =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * (NA i j * B k l + A i j * NB k l)) := by
  classical
  let P : Real :=
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * (DA i j * B k l)
  let Q : Real :=
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * (A i j * DB k l)
  let A1 : Real :=
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * ((∑ a : Idx, Γ i a * A a j) * B k l)
  let A2 : Real :=
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * ((∑ a : Idx, Γ j a * A i a) * B k l)
  let B1 : Real :=
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * (A i j * (∑ a : Idx, Γ k a * B a l))
  let B2 : Real :=
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      U i k * U j l * (A i j * (∑ a : Idx, Γ l a * B k a))
  have hDU1 :
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        DU i k * U j l * A i j * B k l) = -A1 - B1 := by
    simpa [A1, B1] using
      inner0S_two_metricCompatible_coord_DU_first
        (U := U) (Γ := Γ) (A := A) (B := B) (DU := DU) hDU
  have hDU2 :
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * DU j l * A i j * B k l) = -A2 - B2 := by
    simpa [A2, B2] using
      inner0S_two_metricCompatible_coord_DU_second
        (U := U) (Γ := Γ) (A := A) (B := B) (DU := DU) hDU
  have hNA_sum :
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * (NA i j * B k l)) = P - A1 - A2 := by
    simpa [P, A1, A2] using
      inner0S_two_metricCompatible_coord_NA_sum
        (U := U) (Γ := Γ) (A := A) (B := B) (DA := DA) (NA := NA) hNA
  have hNB_sum :
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * (A i j * NB k l)) = Q - B1 - B2 := by
    simpa [Q, B1, B2] using
      inner0S_two_metricCompatible_coord_NB_sum
        (U := U) (Γ := Γ) (A := A) (B := B) (DB := DB) (NB := NB) hNB
  have hleft :
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        ((DU i k * U j l + U i k * DU j l) * A i j * B k l +
          U i k * U j l * (DA i j * B k l + A i j * DB k l))) =
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          DU i k * U j l * A i j * B k l) +
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U i k * DU j l * A i j * B k l) + P + Q := by
    calc
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        ((DU i k * U j l + U i k * DU j l) * A i j * B k l +
          U i k * U j l * (DA i j * B k l + A i j * DB k l)))
          =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          (DU i k * U j l * A i j * B k l +
            U i k * DU j l * A i j * B k l +
            U i k * U j l * (DA i j * B k l) +
            U i k * U j l * (A i j * DB k l)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun k _ => ?_
            refine Finset.sum_congr rfl fun l _ => ?_
            ring
      _ =
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          DU i k * U j l * A i j * B k l) +
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U i k * DU j l * A i j * B k l) + P + Q := by
            simp [P, Q, Finset.sum_add_distrib, add_assoc]
  have hright :
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * (NA i j * B k l + A i j * NB k l)) =
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U i k * U j l * (NA i j * B k l)) +
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U i k * U j l * (A i j * NB k l)) := by
    calc
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * (NA i j * B k l + A i j * NB k l))
          =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          (U i k * U j l * (NA i j * B k l) +
            U i k * U j l * (A i j * NB k l)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun k _ => ?_
            refine Finset.sum_congr rfl fun l _ => ?_
            ring
      _ =
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U i k * U j l * (NA i j * B k l)) +
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U i k * U j l * (A i j * NB k l)) := by
            simp [Finset.sum_add_distrib]
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      ((DU i k * U j l + U i k * DU j l) * A i j * B k l +
        U i k * U j l * (DA i j * B k l + A i j * DB k l)))
        =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          DU i k * U j l * A i j * B k l) +
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U i k * DU j l * A i j * B k l) + P + Q := hleft
    _ = (-A1 - B1) + (-A2 - B2) + P + Q := by
          rw [hDU1, hDU2]
    _ = (P - A1 - A2) + (Q - B1 - B2) := by
          exact inner0S_two_metricCompatible_scalar_sum_algebra P Q A1 A2 B1 B2
    _ =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U i k * U j l * (NA i j * B k l)) +
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U i k * U j l * (A i j * NB k l)) := by
          rw [hNA_sum, hNB_sum]
    _ =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U i k * U j l * (NA i j * B k l + A i j * NB k l)) := hright.symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem deriv4sum
    {Idx : Type*} [Fintype Idx]
    (U A B : M -> Idx -> Idx -> Real)
    {x : M} (v : TangentSpace I x)
    (hU : ∀ i j : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => U y i j) x)
    (hA : ∀ i j : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => A y i j) x)
    (hB : ∀ i j : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => B y i j) x) :
    mvfderiv (I := I)
        (fun y : M => ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U y i k * U y j l * A y i j * B y k l) x v =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        (((mvfderiv (I := I) (fun y : M => U y i k) x v) * U x j l +
            U x i k * (mvfderiv (I := I) (fun y : M => U y j l) x v)) *
            A x i j * B x k l +
          U x i k * U x j l *
            ((mvfderiv (I := I) (fun y : M => A y i j) x v) * B x k l +
              A x i j * (mvfderiv (I := I) (fun y : M => B y k l) x v))) := by
  classical
  let F : Idx -> Idx -> Idx -> Idx -> M -> Real :=
    fun i j k l y => U y i k * U y j l * A y i j * B y k l
  have hterm (i j k l : Idx) :
      mvfderiv (I := I) (F i j k l) x v =
        ((mvfderiv (I := I) (fun y : M => U y i k) x v) * U x j l +
            U x i k * (mvfderiv (I := I) (fun y : M => U y j l) x v)) *
            A x i j * B x k l +
          U x i k * U x j l *
            ((mvfderiv (I := I) (fun y : M => A y i j) x v) * B x k l +
              A x i j * (mvfderiv (I := I) (fun y : M => B y k l) x v)) := by
    have hUU := DifferentialGeometry.Tensor.Coordinates.mvfderiv_mul_real
      (I := I) (x := x) v (hU i k) (hU j l)
    have hAB := DifferentialGeometry.Tensor.Coordinates.mvfderiv_mul_real
      (I := I) (x := x) v (hA i j) (hB k l)
    have hAll := DifferentialGeometry.Tensor.Coordinates.mvfderiv_mul_real
      (I := I) (x := x) v ((hU i k).mul (hU j l)) ((hA i j).mul (hB k l))
    have hUUfun : (fun y : M => U y i k * U y j l) =
        (fun y : M => U y i k) * (fun y : M => U y j l) := rfl
    have hABfun : (fun y : M => A y i j * B y k l) =
        (fun y : M => A y i j) * (fun y : M => B y k l) := rfl
    calc
      mvfderiv (I := I) (F i j k l) x v =
          (U x i k * U x j l) *
              mvfderiv (I := I) (fun y : M => A y i j * B y k l) x v +
            mvfderiv (I := I) (fun y : M => U y i k * U y j l) x v *
              (A x i j * B x k l) := by
            rw [hUUfun, hABfun]
            simpa [F, mul_assoc] using hAll
      _ =
          ((mvfderiv (I := I) (fun y : M => U y i k) x v) * U x j l +
              U x i k * (mvfderiv (I := I) (fun y : M => U y j l) x v)) *
              A x i j * B x k l +
            U x i k * U x j l *
              ((mvfderiv (I := I) (fun y : M => A y i j) x v) * B x k l +
                A x i j * (mvfderiv (I := I) (fun y : M => B y k l) x v)) := by
            rw [hUU, hAB]
            ring
  have hmdiff_l (i j k l : Idx) :
      MDifferentiableAt I 𝓘(Real, Real) (F i j k l) x :=
    (((hU i k).mul (hU j l)).mul (hA i j)).mul (hB k l)
  let F3 : Idx -> Idx -> Idx -> M -> Real :=
    fun i j k => (Finset.univ : Finset Idx).sum (fun l : Idx => F i j k l)
  let F2 : Idx -> Idx -> M -> Real :=
    fun i j => (Finset.univ : Finset Idx).sum (fun k : Idx => F3 i j k)
  let F1 : Idx -> M -> Real :=
    fun i => (Finset.univ : Finset Idx).sum (fun j : Idx => F2 i j)
  let F0 : M -> Real :=
    (Finset.univ : Finset Idx).sum (fun i : Idx => F1 i)
  have hF3_mdiff (i j k : Idx) :
      MDifferentiableAt I 𝓘(Real, Real) (F3 i j k) x := by
    dsimp [F3]
    exact
      DifferentialGeometry.Tensor.Coordinates.mdiffAt_finset_sum_real
      (I := I) (x := x) (t := (Finset.univ : Finset Idx))
      (fun l : Idx => fun y : M => F i j k l y)
      (by
        intro l _hl
        exact hmdiff_l i j k l)
  have hF2_mdiff (i j : Idx) :
      MDifferentiableAt I 𝓘(Real, Real) (F2 i j) x := by
    dsimp [F2]
    exact
      DifferentialGeometry.Tensor.Coordinates.mdiffAt_finset_sum_real
      (I := I) (x := x) (t := (Finset.univ : Finset Idx))
      (fun k : Idx => F3 i j k)
      (by
        intro k _hk
        exact hF3_mdiff i j k)
  have hF1_mdiff (i : Idx) :
      MDifferentiableAt I 𝓘(Real, Real) (F1 i) x := by
    dsimp [F1]
    exact
      DifferentialGeometry.Tensor.Coordinates.mdiffAt_finset_sum_real
      (I := I) (x := x) (t := (Finset.univ : Finset Idx))
      (fun j : Idx => F2 i j)
      (by
        intro j _hj
        exact hF2_mdiff i j)
  have hF0_mdiff :
      MDifferentiableAt I 𝓘(Real, Real) F0 x := by
    dsimp [F0]
    exact
      DifferentialGeometry.Tensor.Coordinates.mdiffAt_finset_sum_real
      (I := I) (x := x) (t := (Finset.univ : Finset Idx))
      (fun i : Idx => F1 i)
      (by
        intro i _hi
        exact hF1_mdiff i)
  have hF3_deriv (i j k : Idx) :
      mvfderiv (I := I) (F3 i j k) x v =
        ∑ l : Idx, mvfderiv (I := I) (F i j k l) x v := by
    dsimp [F3]
    exact
      DifferentialGeometry.Tensor.Coordinates.mvfderiv_finset_sum_real
      (I := I) (t := (Finset.univ : Finset Idx))
      (fun l : Idx => F i j k l) v
      (by
        intro l _hl
        exact hmdiff_l i j k l)
  have hF2_deriv (i j : Idx) :
      mvfderiv (I := I) (F2 i j) x v =
        ∑ k : Idx, ∑ l : Idx,
          mvfderiv (I := I) (F i j k l) x v := by
    have h := DifferentialGeometry.Tensor.Coordinates.mvfderiv_finset_sum_real
      (I := I) (t := (Finset.univ : Finset Idx))
      (fun k : Idx => F3 i j k) v
      (by
        intro k _hk
        exact hF3_mdiff i j k)
    simpa [F2, Finset.sum_apply, hF3_deriv] using h
  have hF1_deriv (i : Idx) :
      mvfderiv (I := I) (F1 i) x v =
        ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          mvfderiv (I := I) (F i j k l) x v := by
    have h := DifferentialGeometry.Tensor.Coordinates.mvfderiv_finset_sum_real
      (I := I) (t := (Finset.univ : Finset Idx))
      (fun j : Idx => F2 i j) v
      (by
        intro j _hj
        exact hF2_mdiff i j)
    simpa [F1, Finset.sum_apply, hF2_deriv] using h
  have hF0_deriv :
      mvfderiv (I := I) F0 x v =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          mvfderiv (I := I) (F i j k l) x v := by
    have h := DifferentialGeometry.Tensor.Coordinates.mvfderiv_finset_sum_real
      (I := I) (t := (Finset.univ : Finset Idx))
      (fun i : Idx => F1 i) v
      (by
        intro i _hi
        exact hF1_mdiff i)
    simpa [F0, Finset.sum_apply, hF1_deriv] using h
  have hF0_eq :
      (fun y : M => ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        U y i k * U y j l * A y i j * B y k l) = F0 := by
    funext y
    simp [F0, F1, F2, F3, F]
  calc
    mvfderiv (I := I)
        (fun y : M => ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U y i k * U y j l * A y i j * B y k l) x v =
      mvfderiv (I := I) F0 x v := by
        rw [hF0_eq]
    _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          mvfderiv (I := I) (F i j k l) x v := hF0_deriv
    _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        (((mvfderiv (I := I) (fun y : M => U y i k) x v) * U x j l +
            U x i k * (mvfderiv (I := I) (fun y : M => U y j l) x v)) *
            A x i j * B x k l +
          U x i k * U x j l *
            ((mvfderiv (I := I) (fun y : M => A y i j) x v) * B x k l +
              A x i j * (mvfderiv (I := I) (fun y : M => B y k l) x v))) := by
        refine Finset.sum_congr rfl fun i _hi => ?_
        refine Finset.sum_congr rfl fun j _hj => ?_
        refine Finset.sum_congr rfl fun k _hk => ?_
        refine Finset.sum_congr rfl fun l _hl => ?_
        exact hterm i j k l

theorem fin2_apply_ite {α β : Type*} (f : α -> β) (i j : α) :
    (fun q : Fin 2 => f (if q = 0 then i else j)) =
      fun q : Fin 2 => if q = 0 then f i else f j := by
  funext q
  by_cases hq : q = 0 <;> simp [hq]

end

end Tensor0SBundle
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Metric/TensorInner/Tensor0S/Algebra/Product.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/TensorInner/Tensor0S/Calculus/CovariantDerivative.lean ======
section


set_option autoImplicit false

namespace DifferentialGeometry
namespace Tensor0SBundle

noncomputable section

open scoped Manifold ContDiff BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem totalNabla0SRealizes_eval_point_vector_smooth_slots
    [T2Space M]
    {s : Nat} {cov : CovariantDerivative I E (TangentSpace I : M -> Type _)}
    {A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s}
    {nablaA : Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 1)}
    (hA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) s cov A nablaA)
    {x : M} (W : TangentSpace I x)
    (V : Fin s -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) :
    nablaA x (Fin.cons W (fun q : Fin s => V q x)) =
      mvfderiv (I := I)
        (fun y : M => A y (fun q : Fin s => V q y)) x W -
      ∑ q : Fin s,
        A x
          (Function.update (fun r : Fin s => V r x) q
            ((cov (fun y : M => V q y) x) W)) := by
  obtain ⟨Wsec, hWsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x W
  have h0 := TotalNabla0SRealizes.eval_smooth_slots
    (I := I) hA Wsec V x
  simpa [hWsec] using h0

theorem cotangentSharp_cov_eq_sharp_curry_of_mdiffAt
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (alpha : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1)
    (nablaAlpha : Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (hAlpha : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 1 cov alpha nablaAlpha)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M)
    (hSharp : MDiffAt
      (T% (fun y : M => cotangentSharp (I := I) g y (alpha y))) x) :
    cov (fun y : M => cotangentSharp (I := I) g y (alpha y)) x (X x) =
      cotangentSharp (I := I) g x
        (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
          (nablaAlpha x) (X x)) := by
  classical
  let Ysharp : (y : M) -> TangentSpace I y :=
    fun y => cotangentSharp (I := I) g y (alpha y)
  let basis : Module.Basis (Fin (Module.finrank Real (TangentSpace I x)))
      Real (TangentSpace I x) := Module.finBasis Real (TangentSpace I x)
  apply eq_of_inner_basis_eq (I := I) g x basis
  intro i
  obtain ⟨Zsec, hZsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (basis i)
  have hZ : MDiffAt (T% (fun y : M => Zsec y)) x :=
    Zsec.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hmc_apply :=
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner (I := I) hmc
      (X x) hSharp hZ
  have hpair_fun :
      (fun y : M => g.inner y (Ysharp y) (Zsec y)) =
        fun y : M => alpha y (fun _ : Fin 1 => Zsec y) := by
    funext y
    simp [Ysharp, cotangentSharp_inner, cotangentToDual_apply]
  have hderiv_pair :
      mvfderiv (I := I)
          (fun y : M => g.inner y (Ysharp y) (Zsec y)) x (X x) =
        mvfderiv (I := I)
          (fun y : M => alpha y (fun _ : Fin 1 => Zsec y)) x (X x) := by
    rw [hpair_fun]
  have hnabla_eval :=
    totalNabla0SRealizes_eval_point_vector_smooth_slots (I := I)
      hAlpha (X x) (fun _ : Fin 1 => Zsec)
  have hnabla_pair :
      g.inner x
          (cotangentSharp (I := I) g x
            (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
              (nablaAlpha x) (X x))) (Zsec x) =
        mvfderiv (I := I)
          (fun y : M => alpha y (fun _ : Fin 1 => Zsec y)) x (X x) -
          alpha x (fun _ : Fin 1 => (cov (fun y : M => Zsec y) x) (X x)) := by
    rw [cotangentSharp_inner, cotangentToDual_apply]
    rw [tensor0S_curry_apply_cons]
    have hupdate :
        Function.update (fun r : Fin 1 => Zsec x) 0
            ((cov (fun y : M => Zsec y) x) (X x)) =
          fun _ : Fin 1 => (cov (fun y : M => Zsec y) x) (X x) := by
      funext q
      fin_cases q
      simp
    simpa [hupdate] using hnabla_eval
  calc
    g.inner x
        (cov (fun y : M => cotangentSharp (I := I) g y (alpha y)) x (X x))
        (basis i)
        = g.inner x
            (cov Ysharp x (X x)) (Zsec x) := by
          simp [Ysharp, hZsec]
    _ = mvfderiv (I := I)
          (fun y : M => alpha y (fun _ : Fin 1 => Zsec y)) x (X x) -
          alpha x (fun _ : Fin 1 => (cov (fun y : M => Zsec y) x) (X x)) := by
          have hpair_cov :
              g.inner x (cov Ysharp x (X x)) (Zsec x) =
                mvfderiv (I := I)
                  (fun y : M => alpha y (fun _ : Fin 1 => Zsec y)) x (X x) -
                  g.inner x (Ysharp x)
                    ((cov (fun y : M => Zsec y) x) (X x)) := by
            let a := g.inner x (cov Ysharp x (X x)) (Zsec x)
            let b := g.inner x (Ysharp x)
              ((cov (fun y : M => Zsec y) x) (X x))
            let d := mvfderiv (I := I)
              (fun y : M => g.inner y (Ysharp y) (Zsec y)) x (X x)
            let e := mvfderiv (I := I)
              (fun y : M => alpha y (fun _ : Fin 1 => Zsec y)) x (X x)
            change a = e - b
            have hs : d = a + b := by
              simpa [a, b, d] using hmc_apply
            have hd : d = e := by
              simpa [d, e] using hderiv_pair
            have hsum_eq : a + b = e := hs.symm.trans hd
            calc
              a = a + b - b := by ring
              _ = e - b := by rw [hsum_eq]
          rw [hpair_cov]
          rw [show
            g.inner x (Ysharp x) ((cov (fun y : M => Zsec y) x) (X x)) =
              alpha x (fun _ : Fin 1 => (cov (fun y : M => Zsec y) x) (X x)) by
                simp [Ysharp, cotangentSharp_inner, cotangentToDual_apply]]
    _ = g.inner x
          (cotangentSharp (I := I) g x
            (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
              (nablaAlpha x) (X x))) (Zsec x) := by
          exact hnabla_pair.symm
    _ = g.inner x
          (cotangentSharp (I := I) g x
          (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
              (nablaAlpha x) (X x))) (basis i) := by
          simp [hZsec]

private theorem cotangentInner_metricCompatible_mvfderiv_of_sharp_mdiffAt
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (alpha beta : Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 1)
    (nablaAlpha nablaBeta :
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2)
    (hAlpha : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 1 cov alpha nablaAlpha)
    (hBeta : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 1 cov beta nablaBeta)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M)
    (hSharpAlpha : MDiffAt
      (T% (fun y : M => cotangentSharp (I := I) g y (alpha y))) x)
    (hSharpBeta : MDiffAt
      (T% (fun y : M => cotangentSharp (I := I) g y (beta y))) x) :
    mvfderiv (I := I)
        (fun y : M => cotangentInner (I := I) g y (alpha y) (beta y))
        x (X x) =
      cotangentInner (I := I) g x
        (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
          (nablaAlpha x) (X x)) (beta x) +
        cotangentInner (I := I) g x (alpha x)
          (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
            (nablaBeta x) (X x)) := by
  let Asharp : (y : M) -> TangentSpace I y :=
    fun y => cotangentSharp (I := I) g y (alpha y)
  let Bsharp : (y : M) -> TangentSpace I y :=
    fun y => cotangentSharp (I := I) g y (beta y)
  have hmc_apply :=
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner (I := I) hmc
      (X x) (by simpa [Asharp] using hSharpAlpha)
      (by simpa [Bsharp] using hSharpBeta)
  have hcovA :
      cov Asharp x (X x) =
        cotangentSharp (I := I) g x
          (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
            (nablaAlpha x) (X x)) := by
    simpa [Asharp] using
      cotangentSharp_cov_eq_sharp_curry_of_mdiffAt (I := I)
        cov g hmc alpha nablaAlpha hAlpha X x hSharpAlpha
  have hcovB :
      cov Bsharp x (X x) =
        cotangentSharp (I := I) g x
          (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
            (nablaBeta x) (X x)) := by
    simpa [Bsharp] using
      cotangentSharp_cov_eq_sharp_curry_of_mdiffAt (I := I)
        cov g hmc beta nablaBeta hBeta X x hSharpBeta
  change
    mvfderiv (I := I)
        (fun y : M => g.inner y (Asharp y) (Bsharp y)) x (X x) =
      _
  rw [hmc_apply]
  rw [hcovA, hcovB]
  rfl

theorem inner0S_two_mdiff
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (x : M) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => inner0S (I := I) g y 2 (A y) (B y)) x := by
  classical
  let Idx : Type _ := DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E
  let frame : Idx -> (y : M) -> TangentSpace I y :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
  let slots : Idx -> Idx -> Fin 2 -> Idx :=
    fun i j q => if q = 0 then i else j
  let U : M -> Idx -> Idx -> Real :=
    fun y i j =>
      DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent
        (I := I) g x i j (extChartAt I x y)
  let Ac : M -> Idx -> Idx -> Real :=
    fun y i j => A y (fun q : Fin 2 => if q = 0 then frame i y else frame j y)
  let Bc : M -> Idx -> Idx -> Real :=
    fun y i j => B y (fun q : Fin 2 => if q = 0 then frame i y else frame j y)
  have hx : x ∈ DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_mem (I := I) x
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    simpa using (inferInstance : IsManifold I (∞ : WithTop ℕ∞) M)
  have hUmdiff : ∀ i j : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => U y i j) x := by
    intro i j
    simpa [U, Idx] using
      DifferentialGeometry.Tensor.Coordinates.gInvComp_mdiffAt (I := I) g x i j
  have hAmdiff : ∀ i j : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => Ac y i j) x := by
    intro i j
    have h := DifferentialGeometry.Tensor.Coordinates.tensor0S_eval_coordinateFrame_contMDiffAt
      (I := I) (𝕜 := Real) A x (slots i j)
    have hfun :
        (fun y : M => A y
          (fun a : Fin 2 => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
            (slots i j a) y)) =
          fun y : M => Ac y i j := by
      funext y
      exact congrArg (fun f : Fin 2 -> TangentSpace I y => A y f)
        (fin2_apply_ite (fun r : Idx => frame r y) i j)
    exact hfun ▸ h.mdifferentiableAt (by simp)
  have hBmdiff : ∀ i j : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => Bc y i j) x := by
    intro i j
    have h := DifferentialGeometry.Tensor.Coordinates.tensor0S_eval_coordinateFrame_contMDiffAt
      (I := I) (𝕜 := Real) B x (slots i j)
    have hfun :
        (fun y : M => B y
          (fun a : Fin 2 => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
            (slots i j a) y)) =
          fun y : M => Bc y i j := by
      funext y
      exact congrArg (fun f : Fin 2 -> TangentSpace I y => B y f)
        (fin2_apply_ite (fun r : Idx => frame r y) i j)
    exact hfun ▸ h.mdifferentiableAt (by simp)
  have hlocal :
      (fun y : M => inner0S (I := I) g y 2 (A y) (B y)) =ᶠ[𝓝 x]
        fun y : M => ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U y i k * U y j l * Ac y i j * Bc y k l := by
    filter_upwards
      [(DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet_open (I := I) x).mem_nhds hx]
      with y hy
    have h := inner0S_two_eq_coord (I := I) g y
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtBasis (I := I) x hy)
      (U y) (DifferentialGeometry.Tensor.Coordinates.gInvBasisAt (I := I) g x hy)
      (A y) (B y)
    simpa [U, Ac, Bc, frame, slots,
      DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_basis_apply] using h
  have hsum :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U y i k * U y j l * Ac y i j * Bc y k l) x := by
    have hraw : MDifferentiableAt I 𝓘(Real, Real)
        (∑ i : Idx, fun y : M => ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U y i k * U y j l * Ac y i j * Bc y k l) x := by
      refine MDifferentiableAt.sum (𝕜 := Real) (I := I)
        (t := (Finset.univ : Finset Idx)) ?_
      intro i _
      have hraw_j : MDifferentiableAt I 𝓘(Real, Real)
          (∑ j : Idx, fun y : M => ∑ k : Idx, ∑ l : Idx,
            U y i k * U y j l * Ac y i j * Bc y k l) x := by
        refine MDifferentiableAt.sum (𝕜 := Real) (I := I)
          (t := (Finset.univ : Finset Idx)) ?_
        intro j _
        have hraw_k : MDifferentiableAt I 𝓘(Real, Real)
            (∑ k : Idx, fun y : M => ∑ l : Idx,
              U y i k * U y j l * Ac y i j * Bc y k l) x := by
          refine MDifferentiableAt.sum (𝕜 := Real) (I := I)
            (t := (Finset.univ : Finset Idx)) ?_
          intro k _
          have hraw_l : MDifferentiableAt I 𝓘(Real, Real)
              (∑ l : Idx, fun y : M =>
                U y i k * U y j l * Ac y i j * Bc y k l) x := by
            refine MDifferentiableAt.sum (𝕜 := Real) (I := I)
              (t := (Finset.univ : Finset Idx)) ?_
            intro l _
            exact (((hUmdiff i k).mul (hUmdiff j l)).mul (hAmdiff i j)).mul
              (hBmdiff k l)
          exact hraw_l.congr_of_eventuallyEq
            (by filter_upwards with y; simp [Finset.sum_apply])
        exact hraw_k.congr_of_eventuallyEq
          (by filter_upwards with y; simp [Finset.sum_apply])
      exact hraw_j.congr_of_eventuallyEq
        (by filter_upwards with y; simp [Finset.sum_apply])
    exact hraw.congr_of_eventuallyEq
      (by filter_upwards with y; simp [Finset.sum_apply])
  exact hsum.congr_of_eventuallyEq hlocal

theorem inner0S_two_nabla
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M) :
    mvfderiv (I := I)
        (fun y : M => inner0S (I := I) g y 2 (A y) (B y)) x (X x) =
      inner0S (I := I) g x 2
        (nabla0SFun (E := E) (H := H) (I := I) (M := M) 2 cov X A x) (B x) +
        inner0S (I := I) g x 2 (A x)
          (nabla0SFun (E := E) (H := H) (I := I) (M := M) 2 cov X B x) := by
  classical
  let Idx : Type _ := DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E
  let frame : Idx -> (y : M) -> TangentSpace I y :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
  let hframe : IsLocalFrameOn I E 1 frame
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x) :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I) x
  let slots : Idx -> Idx -> Fin 2 -> Idx :=
    fun i j q => if q = 0 then i else j
  let U : M -> Idx -> Idx -> Real :=
    fun y i j =>
      DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent
        (I := I) g x i j (extChartAt I x y)
  let Ac : M -> Idx -> Idx -> Real :=
    fun y i j => A y (fun q : Fin 2 => if q = 0 then frame i y else frame j y)
  let Bc : M -> Idx -> Idx -> Real :=
    fun y i j => B y (fun q : Fin 2 => if q = 0 then frame i y else frame j y)
  let DA : Idx -> Idx -> Real :=
    fun i j => mvfderiv (I := I) (fun y : M => Ac y i j) x (X x)
  let DB : Idx -> Idx -> Real :=
    fun i j => mvfderiv (I := I) (fun y : M => Bc y i j) x (X x)
  let DU : Idx -> Idx -> Real :=
    fun i j => mvfderiv (I := I) (fun y : M => U y i j) x (X x)
  let Γ : Idx -> Idx -> Real :=
    fun i j =>
      DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov frame hframe x (X x) i j
  let NA : Idx -> Idx -> Real :=
    fun i j =>
      (nabla0SFun (E := E) (H := H) (I := I) (M := M) 2 cov X A x)
        (fun q : Fin 2 => if q = 0 then frame i x else frame j x)
  let NB : Idx -> Idx -> Real :=
    fun i j =>
      (nabla0SFun (E := E) (H := H) (I := I) (M := M) 2 cov X B x)
        (fun q : Fin 2 => if q = 0 then frame i x else frame j x)
  have hx : x ∈ DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_mem (I := I) x
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    simpa using (inferInstance : IsManifold I (∞ : WithTop ℕ∞) M)
  have hUmdiff : ∀ i j : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => U y i j) x := by
    intro i j
    simpa [U, Idx] using
      DifferentialGeometry.Tensor.Coordinates.gInvComp_mdiffAt (I := I) g x i j
  have hAmdiff : ∀ i j : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => Ac y i j) x := by
    intro i j
    have h := DifferentialGeometry.Tensor.Coordinates.tensor0S_eval_coordinateFrame_contMDiffAt
      (I := I) (𝕜 := Real) A x (slots i j)
    have hfun :
        (fun y : M => A y
          (fun a : Fin 2 => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
            (slots i j a) y)) =
          fun y : M => Ac y i j := by
      funext y
      exact congrArg (fun f : Fin 2 -> TangentSpace I y => A y f)
        (fin2_apply_ite (fun r : Idx => frame r y) i j)
    exact hfun ▸ h.mdifferentiableAt (by simp)
  have hBmdiff : ∀ i j : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => Bc y i j) x := by
    intro i j
    have h := DifferentialGeometry.Tensor.Coordinates.tensor0S_eval_coordinateFrame_contMDiffAt
      (I := I) (𝕜 := Real) B x (slots i j)
    have hfun :
        (fun y : M => B y
          (fun a : Fin 2 => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
            (slots i j a) y)) =
          fun y : M => Bc y i j := by
      funext y
      exact congrArg (fun f : Fin 2 -> TangentSpace I y => B y f)
        (fin2_apply_ite (fun r : Idx => frame r y) i j)
    exact hfun ▸ h.mdifferentiableAt (by simp)
  have hlocal :
      (fun y : M => inner0S (I := I) g y 2 (A y) (B y)) =ᶠ[𝓝 x]
        fun y : M => ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U y i k * U y j l * Ac y i j * Bc y k l := by
    filter_upwards
      [(DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet_open (I := I) x).mem_nhds hx]
      with y hy
    have h := inner0S_two_eq_coord (I := I) g y
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtBasis (I := I) x hy)
      (U y) (DifferentialGeometry.Tensor.Coordinates.gInvBasisAt (I := I) g x hy)
      (A y) (B y)
    simpa [U, Ac, Bc, frame, slots,
      DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_basis_apply] using h
  have hDU : ∀ p q : Idx,
      DU p q =
        - ((∑ a : Idx, Γ a p * U x a q) + (∑ a : Idx, Γ a q * U x p a)) := by
    intro p q
    have hzero := DifferentialGeometry.Tensor.Coordinates.gInvCovZeroAt
      (I := I) g cov X hmc x p q
    unfold DifferentialGeometry.Tensor.Coordinates.inverseMetricCovDerivForMetricCompAlongInFrame
      at hzero
    have hzero' :
        DU p q +
          (∑ a : Idx, Γ a p * U x a q) +
          (∑ a : Idx, Γ a q * U x p a) = 0 := by
      simpa [DU, U, Γ, frame, hframe, Idx] using hzero
    linarith
  have hDA_coord (p q : Idx) :
      DA p q =
        DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt (I := I)
          (fun y : M => X y) x (fun y : M => A y) (slots p q) := by
    have hfun :
        (fun y : M => Ac y p q) =
          fun y : M => A y
            (fun a : Fin 2 => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
              (slots p q a) y) := by
      funext y
      exact (congrArg (fun f : Fin 2 -> TangentSpace I y => A y f)
        (fin2_apply_ite (fun r : Idx => frame r y) p q)).symm
    calc
      DA p q =
          mvfderiv (I := I) (fun y : M => Ac y p q) x (X x) := rfl
      _ =
          mvfderiv (I := I)
            (fun y : M => A y
              (fun a : Fin 2 => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (slots p q a) y)) x (X x) := by
            rw [hfun]
      _ =
          DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt (I := I)
            (fun y : M => X y) x (fun y : M => A y) (slots p q) := by
            simp [DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt]
  have hDB_coord (p q : Idx) :
      DB p q =
        DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt (I := I)
          (fun y : M => X y) x (fun y : M => B y) (slots p q) := by
    have hfun :
        (fun y : M => Bc y p q) =
          fun y : M => B y
            (fun a : Fin 2 => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
              (slots p q a) y) := by
      funext y
      exact (congrArg (fun f : Fin 2 -> TangentSpace I y => B y f)
        (fin2_apply_ite (fun r : Idx => frame r y) p q)).symm
    calc
      DB p q =
          mvfderiv (I := I) (fun y : M => Bc y p q) x (X x) := rfl
      _ =
          mvfderiv (I := I)
            (fun y : M => B y
              (fun a : Fin 2 => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (slots p q a) y)) x (X x) := by
            rw [hfun]
      _ =
          DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt (I := I)
            (fun y : M => X y) x (fun y : M => B y) (slots p q) := by
            simp [DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt]
  have hNA : ∀ p q : Idx,
      NA p q =
        DA p q - (∑ a : Idx, Γ p a * Ac x a q) -
          (∑ a : Idx, Γ q a * Ac x p a) := by
    intro p q
    have hcoord := DifferentialGeometry.Tensor.Coordinates.nabla0SFun_two_eval_coordFrame
      (I := I) cov X A x
      (DifferentialGeometry.Tensor.Coordinates.modelDeriv_eq_coordDeriv0SAt (I := I) X x A)
      p q
    have hs1 :
        (∑ a : Idx,
          DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
                x)
              x (X x) p a *
            A x (fun r : Fin 2 =>
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (if r = 0 then a else q) x)) =
          ∑ a : Idx, Γ p a * Ac x a q := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hslot :
          (fun r : Fin 2 =>
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (if r = 0 then a else q) x) =
            (fun r : Fin 2 => if r = 0 then frame a x else frame q x) :=
        fin2_apply_ite (fun r : Idx => frame r x) a q
      rw [hslot]
    have hs2 :
        (∑ a : Idx,
          DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
                x)
              x (X x) q a *
            A x (fun r : Fin 2 =>
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (if r = 0 then p else a) x)) =
          ∑ a : Idx, Γ q a * Ac x p a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hslot :
          (fun r : Fin 2 =>
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (if r = 0 then p else a) x) =
            (fun r : Fin 2 => if r = 0 then frame p x else frame a x) :=
        fin2_apply_ite (fun r : Idx => frame r x) p a
      rw [hslot]
    have hcoord' :
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov X A x
              (fun r : Fin 2 => if r = 0 then frame p x else frame q x) =
          DA p q - (∑ a : Idx, Γ p a * Ac x a q) -
            (∑ a : Idx, Γ q a * Ac x p a) := by
      calc
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov X A x
              (fun r : Fin 2 => if r = 0 then frame p x else frame q x)
            =
          (DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt (I := I)
              (fun y : M => X y) x (fun y : M => A y) (slots p q) -
              ∑ a : Idx,
                DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one
                      (I := I) x)
                    x (X x) p a *
                  A x (fun r : Fin 2 =>
                    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                      (if r = 0 then a else q) x)) -
              ∑ a : Idx,
                DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one
                      (I := I) x)
                    x (X x) q a *
                  A x (fun r : Fin 2 =>
                    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                      (if r = 0 then p else a) x) := by
            simpa [frame, slots] using hcoord
        _ = DA p q - (∑ a : Idx, Γ p a * Ac x a q) -
            (∑ a : Idx, Γ q a * Ac x p a) := by
            rw [← hDA_coord p q, hs1, hs2]
    simpa [NA] using hcoord'
  have hNB : ∀ p q : Idx,
      NB p q =
        DB p q - (∑ a : Idx, Γ p a * Bc x a q) -
          (∑ a : Idx, Γ q a * Bc x p a) := by
    intro p q
    have hcoord := DifferentialGeometry.Tensor.Coordinates.nabla0SFun_two_eval_coordFrame
      (I := I) cov X B x
      (DifferentialGeometry.Tensor.Coordinates.modelDeriv_eq_coordDeriv0SAt (I := I) X x B)
      p q
    have hs1 :
        (∑ a : Idx,
          DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
                x)
              x (X x) p a *
            B x (fun r : Fin 2 =>
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (if r = 0 then a else q) x)) =
          ∑ a : Idx, Γ p a * Bc x a q := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hslot :
          (fun r : Fin 2 =>
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (if r = 0 then a else q) x) =
            (fun r : Fin 2 => if r = 0 then frame a x else frame q x) :=
        fin2_apply_ite (fun r : Idx => frame r x) a q
      rw [hslot]
    have hs2 :
        (∑ a : Idx,
          DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
                x)
              x (X x) q a *
            B x (fun r : Fin 2 =>
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (if r = 0 then p else a) x)) =
          ∑ a : Idx, Γ q a * Bc x p a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hslot :
          (fun r : Fin 2 =>
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (if r = 0 then p else a) x) =
            (fun r : Fin 2 => if r = 0 then frame p x else frame a x) :=
        fin2_apply_ite (fun r : Idx => frame r x) p a
      rw [hslot]
    have hcoord' :
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov X B x
              (fun r : Fin 2 => if r = 0 then frame p x else frame q x) =
          DB p q - (∑ a : Idx, Γ p a * Bc x a q) -
            (∑ a : Idx, Γ q a * Bc x p a) := by
      calc
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov X B x
              (fun r : Fin 2 => if r = 0 then frame p x else frame q x)
            =
          (DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt (I := I)
              (fun y : M => X y) x (fun y : M => B y) (slots p q) -
              ∑ a : Idx,
                DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one
                      (I := I) x)
                    x (X x) p a *
                  B x (fun r : Fin 2 =>
                    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                      (if r = 0 then a else q) x)) -
              ∑ a : Idx,
                DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one
                      (I := I) x)
                    x (X x) q a *
                  B x (fun r : Fin 2 =>
                    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                      (if r = 0 then p else a) x) := by
            simpa [frame, slots] using hcoord
        _ = DB p q - (∑ a : Idx, Γ p a * Bc x a q) -
            (∑ a : Idx, Γ q a * Bc x p a) := by
            rw [← hDB_coord p q, hs1, hs2]
    simpa [NB] using hcoord'
  have hleft_deriv :
      mvfderiv (I := I)
          (fun y : M => inner0S (I := I) g y 2 (A y) (B y)) x (X x) =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          (((DU i k * U x j l + U x i k * DU j l) * Ac x i j * Bc x k l +
            U x i k * U x j l * (DA i j * Bc x k l + Ac x i j * DB k l))) := by
    calc
      mvfderiv (I := I)
          (fun y : M => inner0S (I := I) g y 2 (A y) (B y)) x (X x) =
        mvfderiv (I := I)
          (fun y : M => ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
            U y i k * U y j l * Ac y i j * Bc y k l) x (X x) := by
          exact DifferentialGeometry.Tensor.Coordinates.deriv_congr_nhds (I := I)
            (x := x) (X x) hlocal
      _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          (((DU i k * U x j l + U x i k * DU j l) * Ac x i j * Bc x k l +
            U x i k * U x j l * (DA i j * Bc x k l + Ac x i j * DB k l))) := by
          simpa [U, Ac, Bc, DA, DB, DU] using
            deriv4sum (I := I) (U := U) (A := Ac) (B := Bc)
              (x := x) (v := X x) hUmdiff hAmdiff hBmdiff
  have halg :
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          (((DU i k * U x j l + U x i k * DU j l) * Ac x i j * Bc x k l +
            U x i k * U x j l * (DA i j * Bc x k l + Ac x i j * DB k l)))) =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (NA i j * Bc x k l + Ac x i j * NB k l) :=
    inner0S_two_metricCompatible_coord_algebra
      (U := U x) (Γ := Γ) (A := Ac x) (B := Bc x)
      (DA := DA) (DB := DB) (NA := NA) (NB := NB) (DU := DU)
      hDU hNA hNB
  have hsplit :
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (NA i j * Bc x k l + Ac x i j * NB k l)) =
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (NA i j * Bc x k l)) +
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (Ac x i j * NB k l)) := by
    calc
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (NA i j * Bc x k l + Ac x i j * NB k l)) =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          (U x i k * U x j l * (NA i j * Bc x k l) +
            U x i k * U x j l * (Ac x i j * NB k l)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
      _ = _ := by
          simp [Finset.sum_add_distrib]
  have hRhsA :
      inner0S (I := I) g x 2
        (nabla0SFun (E := E) (H := H) (I := I) (M := M) 2 cov X A x) (B x) =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (NA i j * Bc x k l) := by
    have h := inner0S_two_eq_coord (I := I) g x
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtBasis (I := I) x hx)
      (U x) (DifferentialGeometry.Tensor.Coordinates.gInvBasisAt (I := I) g x hx)
      (nabla0SFun (E := E) (H := H) (I := I) (M := M) 2 cov X A x) (B x)
    calc
      inner0S (I := I) g x 2
          (nabla0SFun (E := E) (H := H) (I := I) (M := M) 2 cov X A x) (B x) =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * NA i j * Bc x k l := by
          simpa [U, Bc, NA, frame,
            DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_basis_apply] using h
      _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (NA i j * Bc x k l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
  have hRhsB :
      inner0S (I := I) g x 2 (A x)
        (nabla0SFun (E := E) (H := H) (I := I) (M := M) 2 cov X B x) =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (Ac x i j * NB k l) := by
    have h := inner0S_two_eq_coord (I := I) g x
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtBasis (I := I) x hx)
      (U x) (DifferentialGeometry.Tensor.Coordinates.gInvBasisAt (I := I) g x hx)
      (A x)
      (nabla0SFun (E := E) (H := H) (I := I) (M := M) 2 cov X B x)
    calc
      inner0S (I := I) g x 2 (A x)
          (nabla0SFun (E := E) (H := H) (I := I) (M := M) 2 cov X B x) =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * Ac x i j * NB k l := by
          simpa [U, Ac, NB, frame,
            DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_basis_apply] using h
      _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (Ac x i j * NB k l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
  calc
    mvfderiv (I := I)
        (fun y : M => inner0S (I := I) g y 2 (A y) (B y)) x (X x) =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        (((DU i k * U x j l + U x i k * DU j l) * Ac x i j * Bc x k l +
          U x i k * U x j l * (DA i j * Bc x k l + Ac x i j * DB k l))) :=
        hleft_deriv
    _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (NA i j * Bc x k l + Ac x i j * NB k l) := halg
    _ = inner0S (I := I) g x 2
          (nabla0SFun (E := E) (H := H) (I := I) (M := M) 2 cov X A x) (B x) +
        inner0S (I := I) g x 2 (A x)
          (nabla0SFun (E := E) (H := H) (I := I) (M := M) 2 cov X B x) := by
          rw [hsplit, ← hRhsA, ← hRhsB]

theorem inner0S_two_metricCompatible_mvfderiv
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (nablaA nablaB :
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 3)
    (hA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov A nablaA)
    (hB : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov B nablaB)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M) :
    mvfderiv (I := I)
        (fun y : M => inner0S (I := I) g y 2 (A y) (B y)) x (X x) =
      inner0S (I := I) g x 2
        (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
          (nablaA x) (X x)) (B x) +
        inner0S (I := I) g x 2 (A x)
          (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
            (nablaB x) (X x)) := by
  classical
  let Idx : Type _ := DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E
  let frame : Idx -> (y : M) -> TangentSpace I y :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
  let hframe : IsLocalFrameOn I E 1 frame
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x) :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I) x
  let slots : Idx -> Idx -> Fin 2 -> Idx :=
    fun i j q => if q = 0 then i else j
  let U : M -> Idx -> Idx -> Real :=
    fun y i j =>
      DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent
        (I := I) g x i j (extChartAt I x y)
  let Ac : M -> Idx -> Idx -> Real :=
    fun y i j => A y (fun q : Fin 2 => if q = 0 then frame i y else frame j y)
  let Bc : M -> Idx -> Idx -> Real :=
    fun y i j => B y (fun q : Fin 2 => if q = 0 then frame i y else frame j y)
  let DA : Idx -> Idx -> Real :=
    fun i j => mvfderiv (I := I) (fun y : M => Ac y i j) x (X x)
  let DB : Idx -> Idx -> Real :=
    fun i j => mvfderiv (I := I) (fun y : M => Bc y i j) x (X x)
  let DU : Idx -> Idx -> Real :=
    fun i j => mvfderiv (I := I) (fun y : M => U y i j) x (X x)
  let Γ : Idx -> Idx -> Real :=
    fun i j =>
      DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov frame hframe x (X x) i j
  let NA : Idx -> Idx -> Real :=
    fun i j =>
      (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
        (nablaA x) (X x)) (fun q : Fin 2 => if q = 0 then frame i x else frame j x)
  let NB : Idx -> Idx -> Real :=
    fun i j =>
      (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
        (nablaB x) (X x)) (fun q : Fin 2 => if q = 0 then frame i x else frame j x)
  have hx : x ∈ DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_mem (I := I) x
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    simpa using (inferInstance : IsManifold I (∞ : WithTop ℕ∞) M)
  have hUmdiff : ∀ i j : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => U y i j) x := by
    intro i j
    simpa [U, Idx] using
      DifferentialGeometry.Tensor.Coordinates.gInvComp_mdiffAt (I := I) g x i j
  have hAmdiff : ∀ i j : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => Ac y i j) x := by
    intro i j
    have h := DifferentialGeometry.Tensor.Coordinates.tensor0S_eval_coordinateFrame_contMDiffAt
      (I := I) (𝕜 := Real) A x (slots i j)
    have hfun :
        (fun y : M => A y
          (fun a : Fin 2 => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
            (slots i j a) y)) =
          fun y : M => Ac y i j := by
      funext y
      exact congrArg (fun f : Fin 2 -> TangentSpace I y => A y f)
        (fin2_apply_ite (fun r : Idx => frame r y) i j)
    exact hfun ▸ h.mdifferentiableAt (by simp)
  have hBmdiff : ∀ i j : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => Bc y i j) x := by
    intro i j
    have h := DifferentialGeometry.Tensor.Coordinates.tensor0S_eval_coordinateFrame_contMDiffAt
      (I := I) (𝕜 := Real) B x (slots i j)
    have hfun :
        (fun y : M => B y
          (fun a : Fin 2 => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
            (slots i j a) y)) =
          fun y : M => Bc y i j := by
      funext y
      exact congrArg (fun f : Fin 2 -> TangentSpace I y => B y f)
        (fin2_apply_ite (fun r : Idx => frame r y) i j)
    exact hfun ▸ h.mdifferentiableAt (by simp)
  have hlocal :
      (fun y : M => inner0S (I := I) g y 2 (A y) (B y)) =ᶠ[𝓝 x]
        fun y : M => ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U y i k * U y j l * Ac y i j * Bc y k l := by
    filter_upwards
      [(DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet_open (I := I) x).mem_nhds hx]
      with y hy
    have h := inner0S_two_eq_coord (I := I) g y
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtBasis (I := I) x hy)
      (U y) (DifferentialGeometry.Tensor.Coordinates.gInvBasisAt (I := I) g x hy)
      (A y) (B y)
    simpa [U, Ac, Bc, frame, slots,
      DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_basis_apply] using h
  have hDU : ∀ p q : Idx,
      DU p q =
        - ((∑ a : Idx, Γ a p * U x a q) + (∑ a : Idx, Γ a q * U x p a)) := by
    intro p q
    have hzero := DifferentialGeometry.Tensor.Coordinates.gInvCovZeroAt
      (I := I) g cov X hmc x p q
    unfold DifferentialGeometry.Tensor.Coordinates.inverseMetricCovDerivForMetricCompAlongInFrame
      at hzero
    have hzero' :
        DU p q +
          (∑ a : Idx, Γ a p * U x a q) +
          (∑ a : Idx, Γ a q * U x p a) = 0 := by
      simpa [DU, U, Γ, frame, hframe, Idx] using hzero
    linarith
  have hDA_coord (p q : Idx) :
      DA p q =
        DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt (I := I)
          (fun y : M => X y) x (fun y : M => A y) (slots p q) := by
    have hfun :
        (fun y : M => Ac y p q) =
          fun y : M => A y
            (fun a : Fin 2 => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
              (slots p q a) y) := by
      funext y
      exact (congrArg (fun f : Fin 2 -> TangentSpace I y => A y f)
        (fin2_apply_ite (fun r : Idx => frame r y) p q)).symm
    calc
      DA p q =
          mvfderiv (I := I) (fun y : M => Ac y p q) x (X x) := rfl
      _ =
          mvfderiv (I := I)
            (fun y : M => A y
              (fun a : Fin 2 => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (slots p q a) y)) x (X x) := by
            rw [hfun]
      _ =
          DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt (I := I)
            (fun y : M => X y) x (fun y : M => A y) (slots p q) := by
            simp [DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt]
  have hDB_coord (p q : Idx) :
      DB p q =
        DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt (I := I)
          (fun y : M => X y) x (fun y : M => B y) (slots p q) := by
    have hfun :
        (fun y : M => Bc y p q) =
          fun y : M => B y
            (fun a : Fin 2 => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
              (slots p q a) y) := by
      funext y
      exact (congrArg (fun f : Fin 2 -> TangentSpace I y => B y f)
        (fin2_apply_ite (fun r : Idx => frame r y) p q)).symm
    calc
      DB p q =
          mvfderiv (I := I) (fun y : M => Bc y p q) x (X x) := rfl
      _ =
          mvfderiv (I := I)
            (fun y : M => B y
              (fun a : Fin 2 => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (slots p q a) y)) x (X x) := by
            rw [hfun]
      _ =
          DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt (I := I)
            (fun y : M => X y) x (fun y : M => B y) (slots p q) := by
            simp [DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt]
  have hNA : ∀ p q : Idx,
      NA p q =
        DA p q - (∑ a : Idx, Γ p a * Ac x a q) -
          (∑ a : Idx, Γ q a * Ac x p a) := by
    intro p q
    have happ := TotalNabla0SRealizes.apply (I := I) hA X x
      (fun r : Fin 2 => if r = 0 then frame p x else frame q x)
    have hcoord := DifferentialGeometry.Tensor.Coordinates.nabla0SFun_two_eval_coordFrame
      (I := I) cov X A x
      (DifferentialGeometry.Tensor.Coordinates.modelDeriv_eq_coordDeriv0SAt (I := I) X x A)
      p q
    have hs1 :
        (∑ a : Idx,
          DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
                x)
              x (X x) p a *
            A x (fun r : Fin 2 =>
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (if r = 0 then a else q) x)) =
          ∑ a : Idx, Γ p a * Ac x a q := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hslot :
          (fun r : Fin 2 =>
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (if r = 0 then a else q) x) =
            (fun r : Fin 2 => if r = 0 then frame a x else frame q x) :=
        fin2_apply_ite (fun r : Idx => frame r x) a q
      rw [hslot]
    have hs2 :
        (∑ a : Idx,
          DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
                x)
              x (X x) q a *
            A x (fun r : Fin 2 =>
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (if r = 0 then p else a) x)) =
          ∑ a : Idx, Γ q a * Ac x p a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hslot :
          (fun r : Fin 2 =>
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (if r = 0 then p else a) x) =
            (fun r : Fin 2 => if r = 0 then frame p x else frame a x) :=
        fin2_apply_ite (fun r : Idx => frame r x) p a
      rw [hslot]
    have hcoord' :
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov X A x
              (fun r : Fin 2 => if r = 0 then frame p x else frame q x) =
          DA p q - (∑ a : Idx, Γ p a * Ac x a q) -
            (∑ a : Idx, Γ q a * Ac x p a) := by
      calc
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov X A x
              (fun r : Fin 2 => if r = 0 then frame p x else frame q x)
            =
          (DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt (I := I)
              (fun y : M => X y) x (fun y : M => A y) (slots p q) -
              ∑ a : Idx,
                DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one
                      (I := I) x)
                    x (X x) p a *
                  A x (fun r : Fin 2 =>
                    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                      (if r = 0 then a else q) x)) -
              ∑ a : Idx,
                DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one
                      (I := I) x)
                    x (X x) q a *
                  A x (fun r : Fin 2 =>
                    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                      (if r = 0 then p else a) x) := by
            simpa [frame, slots] using hcoord
        _ = DA p q - (∑ a : Idx, Γ p a * Ac x a q) -
            (∑ a : Idx, Γ q a * Ac x p a) := by
            rw [← hDA_coord p q, hs1, hs2]
    calc
      NA p q =
          nablaA x (Fin.cons (X x)
            (fun r : Fin 2 => if r = 0 then frame p x else frame q x)) := by
            simp [NA, tensor0S_curry_apply_cons]
      _ =
          nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov X A x
              (fun r : Fin 2 => if r = 0 then frame p x else frame q x) := happ
      _ =
          DA p q - (∑ a : Idx, Γ p a * Ac x a q) -
            (∑ a : Idx, Γ q a * Ac x p a) := hcoord'
  have hNB : ∀ p q : Idx,
      NB p q =
        DB p q - (∑ a : Idx, Γ p a * Bc x a q) -
          (∑ a : Idx, Γ q a * Bc x p a) := by
    intro p q
    have happ := TotalNabla0SRealizes.apply (I := I) hB X x
      (fun r : Fin 2 => if r = 0 then frame p x else frame q x)
    have hcoord := DifferentialGeometry.Tensor.Coordinates.nabla0SFun_two_eval_coordFrame
      (I := I) cov X B x
      (DifferentialGeometry.Tensor.Coordinates.modelDeriv_eq_coordDeriv0SAt (I := I) X x B)
      p q
    have hs1 :
        (∑ a : Idx,
          DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
                x)
              x (X x) p a *
            B x (fun r : Fin 2 =>
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (if r = 0 then a else q) x)) =
          ∑ a : Idx, Γ p a * Bc x a q := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hslot :
          (fun r : Fin 2 =>
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (if r = 0 then a else q) x) =
            (fun r : Fin 2 => if r = 0 then frame a x else frame q x) :=
        fin2_apply_ite (fun r : Idx => frame r x) a q
      rw [hslot]
    have hs2 :
        (∑ a : Idx,
          DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
                x)
              x (X x) q a *
            B x (fun r : Fin 2 =>
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (if r = 0 then p else a) x)) =
          ∑ a : Idx, Γ q a * Bc x p a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hslot :
          (fun r : Fin 2 =>
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                (if r = 0 then p else a) x) =
            (fun r : Fin 2 => if r = 0 then frame p x else frame a x) :=
        fin2_apply_ite (fun r : Idx => frame r x) p a
      rw [hslot]
    have hcoord' :
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov X B x
              (fun r : Fin 2 => if r = 0 then frame p x else frame q x) =
          DB p q - (∑ a : Idx, Γ p a * Bc x a q) -
            (∑ a : Idx, Γ q a * Bc x p a) := by
      calc
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov X B x
              (fun r : Fin 2 => if r = 0 then frame p x else frame q x)
            =
          (DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt (I := I)
              (fun y : M => X y) x (fun y : M => B y) (slots p q) -
              ∑ a : Idx,
                DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one
                      (I := I) x)
                    x (X x) p a *
                  B x (fun r : Fin 2 =>
                    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                      (if r = 0 then a else q) x)) -
              ∑ a : Idx,
                DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one
                      (I := I) x)
                    x (X x) q a *
                  B x (fun r : Fin 2 =>
                    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
                      (if r = 0 then p else a) x) := by
            simpa [frame, slots] using hcoord
        _ = DB p q - (∑ a : Idx, Γ p a * Bc x a q) -
            (∑ a : Idx, Γ q a * Bc x p a) := by
            rw [← hDB_coord p q, hs1, hs2]
    calc
      NB p q =
          nablaB x (Fin.cons (X x)
            (fun r : Fin 2 => if r = 0 then frame p x else frame q x)) := by
            simp [NB, tensor0S_curry_apply_cons]
      _ =
          nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov X B x
              (fun r : Fin 2 => if r = 0 then frame p x else frame q x) := happ
      _ =
          DB p q - (∑ a : Idx, Γ p a * Bc x a q) -
            (∑ a : Idx, Γ q a * Bc x p a) := hcoord'
  have hleft_deriv :
      mvfderiv (I := I)
          (fun y : M => inner0S (I := I) g y 2 (A y) (B y)) x (X x) =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          (((DU i k * U x j l + U x i k * DU j l) * Ac x i j * Bc x k l +
            U x i k * U x j l * (DA i j * Bc x k l + Ac x i j * DB k l))) := by
    calc
      mvfderiv (I := I)
          (fun y : M => inner0S (I := I) g y 2 (A y) (B y)) x (X x) =
        mvfderiv (I := I)
          (fun y : M => ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
            U y i k * U y j l * Ac y i j * Bc y k l) x (X x) := by
          exact DifferentialGeometry.Tensor.Coordinates.deriv_congr_nhds (I := I)
            (x := x) (X x) hlocal
      _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          (((DU i k * U x j l + U x i k * DU j l) * Ac x i j * Bc x k l +
            U x i k * U x j l * (DA i j * Bc x k l + Ac x i j * DB k l))) := by
          simpa [U, Ac, Bc, DA, DB, DU] using
            deriv4sum (I := I) (U := U) (A := Ac) (B := Bc)
              (x := x) (v := X x) hUmdiff hAmdiff hBmdiff
  have halg :
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          (((DU i k * U x j l + U x i k * DU j l) * Ac x i j * Bc x k l +
            U x i k * U x j l * (DA i j * Bc x k l + Ac x i j * DB k l)))) =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (NA i j * Bc x k l + Ac x i j * NB k l) :=
    inner0S_two_metricCompatible_coord_algebra
      (U := U x) (Γ := Γ) (A := Ac x) (B := Bc x)
      (DA := DA) (DB := DB) (NA := NA) (NB := NB) (DU := DU)
      hDU hNA hNB
  have hsplit :
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (NA i j * Bc x k l + Ac x i j * NB k l)) =
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (NA i j * Bc x k l)) +
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (Ac x i j * NB k l)) := by
    calc
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (NA i j * Bc x k l + Ac x i j * NB k l)) =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          (U x i k * U x j l * (NA i j * Bc x k l) +
            U x i k * U x j l * (Ac x i j * NB k l)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
      _ = _ := by
          simp [Finset.sum_add_distrib]
  have hRhsA :
      inner0S (I := I) g x 2
        (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
          (nablaA x) (X x)) (B x) =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (NA i j * Bc x k l) := by
    have h := inner0S_two_eq_coord (I := I) g x
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtBasis (I := I) x hx)
      (U x) (DifferentialGeometry.Tensor.Coordinates.gInvBasisAt (I := I) g x hx)
      (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
        (nablaA x) (X x)) (B x)
    calc
      inner0S (I := I) g x 2
          (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
            (nablaA x) (X x)) (B x) =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * NA i j * Bc x k l := by
          simpa [U, Bc, NA, frame,
            DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_basis_apply] using h
      _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (NA i j * Bc x k l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
  have hRhsB :
      inner0S (I := I) g x 2 (A x)
        (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
          (nablaB x) (X x)) =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (Ac x i j * NB k l) := by
    have h := inner0S_two_eq_coord (I := I) g x
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtBasis (I := I) x hx)
      (U x) (DifferentialGeometry.Tensor.Coordinates.gInvBasisAt (I := I) g x hx)
      (A x)
      (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
        (nablaB x) (X x))
    calc
      inner0S (I := I) g x 2 (A x)
          (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
            (nablaB x) (X x)) =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * Ac x i j * NB k l := by
          simpa [U, Ac, NB, frame,
            DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_basis_apply] using h
      _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (Ac x i j * NB k l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
  calc
    mvfderiv (I := I)
        (fun y : M => inner0S (I := I) g y 2 (A y) (B y)) x (X x) =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        (((DU i k * U x j l + U x i k * DU j l) * Ac x i j * Bc x k l +
          U x i k * U x j l * (DA i j * Bc x k l + Ac x i j * DB k l))) :=
        hleft_deriv
    _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          U x i k * U x j l * (NA i j * Bc x k l + Ac x i j * NB k l) := halg
    _ = inner0S (I := I) g x 2
          (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
            (nablaA x) (X x)) (B x) +
        inner0S (I := I) g x 2 (A x)
          (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
            (nablaB x) (X x)) := by
          rw [hsplit, ← hRhsA, ← hRhsB]

end

end Tensor0SBundle
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Metric/TensorInner/Tensor0S/Calculus/CovariantDerivative.lean ======
