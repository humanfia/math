-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Commutator/Basic.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Raising.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.CovariantDerivativeFields

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Commutator/Basic.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

def nabla3InnerSlots
    (frame : CoordinateIdx (𝕜 := Real) E → (x : M) → TangentSpace I x) (x : M)
    (d₂ : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    Fin 5 → TangentSpace I x :=
  Fin.cons (frame d₂ x) (frameTuple (I := I) frame x m)

def nabla3FrameTuple
    (frame : CoordinateIdx (𝕜 := Real) E → (x : M) → TangentSpace I x) (x : M)
    (d₀ d₁ d₂ : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    Fin 7 → TangentSpace I x :=
  metricTraceInput (I := I) (frame d₀ x) (frame d₁ x)
    (nabla3InnerSlots (I := I) frame x d₂ m)

omit [I.Boundaryless] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem nabla3FrameTuple_eq_metricTraceInput
    (frame : CoordinateIdx (𝕜 := Real) E → (x : M) → TangentSpace I x) (x : M)
    (d₀ d₁ d₂ : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    nabla3FrameTuple (I := I) frame x d₀ d₁ d₂ m =
      metricTraceInput (I := I) (frame d₀ x) (frame d₁ x)
        (nabla3InnerSlots (I := I) frame x d₂ m) := rfl

def nablaLapCommReactionTerm
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x₀ : M)
    (a b c : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    Real :=
  (nabla3Rm04Field (I := I) S t x₀
        (nabla3FrameTuple (I := I) (coordinateFrameAt (I := I) x₀) x₀ a b c m) -
      nabla3Rm04Field (I := I) S t x₀
        (nabla3FrameTuple (I := I) (coordinateFrameAt (I := I) x₀) x₀ a c b m)) +
    curvatureAction0SAt (I := I) (S.base.rm13 t) (nablaRm04Field (I := I) S t x₀)
      (coordinateFrameAt (I := I) x₀ a x₀) (coordinateFrameAt (I := I) x₀ c x₀)
      (nabla3InnerSlots (I := I) (coordinateFrameAt (I := I) x₀) x₀ b m)

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaLapComm_pointwise
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (a b c : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    nabla3Rm04Field (I := I) S (t : Real) x₀
        (nabla3FrameTuple (I := I) (coordinateFrameAt (I := I) x₀) x₀ a b c m) -
      nabla3Rm04Field (I := I) S (t : Real) x₀
        (nabla3FrameTuple (I := I) (coordinateFrameAt (I := I) x₀) x₀ c a b m) =
      nablaLapCommReactionTerm (I := I) S (t : Real) x₀ a b c m := by
  classical
  have hR2 :=
    nablaRm04_ricciIdentityAt (I := I) S t x₀
      (coordinateFrameAt (I := I) x₀ a x₀) (coordinateFrameAt (I := I) x₀ c x₀)
      (nabla3InnerSlots (I := I) (coordinateFrameAt (I := I) x₀) x₀ b m)
  rw [nablaLapCommReactionTerm]
  simp only [nabla3FrameTuple, nabla3InnerSlots] at hR2 ⊢
  linarith [hR2]

def roughLapNablaRmComp
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x₀ : M)
    (gInv : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real)
    (c : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    Real :=
  ∑ a : CoordinateIdx (𝕜 := Real) E, ∑ b : CoordinateIdx (𝕜 := Real) E,
    gInv a b *
      nabla3Rm04Field (I := I) S t x₀
        (nabla3FrameTuple (I := I) (coordinateFrameAt (I := I) x₀) x₀ a b c m)

def nablaRoughLapRmComp
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x₀ : M)
    (gInv : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real)
    (c : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    Real :=
  ∑ a : CoordinateIdx (𝕜 := Real) E, ∑ b : CoordinateIdx (𝕜 := Real) E,
    gInv a b *
      nabla3Rm04Field (I := I) S t x₀
        (nabla3FrameTuple (I := I) (coordinateFrameAt (I := I) x₀) x₀ c a b m)

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaLapComm_trace
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (gInv : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real)
    (c : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    roughLapNablaRmComp (I := I) S (t : Real) x₀ gInv c m -
        nablaRoughLapRmComp (I := I) S (t : Real) x₀ gInv c m =
      ∑ a : CoordinateIdx (𝕜 := Real) E, ∑ b : CoordinateIdx (𝕜 := Real) E,
        gInv a b * nablaLapCommReactionTerm (I := I) S (t : Real) x₀ a b c m := by
  classical
  rw [roughLapNablaRmComp, nablaRoughLapRmComp]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_sub, nablaLapComm_pointwise (I := I) S t x₀ a b c m]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaLapComm_orthonormalTrace
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (gInv : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real)
    (horth : ∀ i j : CoordinateIdx (𝕜 := Real) E, gInv i j = if i = j then 1 else 0)
    (c : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    roughLapNablaRmComp (I := I) S (t : Real) x₀ gInv c m -
        nablaRoughLapRmComp (I := I) S (t : Real) x₀ gInv c m =
      ∑ a : CoordinateIdx (𝕜 := Real) E,
        nablaLapCommReactionTerm (I := I) S (t : Real) x₀ a a c m := by
  classical
  rw [nablaLapComm_trace (I := I) S t x₀ gInv c m]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [horth a a, ite_eq_left rfl, one_mul]
  · intro b _ hb
    rw [horth a b, ite_eq_right (fun h => hb h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ a) h

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaLapComm_secondTerm_eq
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (a b c : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    curvatureAction0SAt (I := I) (S.base.rm13 (t : Real))
        (nablaRm04Field (I := I) S (t : Real) x₀)
        (coordinateFrameAt (I := I) x₀ a x₀) (coordinateFrameAt (I := I) x₀ c x₀)
        (nabla3InnerSlots (I := I) (coordinateFrameAt (I := I) x₀) x₀ b m) =
      nabla3Rm04Field (I := I) S (t : Real) x₀
          (nabla3FrameTuple (I := I) (coordinateFrameAt (I := I) x₀) x₀ a c b m) -
        nabla3Rm04Field (I := I) S (t : Real) x₀
          (nabla3FrameTuple (I := I) (coordinateFrameAt (I := I) x₀) x₀ c a b m) := by
  have hR2 :=
    nablaRm04_ricciIdentityAt (I := I) S t x₀
      (coordinateFrameAt (I := I) x₀ a x₀) (coordinateFrameAt (I := I) x₀ c x₀)
      (nabla3InnerSlots (I := I) (coordinateFrameAt (I := I) x₀) x₀ b m)
  simp only [nabla3FrameTuple, nabla3InnerSlots] at hR2 ⊢
  exact hR2.symm

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaLapCommReactionTerm_eq_nabla3
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (a b c : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    nablaLapCommReactionTerm (I := I) S (t : Real) x₀ a b c m =
      nabla3Rm04Field (I := I) S (t : Real) x₀
          (nabla3FrameTuple (I := I) (coordinateFrameAt (I := I) x₀) x₀ a b c m) -
        nabla3Rm04Field (I := I) S (t : Real) x₀
          (nabla3FrameTuple (I := I) (coordinateFrameAt (I := I) x₀) x₀ c a b m) :=
  (nablaLapComm_pointwise (I := I) S t x₀ a b c m).symm

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Commutator/Basic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Raising.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem solution_rm04LowersRm13At
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M) :
    DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
      (S.base.metric t) x (S.base.rm13 t x) (S.base.rm04 t x) := by
  have h :=
    rm04LowersRm13At_of_realizes
      (I := I) (S.base.metric t)
      (metricCov (I := I) (M := M) (S.base.metric t))
      (metricRm13 (I := I) (M := M) (S.base.metric t))
      (metricRm04 (I := I) (M := M) (S.base.metric t))
      (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm13Realizes
      (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm04Realizes
      x
  simpa [SolutionFamily.rm13, SolutionFamily.rm04] using h

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem rm13_apply_eq_rm04_raise
    (g : SmoothRiemannianMetric I M) {x : M}
    (Rm13 : Tensor13At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (hLower : DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I) g x Rm13 Rm04)
    (β : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (X Y Z : TangentSpace I x) :
    Rm13 β (vec3 (I := I) X Y Z) =
      Rm04 (vec4 (I := I) X Y Z (cotangentSharp (I := I) g x β)) := by
  have hL := hLower X Y Z (cotangentSharp (I := I) g x β)
  rw [hL]
  have hβ :
      dualToCotangent (I := I)
          ((tangentFlatLinear (I := I) g x) (cotangentSharp (I := I) g x β)) = β := by
    refine cotangentToDualLinear_injective (I := I) (x := x) ?_
    rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply,
      cotangentToDual_dualToCotangent]
    ext X
    rw [tangentFlatLinear_apply, cotangentToDual_apply,
      cotangentSharp_inner_eval]
  rw [hβ]

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem curvatureAction0SAt_eq_rm04_raise
    (g : SmoothRiemannianMetric I M)
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M} {s : ℕ}
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (hLower : DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I) g x (Rm13 x) Rm04)
    (alpha : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (X Y : TangentSpace I x) (slots : Fin s → TangentSpace I x) :
    curvatureAction0SAt (I := I) Rm13 alpha X Y slots =
      -∑ q : Fin s,
        Rm04 (vec4 (I := I) X Y (slots q)
          (cotangentSharp (I := I) g x
            (oneFormAtSlot0S (I := I) alpha slots q))) := by
  change
    -∑ q : Fin s,
      Rm13 x (oneFormAtSlot0S (I := I) alpha slots q)
        (vec3 (I := I) X Y (slots q)) = _
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  exact rm13_apply_eq_rm04_raise (I := I) g (Rm13 x) Rm04 hLower
    (oneFormAtSlot0S (I := I) alpha slots q) X Y (slots q)

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem nablaLapComm_secondTerm_eq_rm04_raise
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x₀ : M)
    (a b c : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    curvatureAction0SAt (I := I) (S.base.rm13 t)
        (nablaRm04Field (I := I) S t x₀)
        (coordinateFrameAt (I := I) x₀ a x₀) (coordinateFrameAt (I := I) x₀ c x₀)
        (nabla3InnerSlots (I := I) (coordinateFrameAt (I := I) x₀) x₀ b m) =
      -∑ q : Fin 5,
        S.base.rm04 t x₀
          (vec4 (I := I) (coordinateFrameAt (I := I) x₀ a x₀)
            (coordinateFrameAt (I := I) x₀ c x₀)
            (nabla3InnerSlots (I := I) (coordinateFrameAt (I := I) x₀) x₀ b m q)
            (cotangentSharp (I := I) (S.base.metric t) x₀
              (oneFormAtSlot0S (I := I) (nablaRm04Field (I := I) S t x₀)
                (nabla3InnerSlots (I := I) (coordinateFrameAt (I := I) x₀) x₀ b m) q))) :=
  curvatureAction0SAt_eq_rm04_raise (I := I) (S.base.metric t) (S.base.rm13 t)
    (S.base.rm04 t x₀)
    (solution_rm04LowersRm13At (I := I) S t x₀)
    (nablaRm04Field (I := I) S t x₀)
    (coordinateFrameAt (I := I) x₀ a x₀) (coordinateFrameAt (I := I) x₀ c x₀)
    (nabla3InnerSlots (I := I) (coordinateFrameAt (I := I) x₀) x₀ b m)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Raising.lean ======
