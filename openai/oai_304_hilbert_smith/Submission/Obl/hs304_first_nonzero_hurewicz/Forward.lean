module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.FirstHurewicz1
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology4
import all LeanPool.HopfProblem.Hurewicz.SecondHurewicz
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz1
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2
import all Submission.Obl.hs304_first_nonzero_hurewicz.CubicalChains
import all Submission.Obl.hs304_first_nonzero_hurewicz.Equivalence

/-!
# A cubical Hurewicz homomorphism in arbitrary degree

The suspension and path-homology construction below is adapted from
`LeanPool.HopfProblem`, file `Hurewicz/HigherHurewicz2.lean`, namespace
`FifthHurewicz`. Here the remaining cube has arbitrary dimension and its
fundamental chain is the oriented triangulation. Its boundary cancellation
uses `CubicalChains.fundamentalCubeChain_boundary_image`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Submission.Obl.hs304_first_nonzero_hurewicz
namespace OrientedHurewicz

open Mathoverflow1973
open HigherHurewicz.CubeTriangulation
open scoped BigOperators

attribute [local instance] PeriodTorusHigherHomology.integerLinearMapModule
  PeriodTorusHigherHomology.integerTensorModule

variable {X : Type} [TopologicalSpace X]

abbrev Remaining (d : ℕ) := {i : Fin (d + 2) // i ≠ 0}

abbrev BasedLoopSpace (d : ℕ) (x : X) := GenLoop (Remaining d) X x

def remainingCoordinates (d : ℕ) : C(CubeN (d + 1), Remaining d → unitInterval) where
  toFun u j := u (j.val.pred j.property)
  continuous_toFun := by fun_prop

theorem remainingCoordinates_boundary (d : ℕ) (u : CubeN (d + 1))
    (hu : u ∈ Cube.boundary (Fin (d + 1))) :
    remainingCoordinates d u ∈ Cube.boundary (Remaining d) := by
  obtain ⟨i, hi⟩ := hu
  refine ⟨⟨i.succ, Fin.succ_ne_zero i⟩, ?_⟩
  simpa [remainingCoordinates] using hi

def evaluation (d : ℕ) (x : X) : C(BasedLoopSpace d x × CubeN (d + 1), X) where
  toFun z := z.1 (remainingCoordinates d z.2)
  continuous_toFun := by fun_prop

theorem evaluation_comp_boundary {A : Type} [TopologicalSpace A] (d : ℕ) (x : X)
    (f : C(A, CubeN (d + 1))) (hf : ∀ a, f a ∈ Cube.boundary (Fin (d + 1))) :
    (evaluation d x).comp ((ContinuousMap.id (BasedLoopSpace d x)).prodMap f) =
      ContinuousMap.const (BasedLoopSpace d x × A) x := by
  ext z
  exact z.1.property _ (remainingCoordinates_boundary d _ (hf z.2))

theorem evaluated_edge_boundaryMap {A : Type} [TopologicalSpace A] (d : ℕ) (x : X)
    (a : FirstHurewicz.Chains (BasedLoopSpace d x) 1) (k : ℕ)
    (b : FirstHurewicz.Chains A k) (f : C(A, CubeN (d + 1)))
    (hf : ∀ t, f t ∈ Cube.boundary (Fin (d + 1))) :
    FirstHurewicz.inducedChain (evaluation d x) (k + 1)
        (PeriodTorusHigherHomology.crossProductEdge (BasedLoopSpace d x) (CubeN (d + 1)) k
          a (FirstHurewicz.inducedChain f k b)) =
      FirstHurewicz.inducedChain (ContinuousMap.const (BasedLoopSpace d x × A) x) (k + 1)
        (PeriodTorusHigherHomology.crossProductEdge (BasedLoopSpace d x) A k a b) := by
  have h := PeriodTorusHigherHomology.crossProductEdge_natural
    (ContinuousMap.id (BasedLoopSpace d x)) f k a b
  rw [FirstHurewicz.inducedChain_id, LinearMap.id_apply] at h
  rw [← h]
  change ((FirstHurewicz.inducedChain (evaluation d x) (k + 1)).comp
    (FirstHurewicz.inducedChain ((ContinuousMap.id (BasedLoopSpace d x)).prodMap f) (k + 1))) _ = _
  rw [← FirstHurewicz.inducedChain_comp, evaluation_comp_boundary d x f hf]

theorem evaluated_triangle_boundaryMap {A : Type} [TopologicalSpace A] (d : ℕ) (x : X)
    (a : FirstHurewicz.Chains (BasedLoopSpace d x) 2) (k : ℕ)
    (b : FirstHurewicz.Chains A k) (f : C(A, CubeN (d + 1)))
    (hf : ∀ t, f t ∈ Cube.boundary (Fin (d + 1))) :
    FirstHurewicz.inducedChain (evaluation d x) (k + 2)
        (PeriodTorusHigherHomology.crossProductTriangle (BasedLoopSpace d x) (CubeN (d + 1)) k
          a (FirstHurewicz.inducedChain f k b)) =
      FirstHurewicz.inducedChain (ContinuousMap.const (BasedLoopSpace d x × A) x) (k + 2)
        (PeriodTorusHigherHomology.crossProductTriangle (BasedLoopSpace d x) A k a b) := by
  have h := PeriodTorusHigherHomology.crossProductTriangle_natural
    (ContinuousMap.id (BasedLoopSpace d x)) f k a b
  rw [FirstHurewicz.inducedChain_id, LinearMap.id_apply] at h
  rw [← h]
  change ((FirstHurewicz.inducedChain (evaluation d x) (k + 2)).comp
    (FirstHurewicz.inducedChain ((ContinuousMap.id (BasedLoopSpace d x)).prodMap f) (k + 2))) _ = _
  rw [← FirstHurewicz.inducedChain_comp, evaluation_comp_boundary d x f hf]

theorem evaluated_edge_cubeBoundary_cancel (d : ℕ) (x : X)
    (a : FirstHurewicz.Chains (BasedLoopSpace d x) 1) :
    FirstHurewicz.inducedChain (evaluation d x) (d + 1)
      (PeriodTorusHigherHomology.crossProductEdge (BasedLoopSpace d x) (CubeN (d + 1)) d a
        (((FirstHurewicz.singularComplex (CubeN (d + 1))).d (d + 1) d).hom
          (CubicalChains.fundamentalCubeChain (d + 1)))) = 0 := by
  apply CubicalChains.fundamentalCubeChain_boundary_image d
    ((FirstHurewicz.inducedChain (evaluation d x) (d + 1)).comp
      (PeriodTorusHigherHomology.crossProductEdge (BasedLoopSpace d x) (CubeN (d + 1)) d a))
    (FirstHurewicz.inducedChain
      (ContinuousMap.const (BasedLoopSpace d x × FirstHurewicz.Simplex d) x) (d + 1)
      (PeriodTorusHigherHomology.crossProductEdge (BasedLoopSpace d x) (FirstHurewicz.Simplex d) d a
        (FirstHurewicz.simplexChain (FirstHurewicz.Simplex d) d (ContinuousMap.id _))))
  intro σ hσ
  change FirstHurewicz.inducedChain (evaluation d x) (d + 1)
    (PeriodTorusHigherHomology.crossProductEdge (BasedLoopSpace d x) (CubeN (d + 1)) d a
      (FirstHurewicz.simplexChain (CubeN (d + 1)) d σ)) = _
  have hσ' : FirstHurewicz.inducedChain σ d
      (FirstHurewicz.simplexChain (FirstHurewicz.Simplex d) d (ContinuousMap.id _)) =
      FirstHurewicz.simplexChain (CubeN (d + 1)) d σ := by
    rw [FirstHurewicz.inducedChain_simplex, ContinuousMap.comp_id]
  rw [← hσ']
  exact evaluated_edge_boundaryMap d x a d _ σ hσ

theorem evaluated_triangle_cubeBoundary_cancel (d : ℕ) (x : X)
    (a : FirstHurewicz.Chains (BasedLoopSpace d x) 2) :
    FirstHurewicz.inducedChain (evaluation d x) (d + 2)
      (PeriodTorusHigherHomology.crossProductTriangle (BasedLoopSpace d x) (CubeN (d + 1)) d a
        (((FirstHurewicz.singularComplex (CubeN (d + 1))).d (d + 1) d).hom
          (CubicalChains.fundamentalCubeChain (d + 1)))) = 0 := by
  apply CubicalChains.fundamentalCubeChain_boundary_image d
    ((FirstHurewicz.inducedChain (evaluation d x) (d + 2)).comp
      (PeriodTorusHigherHomology.crossProductTriangle (BasedLoopSpace d x) (CubeN (d + 1)) d a))
    (FirstHurewicz.inducedChain
      (ContinuousMap.const (BasedLoopSpace d x × FirstHurewicz.Simplex d) x) (d + 2)
      (PeriodTorusHigherHomology.crossProductTriangle (BasedLoopSpace d x) (FirstHurewicz.Simplex d) d a
        (FirstHurewicz.simplexChain (FirstHurewicz.Simplex d) d (ContinuousMap.id _))))
  intro σ hσ
  change FirstHurewicz.inducedChain (evaluation d x) (d + 2)
    (PeriodTorusHigherHomology.crossProductTriangle (BasedLoopSpace d x) (CubeN (d + 1)) d a
      (FirstHurewicz.simplexChain (CubeN (d + 1)) d σ)) = _
  have hσ' : FirstHurewicz.inducedChain σ d
      (FirstHurewicz.simplexChain (FirstHurewicz.Simplex d) d (ContinuousMap.id _)) =
      FirstHurewicz.simplexChain (CubeN (d + 1)) d σ := by
    rw [FirstHurewicz.inducedChain_simplex, ContinuousMap.comp_id]
  rw [← hσ']
  exact evaluated_triangle_boundaryMap d x a d _ σ hσ

def suspensionOne (d : ℕ) (x : X) :
    FirstHurewicz.Chains (BasedLoopSpace d x) 1 →ₗ[ℤ] FirstHurewicz.Chains X (d + 2) :=
  (FirstHurewicz.inducedChain (evaluation d x) (d + 2)).comp
    (PeriodTorusHigherHomology.integerBilinearRightApply
      (PeriodTorusHigherHomology.crossProductEdge (BasedLoopSpace d x) (CubeN (d + 1)) (d + 1))
      (CubicalChains.fundamentalCubeChain (d + 1)))

def suspensionTwo (d : ℕ) (x : X) :
    FirstHurewicz.Chains (BasedLoopSpace d x) 2 →ₗ[ℤ] FirstHurewicz.Chains X (d + 3) :=
  (FirstHurewicz.inducedChain (evaluation d x) (d + 3)).comp
    (PeriodTorusHigherHomology.integerBilinearRightApply
      (PeriodTorusHigherHomology.crossProductTriangle (BasedLoopSpace d x) (CubeN (d + 1)) (d + 1))
      (CubicalChains.fundamentalCubeChain (d + 1)))

theorem suspensionOne_boundary (d : ℕ) (x : X)
    (a : FirstHurewicz.Chains (BasedLoopSpace d x) 1)
    (ha : FirstHurewicz.boundaryOne (BasedLoopSpace d x) a = 0) :
    ((FirstHurewicz.singularComplex X).d (d + 2) (d + 1)).hom (suspensionOne d x a) = 0 := by
  change ((FirstHurewicz.singularComplex X).d (d + 2) (d + 1)).hom
    (FirstHurewicz.inducedChain (evaluation d x) (d + 2)
      (PeriodTorusHigherHomology.crossProductEdge _ _ (d + 1) a
        (CubicalChains.fundamentalCubeChain (d + 1)))) = 0
  rw [← FirstHurewicz.inducedChain_boundary, PeriodTorusHigherHomology.crossProductEdge_boundary d]
  change FirstHurewicz.inducedChain (evaluation d x) (d + 1)
    (PeriodTorusHigherHomology.crossProductZeroLeft _ _ (d + 1)
      (FirstHurewicz.boundaryOne _ a) (CubicalChains.fundamentalCubeChain (d + 1)) -
      PeriodTorusHigherHomology.crossProductEdge _ _ d a
        (((FirstHurewicz.singularComplex (CubeN (d + 1))).d (d + 1) d).hom
          (CubicalChains.fundamentalCubeChain (d + 1)))) = 0
  rw [ha, map_zero, LinearMap.zero_apply, zero_sub, map_neg,
    evaluated_edge_cubeBoundary_cancel, neg_zero]

theorem suspensionTwo_boundary (d : ℕ) (x : X)
    (a : FirstHurewicz.Chains (BasedLoopSpace d x) 2) :
    ((FirstHurewicz.singularComplex X).d (d + 3) (d + 2)).hom (suspensionTwo d x a) =
      suspensionOne d x (FirstHurewicz.boundaryTwo (BasedLoopSpace d x) a) := by
  change ((FirstHurewicz.singularComplex X).d (d + 3) (d + 2)).hom
    (FirstHurewicz.inducedChain (evaluation d x) (d + 3)
      (PeriodTorusHigherHomology.crossProductTriangle _ _ (d + 1) a
        (CubicalChains.fundamentalCubeChain (d + 1)))) = _
  rw [← FirstHurewicz.inducedChain_boundary, PeriodTorusHigherHomology.crossProductTriangle_boundary d]
  change FirstHurewicz.inducedChain (evaluation d x) (d + 2)
    (PeriodTorusHigherHomology.crossProductEdge _ _ (d + 1)
      (FirstHurewicz.boundaryTwo _ a) (CubicalChains.fundamentalCubeChain (d + 1)) +
      PeriodTorusHigherHomology.crossProductTriangle _ _ d a
        (((FirstHurewicz.singularComplex (CubeN (d + 1))).d (d + 1) d).hom
          (CubicalChains.fundamentalCubeChain (d + 1)))) = _
  rw [map_add, evaluated_triangle_cubeBoundary_cancel, add_zero]
  rfl

def pathCubeCycle (d : ℕ) (x : X)
    (p : Path (GenLoop.const : BasedLoopSpace d x) GenLoop.const) :
    SingularMayerVietoris.ModuleHomology.Cycle (FirstHurewicz.singularComplex X) (d + 2) :=
  SingularMayerVietoris.ModuleHomology.mkCycle _ _ (suspensionOne d x (FirstHurewicz.pathChain p))
    (suspensionOne_boundary d x _ (FirstHurewicz.boundaryOne_loop p))

def pathCubeClass (d : ℕ) (x : X)
    (p : Path (GenLoop.const : BasedLoopSpace d x) GenLoop.const) :
    SingularMayerVietoris.SingularHomology X (d + 2) :=
  SingularMayerVietoris.ModuleHomology.cycleClass _ _ (pathCubeCycle d x p)

theorem pathCubeClass_homotopic (d : ℕ) (x : X)
    {p q : Path (GenLoop.const : BasedLoopSpace d x) GenLoop.const} (h : p.Homotopic q) :
    pathCubeClass d x p = pathCubeClass d x q := by
  obtain ⟨H⟩ := h
  apply (SingularMayerVietoris.ModuleHomology.cycleClass_eq_iff _ _ _ _).mpr
  refine ⟨suspensionTwo d x (FirstHurewicz.homotopyChain H), ?_⟩
  rw [suspensionTwo_boundary, FirstHurewicz.boundaryTwo_loopHomotopy, map_sub]
  rfl

theorem pathCubeClass_refl (d : ℕ) (x : X) :
    pathCubeClass d x (Path.refl (GenLoop.const : BasedLoopSpace d x)) = 0 := by
  apply (SingularMayerVietoris.ModuleHomology.cycleClass_eq_zero_iff _ _ _).mpr
  refine ⟨suspensionTwo d x (FirstHurewicz.constantTriangleChain (GenLoop.const : BasedLoopSpace d x)), ?_⟩
  rw [suspensionTwo_boundary, FirstHurewicz.boundaryTwo_constantTriangleChain]
  rfl

theorem pathCubeClass_trans (d : ℕ) (x : X)
    (p q : Path (GenLoop.const : BasedLoopSpace d x) GenLoop.const) :
    pathCubeClass d x (p.trans q) = pathCubeClass d x p + pathCubeClass d x q := by
  unfold pathCubeClass
  rw [← map_add]
  apply (SingularMayerVietoris.ModuleHomology.cycleClass_eq_iff _ _ _ _).mpr
  refine ⟨-suspensionTwo d x (FirstHurewicz.concatChain p q), ?_⟩
  rw [map_neg, suspensionTwo_boundary, FirstHurewicz.boundaryTwo_concatChain, map_add, map_sub]
  change _ = suspensionOne d x (FirstHurewicz.pathChain (p.trans q)) -
    (suspensionOne d x (FirstHurewicz.pathChain p) + suspensionOne d x (FirstHurewicz.pathChain q))
  abel

def cubeHomologyClass (d : ℕ) {x : X} (p : GenLoop (Fin (d + 2)) X x) :
    SingularMayerVietoris.SingularHomology X (d + 2) :=
  pathCubeClass d x (GenLoop.toLoop (0 : Fin (d + 2)) p)

theorem cubeHomologyClass_homotopic (d : ℕ) {x : X}
    {p q : GenLoop (Fin (d + 2)) X x} (h : GenLoop.Homotopic p q) :
    cubeHomologyClass d p = cubeHomologyClass d q :=
  pathCubeClass_homotopic d x (GenLoop.homotopicTo (0 : Fin (d + 2)) h)

theorem toLoop_const (d : ℕ) {x : X} :
    GenLoop.toLoop (0 : Fin (d + 2)) (GenLoop.const : GenLoop (Fin (d + 2)) X x) =
      Path.refl (GenLoop.const : BasedLoopSpace d x) := by
  apply Path.ext
  funext t
  apply GenLoop.ext
  intro u
  rfl

theorem cubeHomologyClass_const (d : ℕ) {x : X} :
    cubeHomologyClass d (GenLoop.const : GenLoop (Fin (d + 2)) X x) = 0 := by
  rw [cubeHomologyClass, toLoop_const, pathCubeClass_refl]

theorem toLoop_transAt (d : ℕ) {x : X} (p q : GenLoop (Fin (d + 2)) X x) :
    GenLoop.toLoop (0 : Fin (d + 2)) (GenLoop.transAt (0 : Fin (d + 2)) p q) =
      (GenLoop.toLoop (0 : Fin (d + 2)) p).trans (GenLoop.toLoop (0 : Fin (d + 2)) q) := by
  have h := congrArg (GenLoop.toLoop (0 : Fin (d + 2)))
    (GenLoop.fromLoop_trans_toLoop (i := (0 : Fin (d + 2))) (p := p) (q := q))
  rw [GenLoop.to_from] at h
  exact h.symm

theorem cubeHomologyClass_transAt (d : ℕ) {x : X} (p q : GenLoop (Fin (d + 2)) X x) :
    cubeHomologyClass d (GenLoop.transAt (0 : Fin (d + 2)) p q) =
      cubeHomologyClass d p + cubeHomologyClass d q := by
  simp only [cubeHomologyClass, toLoop_transAt, pathCubeClass_trans]

def hurewiczFunction (d : ℕ) (x : X) :
    HomotopyGroup.Pi (d + 2) X x → SingularMayerVietoris.SingularHomology X (d + 2) :=
  Quotient.lift (cubeHomologyClass d) (fun _ _ h => cubeHomologyClass_homotopic d h)

def hurewiczHom (d : ℕ) (x : X) :
    HomotopyGroup.Pi (d + 2) X x →* Multiplicative (SingularMayerVietoris.SingularHomology X (d + 2)) where
  toFun a := Multiplicative.ofAdd (hurewiczFunction d x a)
  map_one' := congrArg Multiplicative.ofAdd (cubeHomologyClass_const d (x := x))
  map_mul' a b := by
    refine Quotient.inductionOn₂ a b fun p q => ?_
    refine (congrArg (fun c : HomotopyGroup.Pi (d + 2) X x =>
      Multiplicative.ofAdd (hurewiczFunction d x c))
      (HomotopyGroup.mul_spec (i := (0 : Fin (d + 2))) (p := p) (q := q))).trans ?_
    change Multiplicative.ofAdd (cubeHomologyClass d (GenLoop.transAt (0 : Fin (d + 2)) q p)) =
      Multiplicative.ofAdd (cubeHomologyClass d p + cubeHomologyClass d q)
    exact congrArg Multiplicative.ofAdd
      ((cubeHomologyClass_transAt d q p).trans (add_comm _ _))

end OrientedHurewicz
end Submission.Obl.hs304_first_nonzero_hurewicz
