module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.Hurewicz.SecondHurewicz
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz1
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2
import all Submission.Obl.hs304_first_nonzero_hurewicz.Straightening

/-!
# Normalization and the inverse Hurewicz operator

The geometric constructions and the signed boundary and subdivision theorems
are imported from `LeanPool.HopfProblem.Hurewicz.HigherHurewicz1/2`.
We apply them to the arbitrary-dimensional coherent straightening constructed here.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Submission.Obl.hs304_first_nonzero_hurewicz

open Mathoverflow1973
open SecondHurewicz.SimplyConnected
open HigherHurewicz.SimplexGeometry
open scoped BigOperators

namespace Straightening

variable {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}

/-- The straightened singular simplex, with its whole boundary sent to the basepoint. -/
def normalizedSimplex (D : Straightening x (n + 1))
    (σ : FirstHurewicz.SingularSimplex X (n + 2)) : BasedSimplex (n + 2) x :=
  ⟨timeSlice (D.upper σ) 1, D.upper_boundary σ⟩

/-- In one more dimension all faces of the endpoint are based simplices. -/
def normalizedBoundary (D : Straightening x (n + 1))
    (σ : FirstHurewicz.SingularSimplex X (n + 3)) : BasedSimplexBoundary (n + 3) x :=
  BasedSimplexBoundary.ofFaces (timeSlice (D.extension σ) 1) (by
    intro i s hs
    have h := ContinuousMap.congr_fun (timeSlice_face D.extension_face σ i 1) s
    exact h.trans ((D.normalizedSimplex (σ.comp (FirstHurewicz.simplexFace (n + 2) i))).property s hs))

theorem normalizedBoundary_face (D : Straightening x (n + 1))
    (σ : FirstHurewicz.SingularSimplex X (n + 3)) (i : Fin (n + 4)) :
    basedSimplexBoundaryFace (D.normalizedBoundary σ) i =
      D.normalizedSimplex (σ.comp (FirstHurewicz.simplexFace (n + 2) i)) := by
  apply Subtype.ext
  exact timeSlice_face D.extension_face σ i 1

/-- The alternating sum of normalized face classes vanishes. -/
theorem normalizedSimplex_boundary_relation (D : Straightening x (n + 1))
    (σ : FirstHurewicz.SingularSimplex X (n + 3)) :
    (∑ i : Fin (n + 4), (-1 : ℤ) ^ i.val •
      basedSimplexClass (D.normalizedSimplex (σ.comp (FirstHurewicz.simplexFace (n + 2) i)))) = 0 := by
  simpa only [normalizedBoundary_face] using
    basedSimplexBoundary_signed_relation (D.normalizedBoundary σ)

/-- Extend normalized simplex homotopy classes linearly to all singular chains. -/
def simplexClassOperator (D : Straightening x (n + 1)) :
    FirstHurewicz.Chains X (n + 2) →ₗ[ℤ] Additive (HomotopyGroup.Pi (n + 2) X x) :=
  FirstHurewicz.chainLift X (n + 2) (fun σ => basedSimplexClass (D.normalizedSimplex σ))

theorem simplexClassOperator_simplex (D : Straightening x (n + 1))
    (σ : FirstHurewicz.SingularSimplex X (n + 2)) :
    D.simplexClassOperator (FirstHurewicz.simplexChain X (n + 2) σ) =
      basedSimplexClass (D.normalizedSimplex σ) :=
  FirstHurewicz.chainLift_simplex X (n + 2) _ σ

/-- The inverse operator annihilates every singular boundary. -/
theorem simplexClassOperator_boundary (D : Straightening x (n + 1))
    (b : FirstHurewicz.Chains X (n + 3)) :
    D.simplexClassOperator (((FirstHurewicz.singularComplex X).d (n + 3) (n + 2)).hom b) = 0 := by
  have h : D.simplexClassOperator.comp
      ((FirstHurewicz.singularComplex X).d (n + 3) (n + 2)).hom = 0 := by
    apply FirstHurewicz.chainMap_ext X (n + 3)
    intro σ
    simp only [LinearMap.comp_apply, FirstHurewicz.boundary_simplex, map_sum, map_zsmul,
      simplexClassOperator_simplex, LinearMap.zero_apply]
    exact D.normalizedSimplex_boundary_relation σ
  exact LinearMap.congr_fun h b

/-- Glue the simplex homotopies over all chambers of the cube. -/
def normalizedCube (D : Straightening x (n + 1))
    (p : GenLoop (Fin (n + 2)) X x) : GenLoop (Fin (n + 2)) X x :=
  HigherHurewicz.CubeGluing.coherentCubeEndpoint D.lower D.upper D.face D.lower_const p

theorem normalizedCube_cell (D : Straightening x (n + 1))
    (p : GenLoop (Fin (n + 2)) X x) (e : Equiv.Perm (Fin (n + 2))) :
    (D.normalizedCube p).val.comp (HigherHurewicz.CubeTriangulation.cubeSimplex e) =
      (D.normalizedSimplex (p.val.comp (HigherHurewicz.CubeTriangulation.cubeSimplex e))).val :=
  HigherHurewicz.CubeGluing.coherentCubeEndpoint_cell D.lower D.upper D.face D.lower_const p e

/-- Normalizing a cube preserves its relative homotopy class. -/
def normalizationCubeHomotopy (D : Straightening x (n + 1))
    (p : GenLoop (Fin (n + 2)) X x) :
    p.val.HomotopyRel (D.normalizedCube p).val (Cube.boundary (Fin (n + 2))) :=
  HigherHurewicz.CubeGluing.coherentCubeHomotopy D.lower D.upper D.face D.lower_const
    D.upper_zero p

theorem normalizedCube_internalBased (D : Straightening x (n + 1))
    (p : GenLoop (Fin (n + 2)) X x) :
    HigherHurewicz.NativeSubdivision.NativeCubeInternalBased (D.normalizedCube p) :=
  HigherHurewicz.coherentCubeEndpoint_internalBased D.lower D.upper D.face D.lower_const
    (fun σ => ContinuousMap.ext (D.lower_one σ)) p

theorem normalizedCube_simplex (D : Straightening x (n + 1))
    (p : GenLoop (Fin (n + 2)) X x) (e : Equiv.Perm (Fin (n + 2))) :
    HigherHurewicz.NativeSubdivision.nativeBasedCubeSimplex (D.normalizedCube p)
        (D.normalizedCube_internalBased p) e =
      D.normalizedSimplex (p.val.comp (HigherHurewicz.CubeTriangulation.cubeSimplex e)) := by
  apply Subtype.ext
  exact D.normalizedCube_cell p e

/-- The sum of the normalized simplex classes recovers the original cube class. -/
theorem normalizedSimplexClass_sum (D : Straightening x (n + 1))
    (p : GenLoop (Fin (n + 2)) X x) :
    (∑ e : Equiv.Perm (Fin (n + 2)), HigherHurewicz.CubeTriangulation.cubeOrientation e •
      basedSimplexClass
        (D.normalizedSimplex (p.val.comp (HigherHurewicz.CubeTriangulation.cubeSimplex e)))) =
      Additive.ofMul (⟦p⟧ : HomotopyGroup.Pi (n + 2) X x) := by
  have h := HigherHurewicz.NativeSubdivision.nativeCubeSubdivision_class (D.normalizedCube p)
    (D.normalizedCube_internalBased p)
  rw [show (⟦D.normalizedCube p⟧ : HomotopyGroup.Pi (n + 2) X x) = ⟦p⟧ from
    (Quotient.sound (show GenLoop.Homotopic p (D.normalizedCube p) from
      ⟨D.normalizationCubeHomotopy p⟩)).symm] at h
  simpa only [normalizedCube_simplex] using h.symm

/-- The linear inverse sends a triangulated cubical cycle back to its homotopy class. -/
theorem simplexClassOperator_cube_sum (D : Straightening x (n + 1))
    (p : GenLoop (Fin (n + 2)) X x) :
    D.simplexClassOperator
      (∑ e : Equiv.Perm (Fin (n + 2)), HigherHurewicz.CubeTriangulation.cubeOrientation e •
        FirstHurewicz.simplexChain X (n + 2)
          (p.val.comp (HigherHurewicz.CubeTriangulation.cubeSimplex e))) =
      Additive.ofMul (⟦p⟧ : HomotopyGroup.Pi (n + 2) X x) := by
  simp only [map_sum, map_zsmul, simplexClassOperator_simplex]
  exact D.normalizedSimplexClass_sum p

/-- The singular cycle assigned to a simplex after straightening. -/
def normalizedCycleOperator (D : Straightening x (n + 1)) :
    FirstHurewicz.Chains X (n + 2) →ₗ[ℤ]
      SingularMayerVietoris.ModuleHomology.Cycle (FirstHurewicz.singularComplex X) (n + 2) :=
  HigherHurewicz.normalizedCycleAssignment (n + 1) x D.normalizedSimplex

theorem normalizedCycleOperator_simplex (D : Straightening x (n + 1))
    (σ : FirstHurewicz.SingularSimplex X (n + 2)) :
    D.normalizedCycleOperator (FirstHurewicz.simplexChain X (n + 2) σ) =
      HigherHurewicz.correctedSimplexCycle (n + 1) x (D.normalizedSimplex σ).val
        (basedSimplex_face (D.normalizedSimplex σ)) :=
  HigherHurewicz.normalizedCycleAssignment_simplex (n + 1) x D.normalizedSimplex σ

/-- Normalization leaves the singular homology class of any cycle unchanged. -/
theorem normalizedCycleOperator_class (D : Straightening x (n + 1))
    (c : SingularMayerVietoris.ModuleHomology.Cycle (FirstHurewicz.singularComplex X) (n + 2)) :
    SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X) (n + 2)
        (D.normalizedCycleOperator c.val) =
      SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X) (n + 2) c := by
  apply HigherHurewicz.normalizedCycleAssignment_class (n + 1) x D.normalizedSimplex
    D.lower D.upper D.face _ (fun _ => rfl) c
  intro σ
  exact ContinuousMap.ext (D.upper_zero σ)

end Straightening

end Submission.Obl.hs304_first_nonzero_hurewicz
