/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.FirstHurewicz1
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology4
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.CoherentHomotopies
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SimplexStraightening

/-! # Second singular homology of a 2-connected space

The coherent homotopies in the accepted higher Hurewicz module move singular
triangles to the basepoint in three stages. The prism identity compares the
original cycle with its endpoint, whose total coefficient is zero.
-/

namespace Submission.Obl.Sphere__orientationFiberLowHomology

open scoped ContinuousMap unitInterval
open Mathoverflow1973 Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
open SecondHurewicz.SimplyConnected
noncomputable section

attribute [local instance] PeriodTorusHigherHomology.integerLinearMapModule
    PeriodTorusHigherHomology.integerTensorModule

-- The prism identity and augmentation lemmas below are adapted from
-- LeanPool.HopfProblem, Hurewicz/SecondHurewicz.lean.
private def intervalChain : FirstHurewicz.Chains (unitInterval) 1 :=
  FirstHurewicz.pathChain Path.id

private theorem intervalChain_boundary :
    FirstHurewicz.boundaryOne (unitInterval) intervalChain =
      FirstHurewicz.pointChain (1 : (unitInterval)) -
        FirstHurewicz.pointChain (0 : (unitInterval)) :=
  FirstHurewicz.boundaryOne_pathChain Path.id

private theorem
    crossPoint_left {A : Type} [TopologicalSpace A] (n : ℕ)
    (t : (unitInterval)) (c : FirstHurewicz.Chains A n) :
    PeriodTorusHigherHomology.crossProductZeroLeft (unitInterval) A n (FirstHurewicz.pointChain t)
        c =
      FirstHurewicz.inducedChain (PeriodTorusHigherHomology.crossInsertLeft t) n c := by
  rw [FirstHurewicz.pointChain, PeriodTorusHigherHomology.crossProductZeroLeft_simplex_left]
  rfl

private theorem
    inducedChain_timeSlice {A X : Type} [TopologicalSpace A]
    [TopologicalSpace X] (H : C((unitInterval) × A, X)) (t : (unitInterval)) (n : ℕ)
    (c : FirstHurewicz.Chains A n) :
    FirstHurewicz.inducedChain H n
        (FirstHurewicz.inducedChain (PeriodTorusHigherHomology.crossInsertLeft t) n c) =
      FirstHurewicz.inducedChain (timeSlice H t) n c := by
  change
    ((FirstHurewicz.inducedChain H n).comp
          (FirstHurewicz.inducedChain (PeriodTorusHigherHomology.crossInsertLeft t) n))
        c =
      _
  rw [← FirstHurewicz.inducedChain_comp]
  rfl

private def prismOperator {A X : Type} [TopologicalSpace A]
    [TopologicalSpace X] (n : ℕ) (H : C((unitInterval) × A, X)) :
    FirstHurewicz.Chains A n →ₗ[ℤ] FirstHurewicz.Chains X (n + 1) :=
  (FirstHurewicz.inducedChain H (n + 1)).comp
    (PeriodTorusHigherHomology.crossProductEdge (unitInterval) A n intervalChain)

@[simp]
private theorem prismOperator_apply {A X : Type} [TopologicalSpace A]
    [TopologicalSpace X] (n : ℕ) (H : C((unitInterval) × A, X)) (c : FirstHurewicz.Chains A n) :
    prismOperator n H c =
      FirstHurewicz.inducedChain H (n + 1)
        (PeriodTorusHigherHomology.crossProductEdge (unitInterval) A n
          intervalChain c) :=
  rfl

private theorem
    prismOperator_boundary {A X : Type} [TopologicalSpace A]
    [TopologicalSpace X] (n : ℕ) (H : C((unitInterval) × A, X))
    (c : FirstHurewicz.Chains A (n + 1)) :
    ((FirstHurewicz.singularComplex X).d (n + 2) (n + 1)).hom (prismOperator (n + 1) H c) =
      FirstHurewicz.inducedChain (timeSlice H 1) (n + 1) c -
          FirstHurewicz.inducedChain (timeSlice H 0) (n + 1) c -
        prismOperator n H (((FirstHurewicz.singularComplex A).d (n + 1) n).hom c) := by
  rw [prismOperator_apply, ← FirstHurewicz.inducedChain_boundary,
    PeriodTorusHigherHomology.crossProductEdge_boundary n]
  change
    FirstHurewicz.inducedChain H (n + 1)
        (PeriodTorusHigherHomology.crossProductZeroLeft (unitInterval) A (n + 1)
            (FirstHurewicz.boundaryOne (unitInterval) intervalChain) c -
          PeriodTorusHigherHomology.crossProductEdge (unitInterval) A n
            intervalChain
            (((FirstHurewicz.singularComplex A).d (n + 1) n).hom c)) =
      _
  simp only [intervalChain_boundary, map_sub, LinearMap.sub_apply, crossPoint_left,
    inducedChain_timeSlice, prismOperator_apply]

private theorem
    prismOperator_domain {A B X : Type} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] (n : ℕ) (f : C(A, B)) (H : C((unitInterval) × B, X))
    (c : FirstHurewicz.Chains A n) :
    prismOperator n (H.comp ((ContinuousMap.id (unitInterval)).prodMap f)) c =
      prismOperator n H (FirstHurewicz.inducedChain f n c) := by
  have h :=
    PeriodTorusHigherHomology.crossProductEdge_natural (ContinuousMap.id (unitInterval)) f n
      intervalChain c
  rw [FirstHurewicz.inducedChain_id, LinearMap.id_apply] at h
  simp only [prismOperator_apply, FirstHurewicz.inducedChain_comp, LinearMap.comp_apply]
  exact congrArg (FirstHurewicz.inducedChain H (n + 1)) h

private def simplexPrism {X : Type} [TopologicalSpace X] (n : ℕ)
    (H : C((unitInterval) × FirstHurewicz.Simplex n, X)) : FirstHurewicz.Chains X (n + 1) :=
  prismOperator n H
    (FirstHurewicz.simplexChain (FirstHurewicz.Simplex n) n
      (ContinuousMap.id (FirstHurewicz.Simplex n)))

private theorem
    prismOperator_simplex {A X : Type} [TopologicalSpace A]
    [TopologicalSpace X] (n : ℕ) (H : C((unitInterval) × A, X))
    (smp : FirstHurewicz.SingularSimplex A n) :
    prismOperator n H (FirstHurewicz.simplexChain A n smp) =
      simplexPrism n (H.comp ((ContinuousMap.id (unitInterval)).prodMap smp)) := by
  have h :=
    prismOperator_domain n smp H
      (FirstHurewicz.simplexChain (FirstHurewicz.Simplex n) n
        (ContinuousMap.id (FirstHurewicz.Simplex n)))
  rw [FirstHurewicz.inducedChain_simplex, ContinuousMap.comp_id] at h
  exact h.symm

private theorem simplexPrism_boundary {X : Type} [TopologicalSpace X]
    (n : ℕ) (H : C((unitInterval) × FirstHurewicz.Simplex (n + 1), X)) :
    ((FirstHurewicz.singularComplex X).d (n + 2) (n + 1)).hom (simplexPrism (n + 1) H) =
      FirstHurewicz.simplexChain X (n + 1) (timeSlice H 1) -
          FirstHurewicz.simplexChain X (n + 1) (timeSlice H 0) -
        ∑ i : Fin (n + 2),
          (-1 : ℤ) ^ i.val •
            simplexPrism n
              (H.comp
                ((ContinuousMap.id (unitInterval)).prodMap (FirstHurewicz.simplexFace n i))) := by
  rw [simplexPrism, prismOperator_boundary, FirstHurewicz.inducedChain_simplex,
    FirstHurewicz.inducedChain_simplex, ContinuousMap.comp_id, ContinuousMap.comp_id]
  rw [FirstHurewicz.boundary_simplex, map_sum]
  simp only [map_zsmul, ContinuousMap.id_comp, prismOperator_simplex]

private def
    simplexEndpointOperator {X : Type} [TopologicalSpace X] (n : ℕ)
    (H : FirstHurewicz.SingularSimplex X n → C((unitInterval) × FirstHurewicz.Simplex n, X))
    (t : (unitInterval)) : FirstHurewicz.Chains X n →ₗ[ℤ] FirstHurewicz.Chains X n :=
  FirstHurewicz.chainLift X n fun smp => FirstHurewicz.simplexChain X n (timeSlice (H smp) t)

@[simp]
private theorem simplexEndpointOperator_simplex {X : Type}
    [TopologicalSpace X] (n : ℕ)
    (H : FirstHurewicz.SingularSimplex X n → C((unitInterval) × FirstHurewicz.Simplex n, X))
    (t : (unitInterval)) (smp : FirstHurewicz.SingularSimplex X n) :
    simplexEndpointOperator n H t (FirstHurewicz.simplexChain X n smp) =
      FirstHurewicz.simplexChain X n (timeSlice (H smp) t) :=
  FirstHurewicz.chainLift_simplex X n _ smp

private def
    simplexPrismOperator {X : Type} [TopologicalSpace X] (n : ℕ)
    (H : FirstHurewicz.SingularSimplex X n → C((unitInterval) × FirstHurewicz.Simplex n, X)) :
    FirstHurewicz.Chains X n →ₗ[ℤ] FirstHurewicz.Chains X (n + 1) :=
  FirstHurewicz.chainLift X n fun smp => simplexPrism n (H smp)

@[simp]
private theorem simplexPrismOperator_simplex {X : Type}
    [TopologicalSpace X] (n : ℕ)
    (H : FirstHurewicz.SingularSimplex X n → C((unitInterval) × FirstHurewicz.Simplex n, X))
    (smp : FirstHurewicz.SingularSimplex X n) :
    simplexPrismOperator n H (FirstHurewicz.simplexChain X n smp) = simplexPrism n (H smp) :=
  FirstHurewicz.chainLift_simplex X n _ smp

private theorem simplexPrismOperator_boundary {X : Type}
    [TopologicalSpace X] (n : ℕ)
    (H : FirstHurewicz.SingularSimplex X n → C((unitInterval) × FirstHurewicz.Simplex n, X))
    (H' :
      FirstHurewicz.SingularSimplex X (n + 1) →
        C((unitInterval) × FirstHurewicz.Simplex (n + 1), X))
    (h : FaceCompatibleHomotopies n H H') (c : FirstHurewicz.Chains X (n + 1)) :
    ((FirstHurewicz.singularComplex X).d (n + 2) (n + 1)).hom
        (simplexPrismOperator (n + 1) H' c) =
      simplexEndpointOperator (n + 1) H' 1 c - simplexEndpointOperator (n + 1) H' 0 c -
        simplexPrismOperator n H (((FirstHurewicz.singularComplex X).d (n + 1) n).hom c) := by
  have hc :
    (((FirstHurewicz.singularComplex X).d (n + 2) (n + 1)).hom).comp
        (simplexPrismOperator (n + 1) H') =
      simplexEndpointOperator (n + 1) H' 1 - simplexEndpointOperator (n + 1) H' 0 -
        (simplexPrismOperator n H).comp ((FirstHurewicz.singularComplex X).d (n + 1) n).hom := by
    apply FirstHurewicz.chainMap_ext X (n + 1)
    intro smp
    have hface := h smp
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, simplexPrismOperator_simplex,
      simplexPrism_boundary, simplexEndpointOperator_simplex, FirstHurewicz.boundary_simplex,
      map_sum, map_zsmul, hface]
  exact LinearMap.congr_fun hc c

private theorem simplexEndpointOperator_zero {X : Type}
    [TopologicalSpace X] (n : ℕ)
    (H : FirstHurewicz.SingularSimplex X n → C((unitInterval) × FirstHurewicz.Simplex n, X))
    (h₀ : ∀ smp, timeSlice (H smp) 0 = smp) : simplexEndpointOperator n H 0 = LinearMap.id := by
  apply FirstHurewicz.chainMap_ext X n
  intro smp
  rw [simplexEndpointOperator_simplex, h₀]
  rfl

private def
    chainAugmentation (X : Type) [TopologicalSpace X] (n : ℕ) :
    FirstHurewicz.Chains X n →ₗ[ℤ] ℤ :=
  FirstHurewicz.chainLift X n fun _ => 1

@[simp]
private theorem
    chainAugmentation_simplex (X : Type) [TopologicalSpace X]
    (n : ℕ) (smp : FirstHurewicz.SingularSimplex X n) :
    chainAugmentation X n (FirstHurewicz.simplexChain X n smp) = 1 :=
  FirstHurewicz.chainLift_simplex X n _ smp

private theorem chainAugmentation_boundaryTwo (X : Type)
    [TopologicalSpace X] (c : FirstHurewicz.Chains X 2) :
    chainAugmentation X 1 (FirstHurewicz.boundaryTwo X c) = chainAugmentation X 2 c := by
  have h : (chainAugmentation X 1).comp (FirstHurewicz.boundaryTwo X) = chainAugmentation X 2 := by
    apply FirstHurewicz.chainMap_ext X 2
    intro smp
    simp only [LinearMap.comp_apply, FirstHurewicz.boundaryTwo_simplex, map_add, map_sub,
      chainAugmentation_simplex, sub_self, zero_add]
  exact LinearMap.congr_fun h c

@[simp]
private theorem
    chainAugmentation_twoCycle (X : Type) [TopologicalSpace X]
    (c : SingularMayerVietoris.ModuleHomology.Cycle (FirstHurewicz.singularComplex X) 2) :
    chainAugmentation X 2 c.1 = 0 := by
  rw [← chainAugmentation_boundaryTwo]
  have hc :=
    SingularMayerVietoris.ModuleHomology.cycle_condition (FirstHurewicz.singularComplex X) 2 c
  change FirstHurewicz.boundaryTwo X c.1 = 0 at hc
  rw [hc, map_zero]

open FirstHurewicz ThirdHurewicz

private theorem contract_triangles (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) [Subsingleton (HomotopyGroup.Pi 2 X x)] :
    ∃ (H₁ : SingularSimplex X 1 → C(I × Simplex 1, X))
      (H₂ : SingularSimplex X 2 → C(I × Simplex 2, X)),
      FaceCompatibleHomotopies 1 H₁ H₂ ∧
      (∀ smp, timeSlice (H₂ smp) 0 = smp) ∧
      (∀ smp, timeSlice (H₂ smp) 1 = ContinuousMap.const _ x) := by
  let E := composeSimplexHomotopies (vertexStraighteningHomotopy x 1) (edgeStraighteningHomotopy x)
    (vertexStraighteningHomotopy_zero x 1) (edgeStraighteningHomotopy_zero x)
  have hE : ∀ smp s, E smp (0, s) = smp s := composeSimplexHomotopies_zero _ _ _ _
  have edgeFace : FaceCompatibleHomotopies 1 E (vertexEdgeTriangleHomotopy x) :=
    composeSimplexHomotopies_face _ _ _ _ _ _ _ _ (vertexStraighteningHomotopy_face x 1)
      (triangleEdgeStraighteningHomotopy_face x)
  refine ⟨composeSimplexHomotopies E (stationarySimplexHomotopy 1) hE (fun _ _ ↦ rfl),
    normalizationTriangleHomotopy x, ?_, ?_, ?_⟩
  · exact composeSimplexHomotopies_face _ _ _ _ _ _ _ _ edgeFace (triangleStraighteningHomotopy_face x)
  · intro smp
    exact ContinuousMap.ext (composeSimplexHomotopies_zero _ _ _ _ smp)
  · intro smp
    rw [normalizationTriangleHomotopy, timeSlice_composeSimplexHomotopies_one,
      vertexEdgeTriangleHomotopy, timeSlice_composeSimplexHomotopies_one]
    exact ContinuousMap.ext (triangleStraighteningHomotopy_one x _ (normalizedTriangle x smp).property)

public theorem subsingleton_homology_two (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) [Subsingleton (HomotopyGroup.Pi 2 X x)] : Subsingleton
      (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).homology 2) := by
  obtain ⟨H₁, H₂, hf, h₀, h₁⟩ := contract_triangles X x
  let v := simplexChain X 2 (ContinuousMap.const _ x)
  let m : ℤ →ₗ[ℤ] Chains X 2 := LinearMap.toSpanSingleton ℤ _ v
  have he : simplexEndpointOperator 2 H₂ 1 = m.comp (chainAugmentation X 2) := by
    apply chainMap_ext X 2
    intro smp
    simp only [simplexEndpointOperator_simplex, h₁, LinearMap.comp_apply,
      chainAugmentation_simplex, m, LinearMap.toSpanSingleton_apply]
    exact ((Chains X 2).isModule.one_smul v).symm
  let K := singularComplex X
  have zero (a : K.homology 2) : a = 0 := by
    obtain ⟨c, rfl⟩ := SingularMayerVietoris.ModuleHomology.cycleClass_surjective K 2 a
    rw [← map_zero (SingularMayerVietoris.ModuleHomology.cycleClass K 2)]
    apply (SingularMayerVietoris.ModuleHomology.cycleClass_eq_iff K 2 _ _).2
    refine ⟨-simplexPrismOperator 2 H₂ c.val, ?_⟩
    rw [map_neg, simplexPrismOperator_boundary 1 H₁ H₂ hf, he, LinearMap.comp_apply,
      chainAugmentation_twoCycle, map_zero, simplexEndpointOperator_zero 2 H₂ h₀,
      SingularMayerVietoris.ModuleHomology.cycle_condition K 2 c, map_zero, LinearMap.id_apply]
    simp
  exact ⟨fun a b ↦ (zero a).trans (zero b).symm⟩

end
end Submission.Obl.Sphere__orientationFiberLowHomology
