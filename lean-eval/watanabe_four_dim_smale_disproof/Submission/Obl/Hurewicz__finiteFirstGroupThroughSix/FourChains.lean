/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.FirstHurewicz1
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology4
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.Faces
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SimplexHomeomorphism
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.HomotopyExtension
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.CoherentHomotopies
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SimplexStraightening
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.FourNormalization
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SimplexCoordinates

open Set Function Filter Manifold Topology Mathoverflow1973
open scoped BigOperators CategoryTheory ContinuousMap Pointwise

universe u v

noncomputable section
namespace Submission.Obl.Hurewicz__finiteFirstGroupThroughSix

-- Adapted from LeanPool.HopfProblem, Hurewicz/HigherHurewicz1.lean.

private abbrev FourthHurewicz.fourSimplexBoundary : Set (FirstHurewicz.Simplex 4) :=
  SecondHurewicz.SimplyConnected.simplexBoundary 4

private abbrev FourthHurewicz.BasedFourSimplex {X : Type*} [TopologicalSpace X] (x : X) :=
  HigherHurewicz.SimplexGeometry.BasedSimplex 4 x

private abbrev FourthHurewicz.basedFourSimplexClass {X : Type*} [TopologicalSpace X] {x : X}
    (τ : BasedFourSimplex x) : Additive (π_ 4 X x) :=
  HigherHurewicz.SimplexGeometry.basedSimplexClass τ

private theorem HigherHurewicz.simplexEndpoint_face_constant {X : Type} [TopologicalSpace X] {n : ℕ}
    (H : FirstHurewicz.SingularSimplex X n → C((unitInterval) × FirstHurewicz.Simplex n, X))
    (H' :
      FirstHurewicz.SingularSimplex X (n + 1) →
        C((unitInterval) × FirstHurewicz.Simplex (n + 1), X))
    (hface : SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies n H H') (x : X)
    (hone :
      ∀ smp,
        SecondHurewicz.SimplyConnected.timeSlice (H smp) 1 =
          ContinuousMap.const (FirstHurewicz.Simplex n) x)
    (smp : FirstHurewicz.SingularSimplex X (n + 1)) (i : Fin (n + 2)) :
    (SecondHurewicz.SimplyConnected.timeSlice (H' smp) 1).comp (FirstHurewicz.simplexFace n i) =
      ContinuousMap.const (FirstHurewicz.Simplex n) x :=
  (SecondHurewicz.SimplyConnected.timeSlice_face hface smp i 1).trans (hone _)

private theorem HigherHurewicz.simplexEndpoint_boundary {X : Type} [TopologicalSpace X] {n : ℕ}
    (H : FirstHurewicz.SingularSimplex X n → C((unitInterval) × FirstHurewicz.Simplex n, X))
    (H' :
      FirstHurewicz.SingularSimplex X (n + 1) →
        C((unitInterval) × FirstHurewicz.Simplex (n + 1), X))
    (hface : SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies n H H') (x : X)
    (hone :
      ∀ smp,
        SecondHurewicz.SimplyConnected.timeSlice (H smp) 1 =
          ContinuousMap.const (FirstHurewicz.Simplex n) x)
    (smp : FirstHurewicz.SingularSimplex X (n + 1)) (s : FirstHurewicz.Simplex (n + 1))
    (hs : s ∈ SecondHurewicz.SimplyConnected.simplexBoundary (n + 1)) :
    SecondHurewicz.SimplyConnected.timeSlice (H' smp) 1 s = x := by
  obtain ⟨i, t, ht⟩ :=
    SecondHurewicz.SimplyConnected.simplexBoundary_exists_face n
      (⟨s, hs⟩ : SecondHurewicz.SimplyConnected.SimplexBoundary (n + 1))
  have he : FirstHurewicz.simplexFace n i t = s := congrArg Subtype.val ht
  rw [← he]
  exact
    congrArg (fun f : C(FirstHurewicz.Simplex n, X) => f t)
      (simplexEndpoint_face_constant H H' hface x hone smp i)

private def
    FourthHurewicz.normalizedFourSimplex {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    (smp : FirstHurewicz.SingularSimplex X 4) : BasedFourSimplex x :=
  ⟨SecondHurewicz.SimplyConnected.timeSlice (normalizationFourSimplexHomotopy x smp) 1,
    HigherHurewicz.simplexEndpoint_boundary (normalizationThreeSimplexHomotopy x)
      (normalizationFourSimplexHomotopy x) (normalizationHomotopy_face x) x
      (normalizationThreeSimplexHomotopy_endpoint x) smp⟩

private theorem
    FourthHurewicz.normalizationFourSimplexHomotopy_endpoint {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    (smp : FirstHurewicz.SingularSimplex X 4) :
    SecondHurewicz.SimplyConnected.timeSlice (normalizationFourSimplexHomotopy x smp) 1 =
      (normalizedFourSimplex x smp).val :=
  rfl

private def FourthHurewicz.normalizedFiveSimplexMap {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    (smp : FirstHurewicz.SingularSimplex X 5) : FirstHurewicz.SingularSimplex X 5 :=
  SecondHurewicz.SimplyConnected.timeSlice (normalizationFiveSimplexHomotopy x smp) 1

private theorem FourthHurewicz.normalizedFiveSimplexMap_face {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    (smp : FirstHurewicz.SingularSimplex X 5) (i : Fin 6) :
    (normalizedFiveSimplexMap x smp).comp (FirstHurewicz.simplexFace 4 i) =
      (normalizedFourSimplex x (smp.comp (FirstHurewicz.simplexFace 4 i))).val :=
  SecondHurewicz.SimplyConnected.timeSlice_face (normalizationFiveHomotopy_face x) smp i 1

private theorem
    FourthHurewicz.normalizedFiveSimplexMap_face_boundary {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    (smp : FirstHurewicz.SingularSimplex X 5) (i : Fin 6) (s : FirstHurewicz.Simplex 4)
    (hs : s ∈ fourSimplexBoundary) :
    normalizedFiveSimplexMap x smp (FirstHurewicz.simplexFace 4 i s) = x := by
  have hf :=
    congrArg (fun f : C(FirstHurewicz.Simplex 4, X) => f s)
      (normalizedFiveSimplexMap_face x smp i)
  exact
    hf.trans ((normalizedFourSimplex x (smp.comp (FirstHurewicz.simplexFace 4 i))).property s hs)

private def FourthHurewicz.fourSimplexClassOperator {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)] :
    FirstHurewicz.Chains X 4 →ₗ[ℤ] Additive (π_ 4 X x) :=
  FirstHurewicz.chainLift X 4 fun smp => basedFourSimplexClass (normalizedFourSimplex x smp)

@[simp]
private theorem FourthHurewicz.fourSimplexClassOperator_simplex {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    (smp : FirstHurewicz.SingularSimplex X 4) :
    fourSimplexClassOperator x (FirstHurewicz.simplexChain X 4 smp) =
      basedFourSimplexClass (normalizedFourSimplex x smp) :=
  FirstHurewicz.chainLift_simplex X 4 _ smp

private def HigherHurewicz.singularHomologyDesc {X : Type} [TopologicalSpace X] {M : Type*}
    [AddCommGroup M] [Module ℤ M] (n : ℕ) (F : FirstHurewicz.Chains X n →ₗ[ℤ] M)
    (hF :
      ∀ b : FirstHurewicz.Chains X (n + 1),
        F (((FirstHurewicz.singularComplex X).d (n + 1) n).hom b) = 0) :
    SingularMayerVietoris.SingularHomology X n →ₗ[ℤ] M :=
  PeriodTorusHigherHomology.homologyDesc (FirstHurewicz.singularComplex X) n
    (F.comp
      (SingularMayerVietoris.ModuleHomology.Cycle (FirstHurewicz.singularComplex X) n).subtype)
    (fun b => hF b)

@[simp]
private theorem
    HigherHurewicz.singularHomologyDesc_cycleClass {X : Type} [TopologicalSpace X] {M : Type*}
    [AddCommGroup M] [Module ℤ M] (n : ℕ) (F : FirstHurewicz.Chains X n →ₗ[ℤ] M)
    (hF :
      ∀ b : FirstHurewicz.Chains X (n + 1),
        F (((FirstHurewicz.singularComplex X).d (n + 1) n).hom b) = 0)
    (c : SingularMayerVietoris.ModuleHomology.Cycle (FirstHurewicz.singularComplex X) n) :
    singularHomologyDesc n F hF
        (SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X) n c) =
      F c.1 :=
  PeriodTorusHigherHomology.homologyDesc_cycleClass (FirstHurewicz.singularComplex X) n _ _ c

private def HigherHurewicz.constantSimplexChain {X : Type} [TopologicalSpace X] (n : ℕ) (x : X) :
    FirstHurewicz.Chains X n :=
  FirstHurewicz.simplexChain X n (ContinuousMap.const (FirstHurewicz.Simplex n) x)

private def HigherHurewicz.correctedSimplexChain {X : Type} [TopologicalSpace X] (n : ℕ) (x : X)
    (smp : FirstHurewicz.SingularSimplex X n) : FirstHurewicz.Chains X n :=
  FirstHurewicz.simplexChain X n smp - constantSimplexChain n x

private theorem
    HigherHurewicz.correctedSimplexChain_boundary {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : X) (smp : FirstHurewicz.SingularSimplex X (n + 1))
    (hfaces :
      ∀ i : Fin (n + 2),
        smp.comp (FirstHurewicz.simplexFace n i) =
          ContinuousMap.const (FirstHurewicz.Simplex n) x) :
    ((FirstHurewicz.singularComplex X).d (n + 1) n).hom (correctedSimplexChain (n + 1) x smp) =
      0 := by
  rw [correctedSimplexChain, map_sub, constantSimplexChain, FirstHurewicz.boundary_simplex,
    FirstHurewicz.boundary_simplex]
  simp only [hfaces, ContinuousMap.const_comp, sub_self]

private def HigherHurewicz.correctedSimplexCycle {X : Type} [TopologicalSpace X] (n : ℕ) (x : X)
    (smp : FirstHurewicz.SingularSimplex X (n + 1))
    (hfaces :
      ∀ i : Fin (n + 2),
        smp.comp (FirstHurewicz.simplexFace n i) =
          ContinuousMap.const (FirstHurewicz.Simplex n) x) :
    SingularMayerVietoris.ModuleHomology.Cycle (FirstHurewicz.singularComplex X) (n + 1) :=
  SingularMayerVietoris.ModuleHomology.mkCycle (FirstHurewicz.singularComplex X) (n + 1)
    (correctedSimplexChain (n + 1) x smp) (correctedSimplexChain_boundary n x smp hfaces)

@[simp]
private theorem
    HigherHurewicz.correctedSimplexCycle_val {X : Type} [TopologicalSpace X] (n : ℕ) (x : X)
    (smp : FirstHurewicz.SingularSimplex X (n + 1))
    (hfaces :
      ∀ i : Fin (n + 2),
        smp.comp (FirstHurewicz.simplexFace n i) =
          ContinuousMap.const (FirstHurewicz.Simplex n) x) :
    (correctedSimplexCycle n x smp hfaces).1 =
      FirstHurewicz.simplexChain X (n + 1) smp - constantSimplexChain (n + 1) x :=
  rfl

end Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
end
