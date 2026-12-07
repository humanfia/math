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
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.FourChains
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.CubePermutations
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.CubicalFaces
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.CubicalBoundary
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.FiveChains

open Set Function Filter Manifold Topology Mathoverflow1973
open scoped BigOperators CategoryTheory ContinuousMap Pointwise

universe u v

noncomputable section
namespace Submission.Obl.Hurewicz__finiteFirstGroupThroughSix

-- Adapted from LeanPool.HopfProblem, Hurewicz/SixthHurewicz.lean.

private def SixthHurewicz.lowerSevenSimplexHomotopy {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] (smp : FirstHurewicz.SingularSimplex X 7) :
    C((unitInterval) × FirstHurewicz.Simplex 7, X) :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy
    (FifthHurewicz.normalizationFiveSimplexHomotopy x)
    (FifthHurewicz.normalizationSixSimplexHomotopy x)
    (FifthHurewicz.normalizationSixHomotopy_face x)
    (FifthHurewicz.normalizationSixSimplexHomotopy_zero x) smp

@[simp]
private theorem SixthHurewicz.lowerSevenSimplexHomotopy_zero {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] (smp : FirstHurewicz.SingularSimplex X 7)
    (s : FirstHurewicz.Simplex 7) : lowerSevenSimplexHomotopy x smp (0, s) = smp s :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy_zero _ _ _ _ smp s

private theorem SixthHurewicz.lowerSevenSimplexHomotopy_face {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] :
    SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies 6
      (FifthHurewicz.normalizationSixSimplexHomotopy x) (lowerSevenSimplexHomotopy x) :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy_face
    (FifthHurewicz.normalizationFiveSimplexHomotopy x)
    (FifthHurewicz.normalizationSixSimplexHomotopy x)
    (FifthHurewicz.normalizationSixHomotopy_face x)
    (FifthHurewicz.normalizationSixSimplexHomotopy_zero x)

private def SixthHurewicz.fiveSixSimplexHomotopy {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 5 X x)] (smp : FirstHurewicz.SingularSimplex X 6) :
    C((unitInterval) × FirstHurewicz.Simplex 6, X) :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy
    (SecondHurewicz.SimplyConnected.stationarySimplexHomotopy 4)
    (HigherHurewicz.simplexStraighteningHomotopy 5 x)
    (HigherHurewicz.simplexStraighteningHomotopy_face 4 x)
    (HigherHurewicz.simplexStraighteningHomotopy_zero 5 x) smp

@[simp]
private theorem SixthHurewicz.fiveSixSimplexHomotopy_zero {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 5 X x)] (smp : FirstHurewicz.SingularSimplex X 6)
    (s : FirstHurewicz.Simplex 6) : fiveSixSimplexHomotopy x smp (0, s) = smp s :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy_zero _ _ _ _ smp s

private theorem SixthHurewicz.fiveSixSimplexHomotopy_face {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 5 X x)] :
    SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies 5
      (HigherHurewicz.simplexStraighteningHomotopy 5 x) (fiveSixSimplexHomotopy x) :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy_face
    (SecondHurewicz.SimplyConnected.stationarySimplexHomotopy 4)
    (HigherHurewicz.simplexStraighteningHomotopy 5 x)
    (HigherHurewicz.simplexStraighteningHomotopy_face 4 x)
    (HigherHurewicz.simplexStraighteningHomotopy_zero 5 x)

private def SixthHurewicz.fiveSevenSimplexHomotopy {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 5 X x)] (smp : FirstHurewicz.SingularSimplex X 7) :
    C((unitInterval) × FirstHurewicz.Simplex 7, X) :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy
    (HigherHurewicz.simplexStraighteningHomotopy 5 x) (fiveSixSimplexHomotopy x)
    (fiveSixSimplexHomotopy_face x) (fiveSixSimplexHomotopy_zero x) smp

@[simp]
private theorem SixthHurewicz.fiveSevenSimplexHomotopy_zero {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 5 X x)] (smp : FirstHurewicz.SingularSimplex X 7)
    (s : FirstHurewicz.Simplex 7) : fiveSevenSimplexHomotopy x smp (0, s) = smp s :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy_zero _ _ _ _ smp s

private theorem SixthHurewicz.fiveSevenSimplexHomotopy_face {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 5 X x)] :
    SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies 6 (fiveSixSimplexHomotopy x)
      (fiveSevenSimplexHomotopy x) :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy_face
    (HigherHurewicz.simplexStraighteningHomotopy 5 x) (fiveSixSimplexHomotopy x)
    (fiveSixSimplexHomotopy_face x) (fiveSixSimplexHomotopy_zero x)

private def SixthHurewicz.normalizationFiveSimplexHomotopy {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] [Subsingleton (π_ 5 X x)] :
    FirstHurewicz.SingularSimplex X 5 → C((unitInterval) × FirstHurewicz.Simplex 5, X) :=
  ThirdHurewicz.composeSimplexHomotopies (FifthHurewicz.normalizationFiveSimplexHomotopy x)
    (HigherHurewicz.simplexStraighteningHomotopy 5 x)
    (FifthHurewicz.normalizationFiveSimplexHomotopy_zero x)
    (HigherHurewicz.simplexStraighteningHomotopy_zero 5 x)

private def SixthHurewicz.normalizationSixSimplexHomotopy {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] [Subsingleton (π_ 5 X x)] :
    FirstHurewicz.SingularSimplex X 6 → C((unitInterval) × FirstHurewicz.Simplex 6, X) :=
  ThirdHurewicz.composeSimplexHomotopies (FifthHurewicz.normalizationSixSimplexHomotopy x)
    (fiveSixSimplexHomotopy x) (FifthHurewicz.normalizationSixSimplexHomotopy_zero x)
    (fiveSixSimplexHomotopy_zero x)

private def SixthHurewicz.normalizationSevenSimplexHomotopy {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] [Subsingleton (π_ 5 X x)] :
    FirstHurewicz.SingularSimplex X 7 → C((unitInterval) × FirstHurewicz.Simplex 7, X) :=
  ThirdHurewicz.composeSimplexHomotopies (lowerSevenSimplexHomotopy x)
    (fiveSevenSimplexHomotopy x) (lowerSevenSimplexHomotopy_zero x)
    (fiveSevenSimplexHomotopy_zero x)

@[simp]
private theorem SixthHurewicz.normalizationSixSimplexHomotopy_zero {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] [Subsingleton (π_ 5 X x)] (smp : FirstHurewicz.SingularSimplex X 6)
    (s : FirstHurewicz.Simplex 6) : normalizationSixSimplexHomotopy x smp (0, s) = smp s :=
  ThirdHurewicz.composeSimplexHomotopies_zero _ _ _ _ smp s

private theorem SixthHurewicz.normalizationHomotopy_face {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] [Subsingleton (π_ 5 X x)] :
    SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies 5 (normalizationFiveSimplexHomotopy x)
      (normalizationSixSimplexHomotopy x) :=
  ThirdHurewicz.composeSimplexHomotopies_face (FifthHurewicz.normalizationFiveSimplexHomotopy x)
    (HigherHurewicz.simplexStraighteningHomotopy 5 x)
    (FifthHurewicz.normalizationSixSimplexHomotopy x) (fiveSixSimplexHomotopy x)
    (FifthHurewicz.normalizationFiveSimplexHomotopy_zero x)
    (HigherHurewicz.simplexStraighteningHomotopy_zero 5 x)
    (FifthHurewicz.normalizationSixSimplexHomotopy_zero x) (fiveSixSimplexHomotopy_zero x)
    (FifthHurewicz.normalizationSixHomotopy_face x) (fiveSixSimplexHomotopy_face x)

private theorem SixthHurewicz.normalizationSevenHomotopy_face {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] [Subsingleton (π_ 5 X x)] :
    SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies 6 (normalizationSixSimplexHomotopy x)
      (normalizationSevenSimplexHomotopy x) :=
  ThirdHurewicz.composeSimplexHomotopies_face (FifthHurewicz.normalizationSixSimplexHomotopy x)
    (fiveSixSimplexHomotopy x) (lowerSevenSimplexHomotopy x) (fiveSevenSimplexHomotopy x)
    (FifthHurewicz.normalizationSixSimplexHomotopy_zero x) (fiveSixSimplexHomotopy_zero x)
    (lowerSevenSimplexHomotopy_zero x) (fiveSevenSimplexHomotopy_zero x)
    (lowerSevenSimplexHomotopy_face x) (fiveSevenSimplexHomotopy_face x)

@[simp]
private theorem SixthHurewicz.normalizationFiveSimplexHomotopy_const {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] [Subsingleton (π_ 5 X x)] :
    normalizationFiveSimplexHomotopy x (ContinuousMap.const (FirstHurewicz.Simplex 5) x) =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex 5) x :=
  ThirdHurewicz.composeSimplexHomotopies_const (FifthHurewicz.normalizationFiveSimplexHomotopy x)
    (HigherHurewicz.simplexStraighteningHomotopy 5 x)
    (FifthHurewicz.normalizationFiveSimplexHomotopy_zero x)
    (HigherHurewicz.simplexStraighteningHomotopy_zero 5 x) x
    (FifthHurewicz.normalizationFiveSimplexHomotopy_const x)
    (HigherHurewicz.simplexStraighteningHomotopy_const 5 x)

@[simp]
private theorem
    SixthHurewicz.normalizationFiveSimplexHomotopy_endpoint {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] [Subsingleton (π_ 5 X x)]
    (smp : FirstHurewicz.SingularSimplex X 5) :
    SecondHurewicz.SimplyConnected.timeSlice (normalizationFiveSimplexHomotopy x smp) 1 =
      ContinuousMap.const (FirstHurewicz.Simplex 5) x := by
  rw [normalizationFiveSimplexHomotopy, ThirdHurewicz.timeSlice_composeSimplexHomotopies_one,
    FifthHurewicz.normalizationFiveSimplexHomotopy_endpoint]
  ext s
  exact
    HigherHurewicz.simplexStraighteningHomotopy_one 5 x
      (FifthHurewicz.normalizedFiveSimplex x smp).val
      (FifthHurewicz.normalizedFiveSimplex x smp).property s

private abbrev SixthHurewicz.sixSimplexBoundary : Set (FirstHurewicz.Simplex 6) :=
  SecondHurewicz.SimplyConnected.simplexBoundary 6

private abbrev SixthHurewicz.BasedSixSimplex {X : Type*} [TopologicalSpace X] (x : X) :=
  HigherHurewicz.SimplexGeometry.BasedSimplex 6 x

private abbrev SixthHurewicz.basedSixSimplexClass {X : Type*} [TopologicalSpace X] {x : X}
    (τ : BasedSixSimplex x) : Additive (π_ 6 X x) :=
  HigherHurewicz.SimplexGeometry.basedSimplexClass τ

private def
    SixthHurewicz.normalizedSixSimplex {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)] [Subsingleton (π_ 4 X x)]
    [Subsingleton (π_ 5 X x)] (smp : FirstHurewicz.SingularSimplex X 6) : BasedSixSimplex x :=
  ⟨SecondHurewicz.SimplyConnected.timeSlice (normalizationSixSimplexHomotopy x smp) 1,
    HigherHurewicz.simplexEndpoint_boundary (normalizationFiveSimplexHomotopy x)
      (normalizationSixSimplexHomotopy x) (normalizationHomotopy_face x) x
      (normalizationFiveSimplexHomotopy_endpoint x) smp⟩

private def SixthHurewicz.normalizedSevenSimplexMap {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] [Subsingleton (π_ 5 X x)]
    (smp : FirstHurewicz.SingularSimplex X 7) : FirstHurewicz.SingularSimplex X 7 :=
  SecondHurewicz.SimplyConnected.timeSlice (normalizationSevenSimplexHomotopy x smp) 1

private theorem SixthHurewicz.normalizedSevenSimplexMap_face {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] [Subsingleton (π_ 5 X x)] (smp : FirstHurewicz.SingularSimplex X 7)
    (i : Fin 8) :
    (normalizedSevenSimplexMap x smp).comp (FirstHurewicz.simplexFace 6 i) =
      (normalizedSixSimplex x (smp.comp (FirstHurewicz.simplexFace 6 i))).val :=
  SecondHurewicz.SimplyConnected.timeSlice_face (normalizationSevenHomotopy_face x) smp i 1

private theorem
    SixthHurewicz.normalizedSevenSimplexMap_face_boundary {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] [Subsingleton (π_ 5 X x)] (smp : FirstHurewicz.SingularSimplex X 7)
    (i : Fin 8) (s : FirstHurewicz.Simplex 6) (hs : s ∈ sixSimplexBoundary) :
    normalizedSevenSimplexMap x smp (FirstHurewicz.simplexFace 6 i s) = x := by
  have hf :=
    congrArg (fun f : C(FirstHurewicz.Simplex 6, X) => f s)
      (normalizedSevenSimplexMap_face x smp i)
  exact
    hf.trans ((normalizedSixSimplex x (smp.comp (FirstHurewicz.simplexFace 6 i))).property s hs)

private def
    SixthHurewicz.sixSimplexClassOperator {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)] [Subsingleton (π_ 4 X x)]
    [Subsingleton (π_ 5 X x)] : FirstHurewicz.Chains X 6 →ₗ[ℤ] Additive (π_ 6 X x) :=
  FirstHurewicz.chainLift X 6 fun smp => basedSixSimplexClass (normalizedSixSimplex x smp)

@[simp]
private theorem SixthHurewicz.sixSimplexClassOperator_simplex {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] [Subsingleton (π_ 5 X x)]
    (smp : FirstHurewicz.SingularSimplex X 6) :
    sixSimplexClassOperator x (FirstHurewicz.simplexChain X 6 smp) =
      basedSixSimplexClass (normalizedSixSimplex x smp) :=
  FirstHurewicz.chainLift_simplex X 6 _ smp

private abbrev SixthHurewicz.BasedSevenSimplex {X : Type*} [TopologicalSpace X] (x : X) :=
  HigherHurewicz.SimplexGeometry.BasedSimplexBoundary 7 x

private abbrev SixthHurewicz.basedSevenSimplexFace {X : Type*} [TopologicalSpace X] {x : X}
    (τ : BasedSevenSimplex x) (i : Fin 8) : BasedSixSimplex x :=
  HigherHurewicz.SimplexGeometry.basedSimplexBoundaryFace τ i

private def SixthHurewicz.BasedSevenSimplex.ofFaces {X : Type*} [TopologicalSpace X] {x : X}
    (τ : C(FirstHurewicz.Simplex 7, X))
    (h :
      ∀ i : Fin 8,
        ∀ s ∈ SixthHurewicz.sixSimplexBoundary, (τ.comp (FirstHurewicz.simplexFace 6 i)) s = x) :
    SixthHurewicz.BasedSevenSimplex x :=
  HigherHurewicz.SimplexGeometry.BasedSimplexBoundary.ofFaces τ h

private theorem
    SixthHurewicz.basedSevenSimplex_signed_relation {X : Type*} [TopologicalSpace X] {x : X}
    (τ : BasedSevenSimplex x) :
    (∑ i : Fin 8, (-1 : ℤ) ^ i.val • basedSixSimplexClass (basedSevenSimplexFace τ i)) = 0 :=
  HigherHurewicz.SimplexGeometry.basedSimplexBoundary_signed_relation (n := 4) τ

private def
    SixthHurewicz.normalizedSevenSimplex {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)] [Subsingleton (π_ 4 X x)]
    [Subsingleton (π_ 5 X x)] (smp : FirstHurewicz.SingularSimplex X 7) : BasedSevenSimplex x :=
  BasedSevenSimplex.ofFaces (normalizedSevenSimplexMap x smp)
    (normalizedSevenSimplexMap_face_boundary x smp)

@[simp]
private theorem SixthHurewicz.normalizedSevenSimplex_face {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] [Subsingleton (π_ 5 X x)] (smp : FirstHurewicz.SingularSimplex X 7)
    (i : Fin 8) :
    basedSevenSimplexFace (normalizedSevenSimplex x smp) i =
      normalizedSixSimplex x (smp.comp (FirstHurewicz.simplexFace 6 i)) := by
  apply Subtype.ext
  exact normalizedSevenSimplexMap_face x smp i

private theorem SixthHurewicz.normalizedSixSimplex_boundary_relation {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] [Subsingleton (π_ 5 X x)]
    (smp : FirstHurewicz.SingularSimplex X 7) :
    ∑ i : Fin 8,
        (-1 : ℤ) ^ i.val •
          basedSixSimplexClass
            (normalizedSixSimplex x (smp.comp (FirstHurewicz.simplexFace 6 i))) =
      0 := by
  simpa only [normalizedSevenSimplex_face] using
    basedSevenSimplex_signed_relation (normalizedSevenSimplex x smp)

private theorem SixthHurewicz.sixSimplexClassOperator_boundary {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] [Subsingleton (π_ 5 X x)] (b : FirstHurewicz.Chains X 7) :
    sixSimplexClassOperator x (((FirstHurewicz.singularComplex X).d 7 6).hom b) = 0 := by
  have h : (sixSimplexClassOperator x).comp ((FirstHurewicz.singularComplex X).d 7 6).hom = 0 := by
    apply FirstHurewicz.chainMap_ext X 7
    intro smp
    simp only [LinearMap.comp_apply, FirstHurewicz.boundary_simplex, map_sum, map_zsmul,
      sixSimplexClassOperator_simplex, LinearMap.zero_apply]
    exact normalizedSixSimplex_boundary_relation x smp
  exact LinearMap.congr_fun h b

end Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
end
