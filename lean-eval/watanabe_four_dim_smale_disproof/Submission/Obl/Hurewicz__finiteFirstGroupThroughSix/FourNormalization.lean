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

open Set Function Filter Manifold Topology Mathoverflow1973
open scoped BigOperators CategoryTheory ContinuousMap Pointwise

universe u v

noncomputable section
namespace Submission.Obl.Hurewicz__finiteFirstGroupThroughSix

-- Adapted from LeanPool.HopfProblem, Hurewicz/HigherHurewicz1.lean.

@[simp]
private theorem FourthHurewicz.lowerThreeSimplexHomotopy_const {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] :
    ThirdHurewicz.normalizationThreeSimplexHomotopy x
        (ContinuousMap.const (FirstHurewicz.Simplex 3) x) =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex 3) x := by
  have hVE :
    ThirdHurewicz.vertexEdgeThreeSimplexHomotopy x
        (ContinuousMap.const (FirstHurewicz.Simplex 3) x) =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex 3) x :=
    ThirdHurewicz.composeSimplexHomotopies_const
      (SecondHurewicz.SimplyConnected.vertexStraighteningHomotopy x 3)
      (SecondHurewicz.SimplyConnected.tetrahedronEdgeStraighteningHomotopy x)
      (SecondHurewicz.SimplyConnected.vertexStraighteningHomotopy_zero x 3)
      (SecondHurewicz.SimplyConnected.tetrahedronEdgeStraighteningHomotopy_zero x) x
      (SecondHurewicz.SimplyConnected.vertexStraighteningHomotopy_const x 3)
      (ThirdHurewicz.edgeTetrahedronHomotopy_const x)
  exact
    ThirdHurewicz.composeSimplexHomotopies_const (ThirdHurewicz.vertexEdgeThreeSimplexHomotopy x)
      (ThirdHurewicz.triangleThreeSimplexHomotopy x)
      (ThirdHurewicz.vertexEdgeThreeSimplexHomotopy_zero x)
      (ThirdHurewicz.triangleThreeSimplexHomotopy_zero x) x hVE
      (ThirdHurewicz.triangleThreeSimplexHomotopy_const x)

private def FourthHurewicz.lowerFourSimplexHomotopy {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)]
    (smp : FirstHurewicz.SingularSimplex X 4) : C((unitInterval) × FirstHurewicz.Simplex 4, X) :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy
    (ThirdHurewicz.normalizationTriangleHomotopy x)
    (ThirdHurewicz.normalizationThreeSimplexHomotopy x)
    (ThirdHurewicz.normalizationHomotopy_face x)
    (ThirdHurewicz.normalizationThreeSimplexHomotopy_zero x) smp

@[simp]
private theorem FourthHurewicz.lowerFourSimplexHomotopy_zero {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)]
    (smp : FirstHurewicz.SingularSimplex X 4) (s : FirstHurewicz.Simplex 4) :
    lowerFourSimplexHomotopy x smp (0, s) = smp s :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy_zero _ _ _ _ smp s

private theorem FourthHurewicz.lowerFourSimplexHomotopy_face {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] :
    SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies 3
      (ThirdHurewicz.normalizationThreeSimplexHomotopy x) (lowerFourSimplexHomotopy x) :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy_face
    (ThirdHurewicz.normalizationTriangleHomotopy x)
    (ThirdHurewicz.normalizationThreeSimplexHomotopy x)
    (ThirdHurewicz.normalizationHomotopy_face x)
    (ThirdHurewicz.normalizationThreeSimplexHomotopy_zero x)

@[simp]
private theorem FourthHurewicz.lowerFourSimplexHomotopy_const {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] :
    lowerFourSimplexHomotopy x (ContinuousMap.const (FirstHurewicz.Simplex 4) x) =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex 4) x :=
  ThirdHurewicz.extendCoherentSimplexHomotopy_const
    (ThirdHurewicz.normalizationTriangleHomotopy x)
    (ThirdHurewicz.normalizationThreeSimplexHomotopy x)
    (ThirdHurewicz.normalizationHomotopy_face x)
    (ThirdHurewicz.normalizationThreeSimplexHomotopy_zero x) x (lowerThreeSimplexHomotopy_const x)

private def FourthHurewicz.lowerFiveSimplexHomotopy {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)]
    (smp : FirstHurewicz.SingularSimplex X 5) : C((unitInterval) × FirstHurewicz.Simplex 5, X) :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy
    (ThirdHurewicz.normalizationThreeSimplexHomotopy x) (lowerFourSimplexHomotopy x)
    (lowerFourSimplexHomotopy_face x) (lowerFourSimplexHomotopy_zero x) smp

@[simp]
private theorem FourthHurewicz.lowerFiveSimplexHomotopy_zero {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)]
    (smp : FirstHurewicz.SingularSimplex X 5) (s : FirstHurewicz.Simplex 5) :
    lowerFiveSimplexHomotopy x smp (0, s) = smp s :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy_zero _ _ _ _ smp s

private theorem FourthHurewicz.lowerFiveSimplexHomotopy_face {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] :
    SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies 4 (lowerFourSimplexHomotopy x)
      (lowerFiveSimplexHomotopy x) :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy_face
    (ThirdHurewicz.normalizationThreeSimplexHomotopy x) (lowerFourSimplexHomotopy x)
    (lowerFourSimplexHomotopy_face x) (lowerFourSimplexHomotopy_zero x)

@[simp]
private theorem FourthHurewicz.lowerFiveSimplexHomotopy_const {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] :
    lowerFiveSimplexHomotopy x (ContinuousMap.const (FirstHurewicz.Simplex 5) x) =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex 5) x :=
  ThirdHurewicz.extendCoherentSimplexHomotopy_const
    (ThirdHurewicz.normalizationThreeSimplexHomotopy x) (lowerFourSimplexHomotopy x)
    (lowerFourSimplexHomotopy_face x) (lowerFourSimplexHomotopy_zero x) x
    (lowerFourSimplexHomotopy_const x)

private def HigherHurewicz.nativeCubeNullHomotopy {n : ℕ} {X : Type*} [TopologicalSpace X] {x : X}
    [hπ : Subsingleton (π_ n X x)] (p : GenLoop (Fin n) X x) :
    p.val.HomotopyRel (ContinuousMap.const (Fin n → (unitInterval)) x) (Cube.boundary (Fin n)) :=
  Classical.choice
    (show GenLoop.Homotopic p GenLoop.const from
      Quotient.exact (@Subsingleton.elim (π_ n X x) hπ ⟦p⟧ ⟦GenLoop.const⟧))

private def
    HigherHurewicz.nativeCubeNullHomotopy_comp {n : ℕ} {X : Type*} [TopologicalSpace X] {x : X}
    {A : Type*} [TopologicalSpace A] [Subsingleton (π_ n X x)] (p : GenLoop (Fin n) X x)
    (r : C(A, Fin n → (unitInterval))) (S : Set A) (hr : Set.MapsTo r S (Cube.boundary (Fin n))) :
    (p.val.comp r).HomotopyRel (ContinuousMap.const A x) S
    where
  toFun z := nativeCubeNullHomotopy p (z.1, r z.2)
  continuous_toFun :=
    (nativeCubeNullHomotopy p).continuous.comp
      (continuous_fst.prodMk (r.continuous.comp continuous_snd))
  map_zero_left a := (nativeCubeNullHomotopy p).apply_zero (r a)
  map_one_left a := (nativeCubeNullHomotopy p).apply_one (r a)
  prop' t _ ha := (nativeCubeNullHomotopy p).eq_fst t (hr ha)

private def HigherHurewicz.basedSimplexNativeLoop {n : ℕ} {X : Type} [TopologicalSpace X] {x : X}
    (τ : BasedSimplex n x) : GenLoop (Fin n) X x :=
  ⟨τ.val.comp ⟨(simplexCubeHomeomorph n).symm, (simplexCubeHomeomorph n).symm.continuous⟩,
    fun u hu => τ.property _ ((simplexCubeHomeomorph_symm_boundary_iff n u).mpr hu)⟩

private theorem HigherHurewicz.basedSimplexNativeLoop_comp_homeomorph {n : ℕ} {X : Type}
    [TopologicalSpace X] {x : X} (τ : BasedSimplex n x) :
    (basedSimplexNativeLoop τ).val.comp
        ⟨simplexCubeHomeomorph n, (simplexCubeHomeomorph n).continuous⟩ =
      τ.val := by
  apply ContinuousMap.ext
  intro s
  change τ.val ((simplexCubeHomeomorph n).symm (simplexCubeHomeomorph n s)) = τ.val s
  rw [Homeomorph.symm_apply_apply]

private def
    HigherHurewicz.simplexNullHomotopyUnnormalized {n : ℕ} {X : Type} [TopologicalSpace X] {x : X}
    [Subsingleton (π_ n X x)] (τ : BasedSimplex n x) :
    τ.val.HomotopyRel (ContinuousMap.const (FirstHurewicz.Simplex n) x)
      (SecondHurewicz.SimplyConnected.simplexBoundary n) :=
  ContinuousMap.HomotopyRel.cast
    (nativeCubeNullHomotopy_comp (basedSimplexNativeLoop τ)
      ⟨simplexCubeHomeomorph n, (simplexCubeHomeomorph n).continuous⟩
      (SecondHurewicz.SimplyConnected.simplexBoundary n)
      (fun s hs => (simplexCubeHomeomorph_boundary_iff n s).mpr hs))
    (basedSimplexNativeLoop_comp_homeomorph τ) rfl

private def HigherHurewicz.simplexNullHomotopy {n : ℕ} {X : Type} [TopologicalSpace X] {x : X}
    [Subsingleton (π_ n X x)] (τ : BasedSimplex n x) :
    τ.val.HomotopyRel (ContinuousMap.const (FirstHurewicz.Simplex n) x)
      (SecondHurewicz.SimplyConnected.simplexBoundary n) := by
  classical
    exact
    if h : τ = constantBasedSimplex n x then
      ContinuousMap.HomotopyRel.cast
        (ContinuousMap.HomotopyRel.refl (ContinuousMap.const (FirstHurewicz.Simplex n) x)
          (SecondHurewicz.SimplyConnected.simplexBoundary n))
        (congrArg (fun υ : BasedSimplex n x => υ.val) h).symm rfl
    else simplexNullHomotopyUnnormalized τ

private theorem
    HigherHurewicz.simplexNullHomotopy_zero {n : ℕ} {X : Type} [TopologicalSpace X] {x : X}
    [Subsingleton (π_ n X x)] (τ : BasedSimplex n x) (s : FirstHurewicz.Simplex n) :
    simplexNullHomotopy τ (0, s) = τ.val s :=
  (simplexNullHomotopy τ).apply_zero s

private theorem
    HigherHurewicz.simplexNullHomotopy_one {n : ℕ} {X : Type} [TopologicalSpace X] {x : X}
    [Subsingleton (π_ n X x)] (τ : BasedSimplex n x) (s : FirstHurewicz.Simplex n) :
    simplexNullHomotopy τ (1, s) = x :=
  (simplexNullHomotopy τ).apply_one s

@[simp]
private theorem HigherHurewicz.simplexNullHomotopy_constant {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : X) [Subsingleton (π_ n X x)] :
    simplexNullHomotopy (constantBasedSimplex n x) =
      ContinuousMap.HomotopyRel.refl (ContinuousMap.const (FirstHurewicz.Simplex n) x)
        (SecondHurewicz.SimplyConnected.simplexBoundary n) := by
  classical
  unfold simplexNullHomotopy
  rw [dite_eq_left rfl]
  rfl

private theorem HigherHurewicz.simplexNullHomotopy_constant_toContinuousMap {X : Type}
    [TopologicalSpace X] (n : ℕ) (x : X) [Subsingleton (π_ n X x)] :
    (simplexNullHomotopy (constantBasedSimplex n x)).toContinuousMap =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex n) x := by
  rw [simplexNullHomotopy_constant]
  rfl

private def
    HigherHurewicz.simplexStraighteningHomotopy {X : Type} [TopologicalSpace X] (n : ℕ) (x : X)
    [Subsingleton (π_ n X x)] (smp : FirstHurewicz.SingularSimplex X n) :
    C((unitInterval) × FirstHurewicz.Simplex n, X) := by
  classical
    exact
    if h : ∀ s ∈ SecondHurewicz.SimplyConnected.simplexBoundary n, smp s = x then
      (simplexNullHomotopy (⟨smp, h⟩ : BasedSimplex n x)).toContinuousMap
    else SecondHurewicz.SimplyConnected.stationarySimplexHomotopy n smp

@[simp]
private theorem
    HigherHurewicz.simplexStraighteningHomotopy_zero {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : X) [Subsingleton (π_ n X x)] (smp : FirstHurewicz.SingularSimplex X n)
    (s : FirstHurewicz.Simplex n) : simplexStraighteningHomotopy n x smp (0, s) = smp s := by
  classical
  unfold simplexStraighteningHomotopy
  split
  · rename_i h
    exact simplexNullHomotopy_zero (⟨smp, h⟩ : BasedSimplex n x) s
  · rfl

private theorem
    HigherHurewicz.simplexStraighteningHomotopy_one {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : X) [Subsingleton (π_ n X x)] (smp : FirstHurewicz.SingularSimplex X n)
    (h : ∀ s ∈ SecondHurewicz.SimplyConnected.simplexBoundary n, smp s = x)
    (s : FirstHurewicz.Simplex n) : simplexStraighteningHomotopy n x smp (1, s) = x := by
  classical
  rw [simplexStraighteningHomotopy, dite_eq_left h]
  exact simplexNullHomotopy_one (⟨smp, h⟩ : BasedSimplex n x) s

private theorem HigherHurewicz.simplexStraighteningHomotopy_boundary {X : Type} [TopologicalSpace X]
    (n : ℕ) (x : X) [Subsingleton (π_ n X x)] (smp : FirstHurewicz.SingularSimplex X n)
    (r : (unitInterval)) (s : FirstHurewicz.Simplex n)
    (hs : s ∈ SecondHurewicz.SimplyConnected.simplexBoundary n) :
    simplexStraighteningHomotopy n x smp (r, s) = smp s := by
  classical
  unfold simplexStraighteningHomotopy
  split
  · rename_i h
    exact (simplexNullHomotopy (⟨smp, h⟩ : BasedSimplex n x)).eq_fst r hs
  · rfl

@[simp]
private theorem
    HigherHurewicz.simplexStraighteningHomotopy_const {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : X) [Subsingleton (π_ n X x)] :
    simplexStraighteningHomotopy n x (ContinuousMap.const (FirstHurewicz.Simplex n) x) =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex n) x := by
  classical
  have h :
    ∀ s ∈ SecondHurewicz.SimplyConnected.simplexBoundary n,
      (ContinuousMap.const (FirstHurewicz.Simplex n) x) s = x :=
    fun _ _ => rfl
  rw [simplexStraighteningHomotopy, dite_eq_left h]
  exact simplexNullHomotopy_constant_toContinuousMap n x

private theorem
    HigherHurewicz.simplexStraighteningHomotopy_face {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : X) [Subsingleton (π_ (n + 1) X x)] :
    SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies n
      (SecondHurewicz.SimplyConnected.stationarySimplexHomotopy n)
      (simplexStraighteningHomotopy (n + 1) x) := by
  intro smp i
  ext u
  change
    simplexStraighteningHomotopy (n + 1) x smp (u.1, FirstHurewicz.simplexFace n i u.2) =
      smp (FirstHurewicz.simplexFace n i u.2)
  exact
    simplexStraighteningHomotopy_boundary (n + 1) x smp u.1 _
      ⟨i, FirstHurewicz.simplexFace_apply_self n i u.2⟩

private def FourthHurewicz.threeFourSimplexHomotopy {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 3 X x)] (smp : FirstHurewicz.SingularSimplex X 4) :
    C((unitInterval) × FirstHurewicz.Simplex 4, X) :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy
    (SecondHurewicz.SimplyConnected.stationarySimplexHomotopy 2)
    (HigherHurewicz.simplexStraighteningHomotopy 3 x)
    (HigherHurewicz.simplexStraighteningHomotopy_face 2 x)
    (HigherHurewicz.simplexStraighteningHomotopy_zero 3 x) smp

@[simp]
private theorem FourthHurewicz.threeFourSimplexHomotopy_zero {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 3 X x)] (smp : FirstHurewicz.SingularSimplex X 4)
    (s : FirstHurewicz.Simplex 4) : threeFourSimplexHomotopy x smp (0, s) = smp s :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy_zero _ _ _ _ smp s

private theorem FourthHurewicz.threeFourSimplexHomotopy_face {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 3 X x)] :
    SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies 3
      (HigherHurewicz.simplexStraighteningHomotopy 3 x) (threeFourSimplexHomotopy x) :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy_face
    (SecondHurewicz.SimplyConnected.stationarySimplexHomotopy 2)
    (HigherHurewicz.simplexStraighteningHomotopy 3 x)
    (HigherHurewicz.simplexStraighteningHomotopy_face 2 x)
    (HigherHurewicz.simplexStraighteningHomotopy_zero 3 x)

@[simp]
private theorem
    FourthHurewicz.threeFourSimplexHomotopy_const {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 3 X x)] :
    threeFourSimplexHomotopy x (ContinuousMap.const (FirstHurewicz.Simplex 4) x) =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex 4) x :=
  ThirdHurewicz.extendCoherentSimplexHomotopy_const
    (SecondHurewicz.SimplyConnected.stationarySimplexHomotopy 2)
    (HigherHurewicz.simplexStraighteningHomotopy 3 x)
    (HigherHurewicz.simplexStraighteningHomotopy_face 2 x)
    (HigherHurewicz.simplexStraighteningHomotopy_zero 3 x) x
    (HigherHurewicz.simplexStraighteningHomotopy_const 3 x)

private def FourthHurewicz.threeFiveSimplexHomotopy {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 3 X x)] (smp : FirstHurewicz.SingularSimplex X 5) :
    C((unitInterval) × FirstHurewicz.Simplex 5, X) :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy
    (HigherHurewicz.simplexStraighteningHomotopy 3 x) (threeFourSimplexHomotopy x)
    (threeFourSimplexHomotopy_face x) (threeFourSimplexHomotopy_zero x) smp

@[simp]
private theorem FourthHurewicz.threeFiveSimplexHomotopy_zero {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 3 X x)] (smp : FirstHurewicz.SingularSimplex X 5)
    (s : FirstHurewicz.Simplex 5) : threeFiveSimplexHomotopy x smp (0, s) = smp s :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy_zero _ _ _ _ smp s

private theorem FourthHurewicz.threeFiveSimplexHomotopy_face {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 3 X x)] :
    SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies 4 (threeFourSimplexHomotopy x)
      (threeFiveSimplexHomotopy x) :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy_face
    (HigherHurewicz.simplexStraighteningHomotopy 3 x) (threeFourSimplexHomotopy x)
    (threeFourSimplexHomotopy_face x) (threeFourSimplexHomotopy_zero x)

@[simp]
private theorem
    FourthHurewicz.threeFiveSimplexHomotopy_const {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 3 X x)] :
    threeFiveSimplexHomotopy x (ContinuousMap.const (FirstHurewicz.Simplex 5) x) =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex 5) x :=
  ThirdHurewicz.extendCoherentSimplexHomotopy_const
    (HigherHurewicz.simplexStraighteningHomotopy 3 x) (threeFourSimplexHomotopy x)
    (threeFourSimplexHomotopy_face x) (threeFourSimplexHomotopy_zero x) x
    (threeFourSimplexHomotopy_const x)

private def FourthHurewicz.normalizationThreeSimplexHomotopy {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)] :
    FirstHurewicz.SingularSimplex X 3 → C((unitInterval) × FirstHurewicz.Simplex 3, X) :=
  ThirdHurewicz.composeSimplexHomotopies (ThirdHurewicz.normalizationThreeSimplexHomotopy x)
    (HigherHurewicz.simplexStraighteningHomotopy 3 x)
    (ThirdHurewicz.normalizationThreeSimplexHomotopy_zero x)
    (HigherHurewicz.simplexStraighteningHomotopy_zero 3 x)

private def FourthHurewicz.normalizationFourSimplexHomotopy {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)] :
    FirstHurewicz.SingularSimplex X 4 → C((unitInterval) × FirstHurewicz.Simplex 4, X) :=
  ThirdHurewicz.composeSimplexHomotopies (lowerFourSimplexHomotopy x) (threeFourSimplexHomotopy x)
    (lowerFourSimplexHomotopy_zero x) (threeFourSimplexHomotopy_zero x)

private def FourthHurewicz.normalizationFiveSimplexHomotopy {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)] :
    FirstHurewicz.SingularSimplex X 5 → C((unitInterval) × FirstHurewicz.Simplex 5, X) :=
  ThirdHurewicz.composeSimplexHomotopies (lowerFiveSimplexHomotopy x) (threeFiveSimplexHomotopy x)
    (lowerFiveSimplexHomotopy_zero x) (threeFiveSimplexHomotopy_zero x)

@[simp]
private theorem FourthHurewicz.normalizationFourSimplexHomotopy_zero {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    (smp : FirstHurewicz.SingularSimplex X 4) (s : FirstHurewicz.Simplex 4) :
    normalizationFourSimplexHomotopy x smp (0, s) = smp s :=
  ThirdHurewicz.composeSimplexHomotopies_zero _ _ _ _ smp s

@[simp]
private theorem FourthHurewicz.normalizationFiveSimplexHomotopy_zero {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    (smp : FirstHurewicz.SingularSimplex X 5) (s : FirstHurewicz.Simplex 5) :
    normalizationFiveSimplexHomotopy x smp (0, s) = smp s :=
  ThirdHurewicz.composeSimplexHomotopies_zero _ _ _ _ smp s

private theorem FourthHurewicz.normalizationHomotopy_face {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)] :
    SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies 3
      (normalizationThreeSimplexHomotopy x) (normalizationFourSimplexHomotopy x) :=
  ThirdHurewicz.composeSimplexHomotopies_face (ThirdHurewicz.normalizationThreeSimplexHomotopy x)
    (HigherHurewicz.simplexStraighteningHomotopy 3 x) (lowerFourSimplexHomotopy x)
    (threeFourSimplexHomotopy x) (ThirdHurewicz.normalizationThreeSimplexHomotopy_zero x)
    (HigherHurewicz.simplexStraighteningHomotopy_zero 3 x) (lowerFourSimplexHomotopy_zero x)
    (threeFourSimplexHomotopy_zero x) (lowerFourSimplexHomotopy_face x)
    (threeFourSimplexHomotopy_face x)

private theorem FourthHurewicz.normalizationFiveHomotopy_face {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)] :
    SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies 4 (normalizationFourSimplexHomotopy x)
      (normalizationFiveSimplexHomotopy x) :=
  ThirdHurewicz.composeSimplexHomotopies_face (lowerFourSimplexHomotopy x)
    (threeFourSimplexHomotopy x) (lowerFiveSimplexHomotopy x) (threeFiveSimplexHomotopy x)
    (lowerFourSimplexHomotopy_zero x) (threeFourSimplexHomotopy_zero x)
    (lowerFiveSimplexHomotopy_zero x) (threeFiveSimplexHomotopy_zero x)
    (lowerFiveSimplexHomotopy_face x) (threeFiveSimplexHomotopy_face x)

@[simp]
private theorem
    FourthHurewicz.normalizationThreeSimplexHomotopy_const {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)] :
    normalizationThreeSimplexHomotopy x (ContinuousMap.const (FirstHurewicz.Simplex 3) x) =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex 3) x :=
  ThirdHurewicz.composeSimplexHomotopies_const (ThirdHurewicz.normalizationThreeSimplexHomotopy x)
    (HigherHurewicz.simplexStraighteningHomotopy 3 x)
    (ThirdHurewicz.normalizationThreeSimplexHomotopy_zero x)
    (HigherHurewicz.simplexStraighteningHomotopy_zero 3 x) x (lowerThreeSimplexHomotopy_const x)
    (HigherHurewicz.simplexStraighteningHomotopy_const 3 x)

@[simp]
private theorem
    FourthHurewicz.normalizationFourSimplexHomotopy_const {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)] :
    normalizationFourSimplexHomotopy x (ContinuousMap.const (FirstHurewicz.Simplex 4) x) =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex 4) x :=
  ThirdHurewicz.composeSimplexHomotopies_const (lowerFourSimplexHomotopy x)
    (threeFourSimplexHomotopy x) (lowerFourSimplexHomotopy_zero x)
    (threeFourSimplexHomotopy_zero x) x (lowerFourSimplexHomotopy_const x)
    (threeFourSimplexHomotopy_const x)

@[simp]
private theorem
    FourthHurewicz.normalizationFiveSimplexHomotopy_const {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)] :
    normalizationFiveSimplexHomotopy x (ContinuousMap.const (FirstHurewicz.Simplex 5) x) =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex 5) x :=
  ThirdHurewicz.composeSimplexHomotopies_const (lowerFiveSimplexHomotopy x)
    (threeFiveSimplexHomotopy x) (lowerFiveSimplexHomotopy_zero x)
    (threeFiveSimplexHomotopy_zero x) x (lowerFiveSimplexHomotopy_const x)
    (threeFiveSimplexHomotopy_const x)

@[simp]
private theorem
    FourthHurewicz.normalizationThreeSimplexHomotopy_endpoint {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    (smp : FirstHurewicz.SingularSimplex X 3) :
    SecondHurewicz.SimplyConnected.timeSlice (normalizationThreeSimplexHomotopy x smp) 1 =
      ContinuousMap.const (FirstHurewicz.Simplex 3) x := by
  rw [normalizationThreeSimplexHomotopy, ThirdHurewicz.timeSlice_composeSimplexHomotopies_one,
    ThirdHurewicz.normalizationThreeSimplexHomotopy_endpoint]
  ext s
  exact
    HigherHurewicz.simplexStraighteningHomotopy_one 3 x
      (ThirdHurewicz.normalizedThreeSimplex x smp).val
      (ThirdHurewicz.normalizedThreeSimplex x smp).property s

end Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
end
