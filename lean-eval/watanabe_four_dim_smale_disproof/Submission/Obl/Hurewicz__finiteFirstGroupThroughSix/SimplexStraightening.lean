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

open Set Function Filter Manifold Topology Mathoverflow1973
open scoped BigOperators CategoryTheory ContinuousMap Pointwise

universe u v

noncomputable section
namespace Submission.Obl.Hurewicz__finiteFirstGroupThroughSix

-- Adapted from LeanPool.HopfProblem, Hurewicz/ThirdHurewicz.lean.

@[simp]
private theorem ThirdHurewicz.edgeTriangleHomotopy_const {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) :
    SecondHurewicz.SimplyConnected.triangleEdgeStraighteningHomotopy x
        (ContinuousMap.const (FirstHurewicz.Simplex 2) x) =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex 2) x :=
  extendCoherentSimplexHomotopy_const (SecondHurewicz.SimplyConnected.stationarySimplexHomotopy 0)
    (SecondHurewicz.SimplyConnected.edgeStraighteningHomotopy x)
    (SecondHurewicz.SimplyConnected.edgeStraighteningHomotopy_face x)
    (SecondHurewicz.SimplyConnected.edgeStraighteningHomotopy_zero x) x
    (SecondHurewicz.SimplyConnected.edgeStraighteningHomotopy_const x)

@[simp]
private theorem ThirdHurewicz.edgeTetrahedronHomotopy_const {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) :
    SecondHurewicz.SimplyConnected.tetrahedronEdgeStraighteningHomotopy x
        (ContinuousMap.const (FirstHurewicz.Simplex 3) x) =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex 3) x :=
  extendCoherentSimplexHomotopy_const (SecondHurewicz.SimplyConnected.edgeStraighteningHomotopy x)
    (SecondHurewicz.SimplyConnected.triangleEdgeStraighteningHomotopy x)
    (SecondHurewicz.SimplyConnected.triangleEdgeStraighteningHomotopy_face x)
    (SecondHurewicz.SimplyConnected.triangleEdgeStraighteningHomotopy_zero x) x
    (edgeTriangleHomotopy_const x)

private theorem ThirdHurewicz.triangleReturn_first_mem (s : FirstHurewicz.Simplex 2) :
    s 1 + Max.max (s 2 - s 0) 0 ∈ unitInterval := by
  constructor
  · exact add_nonneg (SimplexSet.zero_le s 1) (le_max_right _ _)
  · have hm : Max.max (s 2 - s 0) 0 ≤ s 2 :=
      max_le (sub_le_self _ (SimplexSet.zero_le s 0)) (SimplexSet.zero_le s 2)
    have h0 := SimplexSet.zero_le s 0
    have hs := SimplexSet.sum_eq_one s
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs
    change s 0 + (s 1 + s 2) = 1 at hs
    linarith

private theorem ThirdHurewicz.triangleReturn_second_mem (s : FirstHurewicz.Simplex 2) :
    s 2 + Min.min (s 0) (s 2) ∈ unitInterval := by
  constructor
  · exact
      add_nonneg (SimplexSet.zero_le s 2)
        (le_min (SimplexSet.zero_le s 0) (SimplexSet.zero_le s 2))
  · have hm : Min.min (s 0) (s 2) ≤ s 0 := min_le_left _ _
    have h1 := SimplexSet.zero_le s 1
    have hs := SimplexSet.sum_eq_one s
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs
    change s 0 + (s 1 + s 2) = 1 at hs
    linarith

private def ThirdHurewicz.triangleCubicalReturn : C(FirstHurewicz.Simplex 2, Fin 2 → (unitInterval))
    where
  toFun
    s :=
    ![⟨s 1 + Max.max (s 2 - s 0) 0, triangleReturn_first_mem s⟩,
      ⟨s 2 + Min.min (s 0) (s 2), triangleReturn_second_mem s⟩]
  continuous_toFun := by
    have hc (j : Fin 3) : Continuous (fun s : FirstHurewicz.Simplex 2 => s j) :=
      (continuous_apply j).comp continuous_subtype_val
    apply continuous_pi
    intro i
    fin_cases i <;> apply Continuous.subtype_mk
    · change Continuous fun s : FirstHurewicz.Simplex 2 => s 1 + Max.max (s 2 - s 0) 0
      exact (hc 1).add (((hc 2).sub (hc 0)).max continuous_const)
    · change Continuous fun s : FirstHurewicz.Simplex 2 => s 2 + Min.min (s 0) (s 2)
      exact (hc 2).add ((hc 0).min (hc 2))

private theorem ThirdHurewicz.triangleCubicalReturn_face_zero (s : FirstHurewicz.Simplex 2)
    (hs : s 0 = 0) : triangleCubicalReturn s 0 = 1 := by
  apply Subtype.ext
  change s 1 + Max.max (s 2 - s 0) 0 = 1
  rw [hs, sub_zero, max_eq_left (SimplexSet.zero_le s 2)]
  have hsum := SimplexSet.sum_eq_one s
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
  change s 0 + (s 1 + s 2) = 1 at hsum
  simpa only [hs, zero_add] using hsum

private theorem ThirdHurewicz.triangleCubicalReturn_face_two (s : FirstHurewicz.Simplex 2)
    (hs : s 2 = 0) : triangleCubicalReturn s 1 = 0 := by
  apply Subtype.ext
  change s 2 + Min.min (s 0) (s 2) = 0
  rw [hs, min_eq_right (SimplexSet.zero_le s 0), zero_add]

private theorem ThirdHurewicz.triangleCubicalReturn_face_one (s : FirstHurewicz.Simplex 2)
    (hs : s 1 = 0) : triangleCubicalReturn s 0 = 0 ∨ triangleCubicalReturn s 1 = 1 := by
  rcases le_total (s 2) (s 0) with h | h
  · left
    apply Subtype.ext
    change s 1 + Max.max (s 2 - s 0) 0 = 0
    rw [hs, max_eq_right (sub_nonpos.mpr h), zero_add]
  · right
    apply Subtype.ext
    change s 2 + Min.min (s 0) (s 2) = 1
    rw [min_eq_left h]
    have hsum := SimplexSet.sum_eq_one s
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
    change s 0 + (s 1 + s 2) = 1 at hsum
    linarith

private theorem ThirdHurewicz.triangleCubicalReturn_boundary (s : FirstHurewicz.Simplex 2)
    (hs : s ∈ SecondHurewicz.SimplyConnected.triangleBoundary) :
    triangleCubicalReturn s ∈ Cube.boundary (Fin 2) := by
  obtain ⟨i, hi⟩ := hs
  fin_cases i
  · exact ⟨0, Or.inr (triangleCubicalReturn_face_zero s hi)⟩
  · rcases triangleCubicalReturn_face_one s hi with h | h
    · exact ⟨0, Or.inl h⟩
    · exact ⟨1, Or.inr h⟩
  · exact ⟨1, Or.inl (triangleCubicalReturn_face_two s hi)⟩

private theorem ThirdHurewicz.triangleCubicalReturn_quotient_zero (s : FirstHurewicz.Simplex 2)
    (i : Fin 3) (hi : s i = 0) :
    SecondHurewicz.SimplyConnected.triangleCubeQuotient (triangleCubicalReturn s) i = 0 := by
  fin_cases i
  · change 1 - (triangleCubicalReturn s 0 : ℝ) = 0
    rw [triangleCubicalReturn_face_zero s hi]
    norm_num
  · change
      (triangleCubicalReturn s 0 : ℝ) -
          Min.min (triangleCubicalReturn s 0 : ℝ) (triangleCubicalReturn s 1 : ℝ) =
        0
    rcases triangleCubicalReturn_face_one s hi with h | h
    · rw [h]
      change 0 - Min.min 0 (triangleCubicalReturn s 1 : ℝ) = 0
      rw [min_eq_left (triangleCubicalReturn s 1).property.1, sub_self]
    · rw [h]
      change (triangleCubicalReturn s 0 : ℝ) - Min.min (triangleCubicalReturn s 0 : ℝ) 1 = 0
      rw [min_eq_left (triangleCubicalReturn s 0).property.2, sub_self]
  · change Min.min (triangleCubicalReturn s 0 : ℝ) (triangleCubicalReturn s 1 : ℝ) = 0
    rw [triangleCubicalReturn_face_two s hi]
    change Min.min (triangleCubicalReturn s 0 : ℝ) 0 = 0
    exact min_eq_right (triangleCubicalReturn s 0).property.1

private def ThirdHurewicz.triangleReturnComposition :
    C(FirstHurewicz.Simplex 2, FirstHurewicz.Simplex 2) :=
  SecondHurewicz.SimplyConnected.triangleCubeQuotient.comp triangleCubicalReturn

private def ThirdHurewicz.triangleReturnInterpolation :
    C((unitInterval) × FirstHurewicz.Simplex 2, FirstHurewicz.Simplex 2) :=
  SecondHurewicz.SimplyConnected.tetrahedronSimplexBlendMap
    (ContinuousMap.id (FirstHurewicz.Simplex 2)) triangleReturnComposition

@[simp]
private theorem ThirdHurewicz.triangleReturnInterpolation_zero (s : FirstHurewicz.Simplex 2) :
    triangleReturnInterpolation (0, s) = s :=
  SecondHurewicz.SimplyConnected.tetrahedronSimplexBlend_zero s (triangleReturnComposition s)

@[simp]
private theorem ThirdHurewicz.triangleReturnInterpolation_one (s : FirstHurewicz.Simplex 2) :
    triangleReturnInterpolation (1, s) = triangleReturnComposition s :=
  SecondHurewicz.SimplyConnected.tetrahedronSimplexBlend_one s (triangleReturnComposition s)

private theorem ThirdHurewicz.triangleReturnInterpolation_coordinate_zero (t : (unitInterval))
    (s : FirstHurewicz.Simplex 2) (i : Fin 3) (hi : s i = 0) :
    triangleReturnInterpolation (t, s) i = 0 :=
  SecondHurewicz.SimplyConnected.tetrahedronSimplexBlend_zero_coordinate t s
    (triangleReturnComposition s) i hi (triangleCubicalReturn_quotient_zero s i hi)

private theorem ThirdHurewicz.triangleReturnInterpolation_boundary (t : (unitInterval))
    (s : FirstHurewicz.Simplex 2) (hs : s ∈ SecondHurewicz.SimplyConnected.triangleBoundary) :
    triangleReturnInterpolation (t, s) ∈ SecondHurewicz.SimplyConnected.triangleBoundary := by
  obtain ⟨i, hi⟩ := hs
  exact ⟨i, triangleReturnInterpolation_coordinate_zero t s i hi⟩

private def ThirdHurewicz.triangleReturnHomotopy {X : Type} [TopologicalSpace X] {x : X}
    (τ : SecondHurewicz.SimplyConnected.BasedTriangle x) :
    τ.val.HomotopyRel
      ((SecondHurewicz.SimplyConnected.basedTriangleLoop τ).val.comp triangleCubicalReturn)
      SecondHurewicz.SimplyConnected.triangleBoundary
    where
  toFun z := τ.val (triangleReturnInterpolation z)
  continuous_toFun := τ.val.continuous.comp triangleReturnInterpolation.continuous
  map_zero_left s := congrArg τ.val (triangleReturnInterpolation_zero s)
  map_one_left s := congrArg τ.val (triangleReturnInterpolation_one s)
  prop' t s
    hs :=
    (τ.property _ (triangleReturnInterpolation_boundary t s hs)).trans (τ.property s hs).symm

private def ThirdHurewicz.nativeSquareNullHomotopy {X : Type*} [TopologicalSpace X] {x : X}
    [hπ : Subsingleton (π_ 2 X x)] (p : GenLoop (Fin 2) X x) :
    p.val.HomotopyRel (ContinuousMap.const (Fin 2 → (unitInterval)) x) (Cube.boundary (Fin 2)) :=
  Classical.choice
    (show GenLoop.Homotopic p GenLoop.const from
      Quotient.exact (@Subsingleton.elim (π_ 2 X x) hπ ⟦p⟧ ⟦GenLoop.const⟧))

private def ThirdHurewicz.nativeSquareNullHomotopy_comp {X : Type*} [TopologicalSpace X] {x : X}
    {A : Type*} [TopologicalSpace A] [Subsingleton (π_ 2 X x)] (p : GenLoop (Fin 2) X x)
    (r : C(A, Fin 2 → (unitInterval))) (S : Set A) (hr : Set.MapsTo r S (Cube.boundary (Fin 2))) :
    (p.val.comp r).HomotopyRel (ContinuousMap.const A x) S
    where
  toFun z := nativeSquareNullHomotopy p (z.1, r z.2)
  continuous_toFun :=
    (nativeSquareNullHomotopy p).continuous.comp
      (continuous_fst.prodMk (r.continuous.comp continuous_snd))
  map_zero_left a := (nativeSquareNullHomotopy p).apply_zero (r a)
  map_one_left a := (nativeSquareNullHomotopy p).apply_one (r a)
  prop' t _ ha := (nativeSquareNullHomotopy p).eq_fst t (hr ha)

private def ThirdHurewicz.triangleNullHomotopyUnnormalized {X : Type} [TopologicalSpace X] {x : X}
    [Subsingleton (π_ 2 X x)] (τ : SecondHurewicz.SimplyConnected.BasedTriangle x) :
    τ.val.HomotopyRel (ContinuousMap.const (FirstHurewicz.Simplex 2) x)
      SecondHurewicz.SimplyConnected.triangleBoundary :=
  ContinuousMap.HomotopyRel.trans (triangleReturnHomotopy τ)
    (nativeSquareNullHomotopy_comp (SecondHurewicz.SimplyConnected.basedTriangleLoop τ)
      triangleCubicalReturn SecondHurewicz.SimplyConnected.triangleBoundary
      (fun _ hs => triangleCubicalReturn_boundary _ hs))

private def ThirdHurewicz.triangleNullHomotopy {X : Type} [TopologicalSpace X] {x : X}
    [Subsingleton (π_ 2 X x)] (τ : SecondHurewicz.SimplyConnected.BasedTriangle x) :
    τ.val.HomotopyRel (ContinuousMap.const (FirstHurewicz.Simplex 2) x)
      SecondHurewicz.SimplyConnected.triangleBoundary := by
  classical
    exact
    if h : τ = SecondHurewicz.SimplyConnected.constantBasedTriangle x then
      ContinuousMap.HomotopyRel.cast
        (ContinuousMap.HomotopyRel.refl (ContinuousMap.const (FirstHurewicz.Simplex 2) x)
          SecondHurewicz.SimplyConnected.triangleBoundary)
        (congrArg (fun υ : SecondHurewicz.SimplyConnected.BasedTriangle x => υ.val) h).symm rfl
    else triangleNullHomotopyUnnormalized τ

private theorem ThirdHurewicz.triangleNullHomotopy_zero {X : Type} [TopologicalSpace X] {x : X}
    [Subsingleton (π_ 2 X x)] (τ : SecondHurewicz.SimplyConnected.BasedTriangle x)
    (s : FirstHurewicz.Simplex 2) : triangleNullHomotopy τ (0, s) = τ.val s :=
  (triangleNullHomotopy τ).apply_zero s

private theorem ThirdHurewicz.triangleNullHomotopy_one {X : Type} [TopologicalSpace X] {x : X}
    [Subsingleton (π_ 2 X x)] (τ : SecondHurewicz.SimplyConnected.BasedTriangle x)
    (s : FirstHurewicz.Simplex 2) : triangleNullHomotopy τ (1, s) = x :=
  (triangleNullHomotopy τ).apply_one s

@[simp]
private theorem ThirdHurewicz.triangleNullHomotopy_constant {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 2 X x)] :
    triangleNullHomotopy (SecondHurewicz.SimplyConnected.constantBasedTriangle x) =
      ContinuousMap.HomotopyRel.refl (ContinuousMap.const (FirstHurewicz.Simplex 2) x)
        SecondHurewicz.SimplyConnected.triangleBoundary := by
  classical
  unfold triangleNullHomotopy
  rw [dite_eq_left rfl]
  rfl

private theorem ThirdHurewicz.triangleNullHomotopy_constant_toContinuousMap {X : Type}
    [TopologicalSpace X] (x : X) [Subsingleton (π_ 2 X x)] :
    (triangleNullHomotopy
          (SecondHurewicz.SimplyConnected.constantBasedTriangle x)).toContinuousMap =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex 2) x := by
  rw [triangleNullHomotopy_constant]
  rfl

private def ThirdHurewicz.triangleStraighteningHomotopy {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 2 X x)] (smp : FirstHurewicz.SingularSimplex X 2) :
    C((unitInterval) × FirstHurewicz.Simplex 2, X) := by
  classical
    exact
    if h : ∀ s ∈ SecondHurewicz.SimplyConnected.triangleBoundary, smp s = x then
      (triangleNullHomotopy
          (⟨smp, h⟩ : SecondHurewicz.SimplyConnected.BasedTriangle x)).toContinuousMap
    else SecondHurewicz.SimplyConnected.stationarySimplexHomotopy 2 smp

@[simp]
private theorem
    ThirdHurewicz.triangleStraighteningHomotopy_zero {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 2 X x)] (smp : FirstHurewicz.SingularSimplex X 2)
    (s : FirstHurewicz.Simplex 2) : triangleStraighteningHomotopy x smp (0, s) = smp s := by
  classical
  unfold triangleStraighteningHomotopy
  split
  · rename_i h
    exact triangleNullHomotopy_zero (⟨smp, h⟩ : SecondHurewicz.SimplyConnected.BasedTriangle x) s
  · rfl

private theorem
    ThirdHurewicz.triangleStraighteningHomotopy_one {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 2 X x)] (smp : FirstHurewicz.SingularSimplex X 2)
    (h : ∀ s ∈ SecondHurewicz.SimplyConnected.triangleBoundary, smp s = x)
    (s : FirstHurewicz.Simplex 2) : triangleStraighteningHomotopy x smp (1, s) = x := by
  classical
  rw [triangleStraighteningHomotopy, dite_eq_left h]
  exact triangleNullHomotopy_one (⟨smp, h⟩ : SecondHurewicz.SimplyConnected.BasedTriangle x) s

private theorem ThirdHurewicz.triangleStraighteningHomotopy_boundary {X : Type} [TopologicalSpace X]
    (x : X) [Subsingleton (π_ 2 X x)] (smp : FirstHurewicz.SingularSimplex X 2)
    (r : (unitInterval)) (s : FirstHurewicz.Simplex 2)
    (hs : s ∈ SecondHurewicz.SimplyConnected.triangleBoundary) :
    triangleStraighteningHomotopy x smp (r, s) = smp s := by
  classical
  unfold triangleStraighteningHomotopy
  split
  · rename_i h
    exact
      (triangleNullHomotopy (⟨smp, h⟩ : SecondHurewicz.SimplyConnected.BasedTriangle x)).eq_fst r
        hs
  · rfl

@[simp]
private theorem
    ThirdHurewicz.triangleStraighteningHomotopy_const {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 2 X x)] :
    triangleStraighteningHomotopy x (ContinuousMap.const (FirstHurewicz.Simplex 2) x) =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex 2) x := by
  classical
  have h :
    ∀ s ∈ SecondHurewicz.SimplyConnected.triangleBoundary,
      (ContinuousMap.const (FirstHurewicz.Simplex 2) x) s = x :=
    fun _ _ => rfl
  rw [triangleStraighteningHomotopy, dite_eq_left h]
  exact triangleNullHomotopy_constant_toContinuousMap x

private theorem
    ThirdHurewicz.triangleStraighteningHomotopy_face {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 2 X x)] :
    SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies 1
      (SecondHurewicz.SimplyConnected.stationarySimplexHomotopy 1)
      (triangleStraighteningHomotopy x) := by
  intro smp i
  ext u
  change
    triangleStraighteningHomotopy x smp (u.1, FirstHurewicz.simplexFace 1 i u.2) =
      smp (FirstHurewicz.simplexFace 1 i u.2)
  exact
    triangleStraighteningHomotopy_boundary x smp u.1 _
      ⟨i, FirstHurewicz.simplexFace_apply_self 1 i u.2⟩

private def ThirdHurewicz.threeSimplexBoundary : Set (FirstHurewicz.Simplex 3) :=
  {s | ∃ i, s i = 0}

private def ThirdHurewicz.BasedThreeSimplex {X : Type} [TopologicalSpace X] (x : X) :=
  { τ : C(FirstHurewicz.Simplex 3, X) // ∀ s ∈ threeSimplexBoundary, τ s = x }

private def ThirdHurewicz.triangleThreeSimplexHomotopy {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 2 X x)] (smp : FirstHurewicz.SingularSimplex X 3) :
    C((unitInterval) × FirstHurewicz.Simplex 3, X) :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy
    (SecondHurewicz.SimplyConnected.stationarySimplexHomotopy 1) (triangleStraighteningHomotopy x)
    (triangleStraighteningHomotopy_face x) (triangleStraighteningHomotopy_zero x) smp

@[simp]
private theorem
    ThirdHurewicz.triangleThreeSimplexHomotopy_zero {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 2 X x)] (smp : FirstHurewicz.SingularSimplex X 3)
    (s : FirstHurewicz.Simplex 3) : triangleThreeSimplexHomotopy x smp (0, s) = smp s :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy_zero _ _ _ _ smp s

private theorem
    ThirdHurewicz.triangleThreeSimplexHomotopy_face {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 2 X x)] :
    SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies 2 (triangleStraighteningHomotopy x)
      (triangleThreeSimplexHomotopy x) :=
  SecondHurewicz.SimplyConnected.extendCoherentSimplexHomotopy_face
    (SecondHurewicz.SimplyConnected.stationarySimplexHomotopy 1) (triangleStraighteningHomotopy x)
    (triangleStraighteningHomotopy_face x) (triangleStraighteningHomotopy_zero x)

@[simp]
private theorem
    ThirdHurewicz.triangleThreeSimplexHomotopy_const {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 2 X x)] :
    triangleThreeSimplexHomotopy x (ContinuousMap.const (FirstHurewicz.Simplex 3) x) =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex 3) x :=
  extendCoherentSimplexHomotopy_const (SecondHurewicz.SimplyConnected.stationarySimplexHomotopy 1)
    (triangleStraighteningHomotopy x) (triangleStraighteningHomotopy_face x)
    (triangleStraighteningHomotopy_zero x) x (triangleStraighteningHomotopy_const x)

private theorem ThirdHurewicz.triangleThreeSimplexHomotopy_one_face {X : Type} [TopologicalSpace X]
    (x : X) [Subsingleton (π_ 2 X x)] (smp : FirstHurewicz.SingularSimplex X 3)
    (h :
      ∀ i : Fin 4,
        ∀ s ∈ SecondHurewicz.SimplyConnected.triangleBoundary,
          (smp.comp (FirstHurewicz.simplexFace 2 i)) s = x)
    (i : Fin 4) :
    (SecondHurewicz.SimplyConnected.timeSlice (triangleThreeSimplexHomotopy x smp) 1).comp
        (FirstHurewicz.simplexFace 2 i) =
      ContinuousMap.const (FirstHurewicz.Simplex 2) x := by
  rw [SecondHurewicz.SimplyConnected.timeSlice_face (triangleThreeSimplexHomotopy_face x)]
  ext s
  exact triangleStraighteningHomotopy_one x (smp.comp (FirstHurewicz.simplexFace 2 i)) (h i) s

private theorem
    ThirdHurewicz.triangleThreeSimplexHomotopy_one_boundary {X : Type} [TopologicalSpace X]
    (x : X) [Subsingleton (π_ 2 X x)] (smp : FirstHurewicz.SingularSimplex X 3)
    (h :
      ∀ i : Fin 4,
        ∀ s ∈ SecondHurewicz.SimplyConnected.triangleBoundary,
          (smp.comp (FirstHurewicz.simplexFace 2 i)) s = x)
    (s : FirstHurewicz.Simplex 3) (hs : s ∈ threeSimplexBoundary) :
    SecondHurewicz.SimplyConnected.timeSlice (triangleThreeSimplexHomotopy x smp) 1 s = x := by
  obtain ⟨i, t, ht⟩ :=
    SecondHurewicz.SimplyConnected.simplexBoundary_exists_face 2
      (⟨s, hs⟩ : SecondHurewicz.SimplyConnected.SimplexBoundary 3)
  have he : FirstHurewicz.simplexFace 2 i t = s := congrArg Subtype.val ht
  rw [← he]
  exact
    congrArg (fun f : C(FirstHurewicz.Simplex 2, X) => f t)
      (triangleThreeSimplexHomotopy_one_face x smp h i)

private def ThirdHurewicz.triangleStraightenedThreeSimplex {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 2 X x)] (smp : FirstHurewicz.SingularSimplex X 3)
    (h :
      ∀ i : Fin 4,
        ∀ s ∈ SecondHurewicz.SimplyConnected.triangleBoundary,
          (smp.comp (FirstHurewicz.simplexFace 2 i)) s = x) :
    BasedThreeSimplex x :=
  ⟨SecondHurewicz.SimplyConnected.timeSlice (triangleThreeSimplexHomotopy x smp) 1,
    triangleThreeSimplexHomotopy_one_boundary x smp h⟩

private def
    ThirdHurewicz.normalizedThreeSimplex {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) [Subsingleton (π_ 2 X x)] (smp : FirstHurewicz.SingularSimplex X 3) :
    BasedThreeSimplex x :=
  triangleStraightenedThreeSimplex x
    (SecondHurewicz.SimplyConnected.normalizedTetrahedronMap x smp)
    (SecondHurewicz.SimplyConnected.normalizedTetrahedronMap_face_boundary x smp)

-- Adapted from LeanPool.HopfProblem, Hurewicz/HigherHurewicz1.lean.

private def ThirdHurewicz.cylinderHomotopy {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (H : C((unitInterval) × A, X)) :
    ContinuousMap.Homotopy (SecondHurewicz.SimplyConnected.timeSlice H 0)
      (SecondHurewicz.SimplyConnected.timeSlice H 1)
    where
  toContinuousMap := H
  map_zero_left _ := rfl
  map_one_left _ := rfl

private theorem ThirdHurewicz.homotopyTrans_compContinuousMap {A B X : Type} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] {f₀ f₁ f₂ : C(A, X)} (F : f₀.Homotopy f₁)
    (G : f₁.Homotopy f₂) (f : C(B, A)) :
    (F.trans G).toContinuousMap.comp ((ContinuousMap.id (unitInterval)).prodMap f) =
      ((F.compContinuousMap f).trans (G.compContinuousMap f)).toContinuousMap := by
  ext z
  change (F.trans G) (z.1, f z.2) = ((F.compContinuousMap f).trans (G.compContinuousMap f)) z
  simp only [ContinuousMap.Homotopy.trans_apply]
  split_ifs <;> rfl

private theorem
    ThirdHurewicz.homotopyTrans_const {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    {f₀ f₁ f₂ : C(A, X)} (F : f₀.Homotopy f₁) (G : f₁.Homotopy f₂) (x : X)
    (hF : F.toContinuousMap = ContinuousMap.const ((unitInterval) × A) x)
    (hG : G.toContinuousMap = ContinuousMap.const ((unitInterval) × A) x) :
    (F.trans G).toContinuousMap = ContinuousMap.const ((unitInterval) × A) x := by
  ext z
  change (F.trans G) z = x
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact ContinuousMap.congr_fun hF _
  · exact ContinuousMap.congr_fun hG _

private theorem
    ThirdHurewicz.homotopyTrans_congr {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    {f₀ f₁ f₂ g₀ g₁ g₂ : C(A, X)} (F : f₀.Homotopy f₁) (G : f₁.Homotopy f₂) (F' : g₀.Homotopy g₁)
    (G' : g₁.Homotopy g₂) (hF : F.toContinuousMap = F'.toContinuousMap)
    (hG : G.toContinuousMap = G'.toContinuousMap) :
    (F.trans G).toContinuousMap = (F'.trans G').toContinuousMap := by
  ext z
  change (F.trans G) z = (F'.trans G') z
  simp only [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact ContinuousMap.congr_fun hF _
  · exact ContinuousMap.congr_fun hG _

private def ThirdHurewicz.simplexFamilyHomotopy {X : Type} [TopologicalSpace X] {n : ℕ}
    (H : FirstHurewicz.SingularSimplex X n → C((unitInterval) × FirstHurewicz.Simplex n, X))
    (h₀ : ∀ smp s, H smp (0, s) = smp s) (smp : FirstHurewicz.SingularSimplex X n) :
    smp.Homotopy (SecondHurewicz.SimplyConnected.timeSlice (H smp) 1) :=
  (cylinderHomotopy (H smp)).cast (by ext s; exact h₀ smp s) rfl

private def ThirdHurewicz.composeSimplexHomotopies {X : Type} [TopologicalSpace X] {n : ℕ}
    (H G : FirstHurewicz.SingularSimplex X n → C((unitInterval) × FirstHurewicz.Simplex n, X))
    (hH₀ : ∀ smp s, H smp (0, s) = smp s) (hG₀ : ∀ smp s, G smp (0, s) = smp s)
    (smp : FirstHurewicz.SingularSimplex X n) : C((unitInterval) × FirstHurewicz.Simplex n, X) :=
  ((simplexFamilyHomotopy H hH₀ smp).trans
      (simplexFamilyHomotopy G hG₀
        (SecondHurewicz.SimplyConnected.timeSlice (H smp) 1))).toContinuousMap

@[simp]
private theorem ThirdHurewicz.composeSimplexHomotopies_zero {X : Type} [TopologicalSpace X] {n : ℕ}
    (H G : FirstHurewicz.SingularSimplex X n → C((unitInterval) × FirstHurewicz.Simplex n, X))
    (hH₀ : ∀ smp s, H smp (0, s) = smp s) (hG₀ : ∀ smp s, G smp (0, s) = smp s)
    (smp : FirstHurewicz.SingularSimplex X n) (s : FirstHurewicz.Simplex n) :
    composeSimplexHomotopies H G hH₀ hG₀ smp (0, s) = smp s :=
  ContinuousMap.Homotopy.apply_zero _ s

@[simp]
private theorem ThirdHurewicz.composeSimplexHomotopies_one {X : Type} [TopologicalSpace X] {n : ℕ}
    (H G : FirstHurewicz.SingularSimplex X n → C((unitInterval) × FirstHurewicz.Simplex n, X))
    (hH₀ : ∀ smp s, H smp (0, s) = smp s) (hG₀ : ∀ smp s, G smp (0, s) = smp s)
    (smp : FirstHurewicz.SingularSimplex X n) (s : FirstHurewicz.Simplex n) :
    composeSimplexHomotopies H G hH₀ hG₀ smp (1, s) =
      G (SecondHurewicz.SimplyConnected.timeSlice (H smp) 1) (1, s) :=
  ContinuousMap.Homotopy.apply_one _ s

@[simp]
private theorem ThirdHurewicz.timeSlice_composeSimplexHomotopies_one {X : Type} [TopologicalSpace X]
    {n : ℕ}
    (H G : FirstHurewicz.SingularSimplex X n → C((unitInterval) × FirstHurewicz.Simplex n, X))
    (hH₀ : ∀ smp s, H smp (0, s) = smp s) (hG₀ : ∀ smp s, G smp (0, s) = smp s)
    (smp : FirstHurewicz.SingularSimplex X n) :
    SecondHurewicz.SimplyConnected.timeSlice (composeSimplexHomotopies H G hH₀ hG₀ smp) 1 =
      SecondHurewicz.SimplyConnected.timeSlice
        (G (SecondHurewicz.SimplyConnected.timeSlice (H smp) 1)) 1 := by
  ext s
  exact composeSimplexHomotopies_one H G hH₀ hG₀ smp s

private theorem ThirdHurewicz.composeSimplexHomotopies_face {X : Type} [TopologicalSpace X] {n : ℕ}
    (H G : FirstHurewicz.SingularSimplex X n → C((unitInterval) × FirstHurewicz.Simplex n, X))
    (H' G' :
      FirstHurewicz.SingularSimplex X (n + 1) →
        C((unitInterval) × FirstHurewicz.Simplex (n + 1), X))
    (hH₀ : ∀ smp s, H smp (0, s) = smp s) (hG₀ : ∀ smp s, G smp (0, s) = smp s)
    (hH'₀ : ∀ smp s, H' smp (0, s) = smp s) (hG'₀ : ∀ smp s, G' smp (0, s) = smp s)
    (hH : SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies n H H')
    (hG : SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies n G G') :
    SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies n
      (composeSimplexHomotopies H G hH₀ hG₀) (composeSimplexHomotopies H' G' hH'₀ hG'₀) := by
  intro smp i
  unfold composeSimplexHomotopies
  rw [homotopyTrans_compContinuousMap]
  apply homotopyTrans_congr
  · change
      (H' smp).comp ((ContinuousMap.id (unitInterval)).prodMap (FirstHurewicz.simplexFace n i)) =
        H (smp.comp (FirstHurewicz.simplexFace n i))
    exact hH smp i
  · change
      (G' (SecondHurewicz.SimplyConnected.timeSlice (H' smp) 1)).comp
          ((ContinuousMap.id (unitInterval)).prodMap (FirstHurewicz.simplexFace n i)) =
        G
          (SecondHurewicz.SimplyConnected.timeSlice (H (smp.comp (FirstHurewicz.simplexFace n i)))
            1)
    rw [hG (SecondHurewicz.SimplyConnected.timeSlice (H' smp) 1) i,
      SecondHurewicz.SimplyConnected.timeSlice_face hH smp i 1]

private theorem ThirdHurewicz.composeSimplexHomotopies_const {X : Type} [TopologicalSpace X] {n : ℕ}
    (H G : FirstHurewicz.SingularSimplex X n → C((unitInterval) × FirstHurewicz.Simplex n, X))
    (hH₀ : ∀ smp s, H smp (0, s) = smp s) (hG₀ : ∀ smp s, G smp (0, s) = smp s) (x : X)
    (hH :
      H (ContinuousMap.const (FirstHurewicz.Simplex n) x) =
        ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex n) x)
    (hG :
      G (ContinuousMap.const (FirstHurewicz.Simplex n) x) =
        ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex n) x) :
    composeSimplexHomotopies H G hH₀ hG₀ (ContinuousMap.const (FirstHurewicz.Simplex n) x) =
      ContinuousMap.const ((unitInterval) × FirstHurewicz.Simplex n) x := by
  have h₁ :
    SecondHurewicz.SimplyConnected.timeSlice (H (ContinuousMap.const (FirstHurewicz.Simplex n) x))
        1 =
      ContinuousMap.const (FirstHurewicz.Simplex n) x := by
    rw [hH]
    rfl
  unfold composeSimplexHomotopies
  apply homotopyTrans_const
  · exact hH
  · change
      G
          (SecondHurewicz.SimplyConnected.timeSlice
            (H (ContinuousMap.const (FirstHurewicz.Simplex n) x)) 1) =
        _
    rw [h₁]
    exact hG

private def ThirdHurewicz.vertexEdgeTriangleHomotopy {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) :
    FirstHurewicz.SingularSimplex X 2 → C((unitInterval) × FirstHurewicz.Simplex 2, X) :=
  composeSimplexHomotopies (SecondHurewicz.SimplyConnected.vertexStraighteningHomotopy x 2)
    (SecondHurewicz.SimplyConnected.triangleEdgeStraighteningHomotopy x)
    (SecondHurewicz.SimplyConnected.vertexStraighteningHomotopy_zero x 2)
    (SecondHurewicz.SimplyConnected.triangleEdgeStraighteningHomotopy_zero x)

private def ThirdHurewicz.vertexEdgeThreeSimplexHomotopy {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) :
    FirstHurewicz.SingularSimplex X 3 → C((unitInterval) × FirstHurewicz.Simplex 3, X) :=
  composeSimplexHomotopies (SecondHurewicz.SimplyConnected.vertexStraighteningHomotopy x 3)
    (SecondHurewicz.SimplyConnected.tetrahedronEdgeStraighteningHomotopy x)
    (SecondHurewicz.SimplyConnected.vertexStraighteningHomotopy_zero x 3)
    (SecondHurewicz.SimplyConnected.tetrahedronEdgeStraighteningHomotopy_zero x)

@[simp]
private theorem ThirdHurewicz.vertexEdgeTriangleHomotopy_zero {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) (smp : FirstHurewicz.SingularSimplex X 2)
    (s : FirstHurewicz.Simplex 2) : vertexEdgeTriangleHomotopy x smp (0, s) = smp s :=
  composeSimplexHomotopies_zero _ _ _ _ smp s

@[simp]
private theorem ThirdHurewicz.vertexEdgeThreeSimplexHomotopy_zero {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) (smp : FirstHurewicz.SingularSimplex X 3)
    (s : FirstHurewicz.Simplex 3) : vertexEdgeThreeSimplexHomotopy x smp (0, s) = smp s :=
  composeSimplexHomotopies_zero _ _ _ _ smp s

private theorem ThirdHurewicz.vertexEdgeHomotopy_face {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) :
    SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies 2 (vertexEdgeTriangleHomotopy x)
      (vertexEdgeThreeSimplexHomotopy x) :=
  composeSimplexHomotopies_face (SecondHurewicz.SimplyConnected.vertexStraighteningHomotopy x 2)
    (SecondHurewicz.SimplyConnected.triangleEdgeStraighteningHomotopy x)
    (SecondHurewicz.SimplyConnected.vertexStraighteningHomotopy x 3)
    (SecondHurewicz.SimplyConnected.tetrahedronEdgeStraighteningHomotopy x)
    (SecondHurewicz.SimplyConnected.vertexStraighteningHomotopy_zero x 2)
    (SecondHurewicz.SimplyConnected.triangleEdgeStraighteningHomotopy_zero x)
    (SecondHurewicz.SimplyConnected.vertexStraighteningHomotopy_zero x 3)
    (SecondHurewicz.SimplyConnected.tetrahedronEdgeStraighteningHomotopy_zero x)
    (SecondHurewicz.SimplyConnected.vertexStraighteningHomotopy_face x 2)
    (SecondHurewicz.SimplyConnected.tetrahedronEdgeStraighteningHomotopy_face x)

@[simp]
private theorem
    ThirdHurewicz.vertexEdgeThreeSimplexHomotopy_endpoint {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) (smp : FirstHurewicz.SingularSimplex X 3) :
    SecondHurewicz.SimplyConnected.timeSlice (vertexEdgeThreeSimplexHomotopy x smp) 1 =
      SecondHurewicz.SimplyConnected.normalizedTetrahedronMap x smp := by
  rw [vertexEdgeThreeSimplexHomotopy, timeSlice_composeSimplexHomotopies_one]
  rfl

private def ThirdHurewicz.normalizationTriangleHomotopy {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] :
    FirstHurewicz.SingularSimplex X 2 → C((unitInterval) × FirstHurewicz.Simplex 2, X) :=
  composeSimplexHomotopies (vertexEdgeTriangleHomotopy x) (triangleStraighteningHomotopy x)
    (vertexEdgeTriangleHomotopy_zero x) (triangleStraighteningHomotopy_zero x)

private def ThirdHurewicz.normalizationThreeSimplexHomotopy {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] :
    FirstHurewicz.SingularSimplex X 3 → C((unitInterval) × FirstHurewicz.Simplex 3, X) :=
  composeSimplexHomotopies (vertexEdgeThreeSimplexHomotopy x) (triangleThreeSimplexHomotopy x)
    (vertexEdgeThreeSimplexHomotopy_zero x) (triangleThreeSimplexHomotopy_zero x)

@[simp]
private theorem ThirdHurewicz.normalizationThreeSimplexHomotopy_zero {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)]
    (smp : FirstHurewicz.SingularSimplex X 3) (s : FirstHurewicz.Simplex 3) :
    normalizationThreeSimplexHomotopy x smp (0, s) = smp s :=
  composeSimplexHomotopies_zero _ _ _ _ smp s

private theorem ThirdHurewicz.normalizationHomotopy_face {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)] :
    SecondHurewicz.SimplyConnected.FaceCompatibleHomotopies 2 (normalizationTriangleHomotopy x)
      (normalizationThreeSimplexHomotopy x) :=
  composeSimplexHomotopies_face (vertexEdgeTriangleHomotopy x) (triangleStraighteningHomotopy x)
    (vertexEdgeThreeSimplexHomotopy x) (triangleThreeSimplexHomotopy x)
    (vertexEdgeTriangleHomotopy_zero x) (triangleStraighteningHomotopy_zero x)
    (vertexEdgeThreeSimplexHomotopy_zero x) (triangleThreeSimplexHomotopy_zero x)
    (vertexEdgeHomotopy_face x) (triangleThreeSimplexHomotopy_face x)

@[simp]
private theorem
    ThirdHurewicz.normalizationThreeSimplexHomotopy_endpoint {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) [Subsingleton (π_ 2 X x)]
    (smp : FirstHurewicz.SingularSimplex X 3) :
    SecondHurewicz.SimplyConnected.timeSlice (normalizationThreeSimplexHomotopy x smp) 1 =
      (normalizedThreeSimplex x smp).val := by
  rw [normalizationThreeSimplexHomotopy, timeSlice_composeSimplexHomotopies_one,
    vertexEdgeThreeSimplexHomotopy_endpoint]
  rfl

end Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
end
