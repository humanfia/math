-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Degree.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Mathlib
public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology2
import all LeanPool.HopfProblem.CuspFibre.CuspCentralHomology1

/-!
# Integral degree from the top homology of a sphere

The homology groups, their functoriality, homotopy invariance, and the sphere
calculation are imported from `LeanPool.HopfProblem`. In particular,
`HomologyTheory/SphereHomology2.lean` supplies the integral top-homology
isomorphism. We package those results as a degree API for continuous maps.
-/

public section

namespace Submission.Seed.HSPort.hs_newman

open Mathoverflow1973
open SingularMayerVietoris PeriodTorusHigherHomology

noncomputable section

/-- A choice of integral generator of the homology in the specified dimension. -/
abbrev HomologyCoordinate (X : Type) [TopologicalSpace X] (n : ℕ) :=
  SingularHomology X n ≃ₗ[ℤ] ℤ

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {n : ℕ}

/-- Degree of a map between spaces with chosen rank-one homology coordinates. -/
@[expose] def homologicalDegree (eX : HomologyCoordinate X n) (eY : HomologyCoordinate Y n)
    (f : C(X, Y)) : ℤ :=
  eY (singularHomologyMap f n (eX.symm 1))

lemma homology_eq_coordinate_smul (eX : HomologyCoordinate X n)
    (a : SingularHomology X n) : a = (eX a) • eX.symm 1 := by
  apply eX.injective
  simp

lemma coordinate_homologyMap (eX : HomologyCoordinate X n) (eY : HomologyCoordinate Y n)
    (f : C(X, Y)) (a : SingularHomology X n) :
    eY (singularHomologyMap f n a) = homologicalDegree eX eY f * eX a := by
  calc
    eY (singularHomologyMap f n a) =
        eY (singularHomologyMap f n ((eX a) • eX.symm 1)) :=
      congrArg (fun b => eY (singularHomologyMap f n b)) (homology_eq_coordinate_smul eX a)
    _ = homologicalDegree eX eY f * eX a := by
      simp [homologicalDegree, mul_comm]

@[simp]
lemma homologicalDegree_id (eX : HomologyCoordinate X n) :
    homologicalDegree eX eX (ContinuousMap.id X) = 1 := by
  simp [homologicalDegree, singularHomologyMap_id]

lemma homologicalDegree_comp (eX : HomologyCoordinate X n) (eY : HomologyCoordinate Y n)
    (eZ : HomologyCoordinate Z n) (f : C(X, Y)) (g : C(Y, Z)) :
    homologicalDegree eX eZ (g.comp f) =
      homologicalDegree eY eZ g * homologicalDegree eX eY f := by
  unfold homologicalDegree
  rw [singularHomologyMap_comp, LinearMap.comp_apply,
    coordinate_homologyMap eY eZ g]
  rfl

lemma homologicalDegree_homotopic (eX : HomologyCoordinate X n) (eY : HomologyCoordinate Y n)
    {f g : C(X, Y)} (h : f.Homotopic g) :
    homologicalDegree eX eY f = homologicalDegree eX eY g := by
  unfold homologicalDegree
  rw [homotopic_homologyMap h n]

@[simp]
lemma homologicalDegree_const (eX : HomologyCoordinate X n) (eY : HomologyCoordinate Y n)
    (hn : n ≠ 0) (y : Y) : homologicalDegree eX eY (ContinuousMap.const X y) = 0 := by
  simp [homologicalDegree, CuspCentralHomology.singularHomologyMap_const_eq_zero X y n hn]

lemma homologicalDegree_nullhomotopic (eX : HomologyCoordinate X n)
    (eY : HomologyCoordinate Y n) (hn : n ≠ 0) {f : C(X, Y)} (hf : f.Nullhomotopic) :
    homologicalDegree eX eY f = 0 := by
  obtain ⟨y, hy⟩ := hf
  rw [homologicalDegree_homotopic eX eY hy, homologicalDegree_const eX eY hn]

lemma homologicalDegree_homeomorph_mul_symm (eX : HomologyCoordinate X n)
    (eY : HomologyCoordinate Y n) (h : X ≃ₜ Y) :
    homologicalDegree eY eX (h.symm : C(Y, X)) *
      homologicalDegree eX eY (h : C(X, Y)) = 1 := by
  rw [← homologicalDegree_comp]
  have heq : (h.symm : C(Y, X)).comp (h : C(X, Y)) = ContinuousMap.id X := by
    ext x
    exact h.symm_apply_apply x
  rw [heq, homologicalDegree_id]

lemma isUnit_homologicalDegree_homeomorph (eX : HomologyCoordinate X n)
    (eY : HomologyCoordinate Y n) (h : X ≃ₜ Y) :
    IsUnit (homologicalDegree eX eY (h : C(X, Y))) := by
  apply IsUnit.of_mul_eq_one (homologicalDegree eY eX (h.symm : C(Y, X)))
  rw [mul_comm]
  exact homologicalDegree_homeomorph_mul_symm eX eY h

lemma homologicalDegree_eq_one_or_neg_one (eX : HomologyCoordinate X n)
    (eY : HomologyCoordinate Y n) (h : X ≃ₜ Y) :
    homologicalDegree eX eY (h : C(X, Y)) = 1 ∨
      homologicalDegree eX eY (h : C(X, Y)) = -1 := by
  exact Int.isUnit_iff.mp (isUnit_homologicalDegree_homeomorph eX eY h)

lemma homologicalDegree_eq_zero_of_factor (eX : HomologyCoordinate X n)
    (eY : HomologyCoordinate Y n) [Subsingleton (SingularHomology Z n)]
    (f : C(X, Z)) (g : C(Z, Y)) : homologicalDegree eX eY (g.comp f) = 0 := by
  unfold homologicalDegree
  rw [singularHomologyMap_comp, LinearMap.comp_apply]
  have hz : singularHomologyMap f n (eX.symm 1) = 0 := Subsingleton.elim _ _
  rw [hz, map_zero, map_zero]

/-- An isomorphism on rank-one integral homology has unit degree. -/
lemma isUnit_homologicalDegree_of_bijective (eX : HomologyCoordinate X n)
    (eY : HomologyCoordinate Y n) (f : C(X, Y))
    (hf : Function.Bijective (singularHomologyMap f n)) :
    IsUnit (homologicalDegree eX eY f) := by
  apply IsUnit.isUnit_iff_mulLeft_bijective.mpr
  have hbij := eY.bijective.comp (hf.comp eX.symm.bijective)
  convert hbij using 1
  ext z
  simp only [Function.comp_apply, coordinate_homologyMap eX eY f,
    LinearEquiv.apply_symm_apply]

/-- Integral homology coordinates for a positive-dimensional standard sphere. -/
def sphereHomologyCoordinate (n : ℕ) :
    HomologyCoordinate (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) (n + 1) := by
  exact SphereHomology.unitSphereHomologyTopEquiv n

/-- The standard sphere has integral degree. -/
def sphereDegree (n : ℕ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) : ℤ :=
  homologicalDegree (sphereHomologyCoordinate n) (sphereHomologyCoordinate n) f

/-- The one-point compactification of Euclidean space, with its sphere model. -/
def onePointSphereHomeomorph (n : ℕ) :
    OnePoint (EuclideanSpace ℝ (Fin (n + 1))) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
  onePointEquivSphereOfFinrankEq (by simp [Nat.add_assoc])

/-- Top homology coordinates on compactified Euclidean space. -/
def euclideanHomologyCoordinate (n : ℕ) :
    HomologyCoordinate (OnePoint (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) := by
  exact (homeomorphHomologyEquiv (onePointSphereHomeomorph n) (n + 1)).trans
    (sphereHomologyCoordinate n)

/-- Degree for self-maps of compactified Euclidean space. -/
def euclideanDegree (n : ℕ)
    (f : C(OnePoint (EuclideanSpace ℝ (Fin (n + 1))),
      OnePoint (EuclideanSpace ℝ (Fin (n + 1))))) : ℤ :=
  homologicalDegree (euclideanHomologyCoordinate n) (euclideanHomologyCoordinate n) f

end

end Submission.Seed.HSPort.hs_newman
