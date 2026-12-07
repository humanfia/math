-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EuclideanSimplexGeneratorCriterion.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/LocalOrientationClassDegreeReduction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.Homology
import Submission.DG.Topology.Homology.SphereGeneratorCriterion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EuclideanSimplexGeneratorCriterion.lean ======
section


noncomputable section

open ContinuousMap

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Topology

theorem euclideanStandardSimplexClass_generator_iff_isUnit_of_linearEquiv
    (e : integralLocalHomology 3 (0 : liftedSphereSpace.{u} 1) ≃ₗ[ℤ] ℤ) :
    Function.Bijective (fun z : ℤ => z • euclideanStandardSimplexClass.{u}) ↔
      IsUnit (e euclideanStandardSimplexClass.{u}) := by
  rw [isUnit_apply_iff_isUnit_apply_of_linearEquiv e
    (integralEuclideanLocalTopZeroEquiv (liftedSphereSpace.{u} 1) 1
      (liftedSphereSpace_finrank 1)) euclideanStandardSimplexClass.{u}]
  exact (isUnit_apply_iff_bijective_zsmul _ _).symm

theorem euclideanStandardSimplexClass_generator_of_functional_eq_one
    (ψ : integralLocalHomology 3 (0 : liftedSphereSpace.{u} 1) →ₗ[ℤ] ℤ)
    (h : ψ euclideanStandardSimplexClass.{u} = 1) :
    Function.Bijective (fun z : ℤ => z • euclideanStandardSimplexClass.{u}) := by
  let e := integralEuclideanLocalTopZeroEquiv (liftedSphereSpace.{u} 1) 1
    (liftedSphereSpace_finrank 1)
  have hgen : (e euclideanStandardSimplexClass.{u}) • e.symm 1 =
      euclideanStandardSimplexClass.{u} := by
    apply e.injective
    rw [map_zsmul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hmul : (e euclideanStandardSimplexClass.{u}) * ψ (e.symm 1) = 1 :=
    calc (e euclideanStandardSimplexClass.{u}) * ψ (e.symm 1)
        = ψ ((e euclideanStandardSimplexClass.{u}) • e.symm 1) := by
          rw [map_zsmul, smul_eq_mul]
      _ = ψ euclideanStandardSimplexClass.{u} := by rw [hgen]
      _ = 1 := h
  exact (isUnit_apply_iff_bijective_zsmul e euclideanStandardSimplexClass.{u}).mp
    (Int.isUnit_iff.mpr (Int.eq_one_or_neg_one_of_mul_eq_one hmul))

theorem euclideanStandardSimplexBoundaryClass_isUnit_iff
    (f : integralSingularHomology 2
      ({(0 : liftedSphereSpace.{u} 1)}ᶜ : Set (liftedSphereSpace.{u} 1)) ≃ₗ[ℤ] ℤ) :
    IsUnit (f euclideanStandardSimplexBoundaryClass.{u}) ↔
      IsUnit (integralSphereTopHomologyEquiv 1 (liftedSphereSpace.{u} 1)
        (liftedSphereSpace_finrank 1)
        (integralPuncturedSpaceSphereHomologyEquiv (liftedSphereSpace.{u} 1) 2
          euclideanStandardSimplexBoundaryClass.{u})) :=
  isUnit_apply_iff_isUnit_apply_of_linearEquiv f
    ((integralPuncturedSpaceSphereHomologyEquiv (liftedSphereSpace.{u} 1) 2).trans
      (integralSphereTopHomologyEquiv 1 (liftedSphereSpace.{u} 1)
        (liftedSphereSpace_finrank 1)))
    euclideanStandardSimplexBoundaryClass.{u}

theorem euclideanStandardSimplexBoundaryClass_isUnit_of_functional_eq_one
    (ψ : integralSingularHomology 2
      ({(0 : liftedSphereSpace.{u} 1)}ᶜ : Set (liftedSphereSpace.{u} 1)) →ₗ[ℤ] ℤ)
    (h : ψ euclideanStandardSimplexBoundaryClass.{u} = 1) :
    IsUnit (integralSphereTopHomologyEquiv 1 (liftedSphereSpace.{u} 1)
      (liftedSphereSpace_finrank 1)
      (integralPuncturedSpaceSphereHomologyEquiv (liftedSphereSpace.{u} 1) 2
        euclideanStandardSimplexBoundaryClass.{u})) := by
  let e := (integralPuncturedSpaceSphereHomologyEquiv (liftedSphereSpace.{u} 1) 2).trans
    (integralSphereTopHomologyEquiv 1 (liftedSphereSpace.{u} 1)
      (liftedSphereSpace_finrank 1))
  have hgen : (e euclideanStandardSimplexBoundaryClass.{u}) • e.symm 1 =
      euclideanStandardSimplexBoundaryClass.{u} := by
    apply e.injective
    rw [map_zsmul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hmul : (e euclideanStandardSimplexBoundaryClass.{u}) *
      ψ (e.symm 1) = 1 :=
    calc (e euclideanStandardSimplexBoundaryClass.{u}) * ψ (e.symm 1)
        = ψ ((e euclideanStandardSimplexBoundaryClass.{u}) • e.symm 1) := by
          rw [map_zsmul, smul_eq_mul]
      _ = ψ euclideanStandardSimplexBoundaryClass.{u} := by rw [hgen]
      _ = 1 := h
  exact Int.isUnit_iff.mpr (Int.eq_one_or_neg_one_of_mul_eq_one hmul)

theorem euclideanStandardSimplexClass_generator_of_boundaryClass_functional_eq_one
    (ψ : integralSingularHomology 2
      ({(0 : liftedSphereSpace.{u} 1)}ᶜ : Set (liftedSphereSpace.{u} 1)) →ₗ[ℤ] ℤ)
    (h : ψ euclideanStandardSimplexBoundaryClass.{u} = 1) :
    Function.Bijective (fun z : ℤ => z • euclideanStandardSimplexClass.{u}) :=
  (euclideanStandardSimplexClass_generator_iff_isUnit_boundaryClass).mpr
    (euclideanStandardSimplexBoundaryClass_isUnit_of_functional_eq_one ψ h)

theorem isUnit_integralSingularHomologyMap_iff_of_homotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (e : X ≃ₕ Y) (c : integralSingularHomology (n + 1) X)
    (f : integralSingularHomology (n + 1) X ≃ₗ[ℤ] ℤ)
    (g : integralSingularHomology (n + 1) Y ≃ₗ[ℤ] ℤ) :
    IsUnit (g (integralSingularHomologyMap (n + 1) e.toFun c)) ↔ IsUnit (f c) :=
  isUnit_apply_iff_isUnit_apply_of_linearEquiv_trans
    (integralSingularHomologyHomotopyEquiv (n + 1) e) g f c

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EuclideanSimplexGeneratorCriterion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/LocalOrientationClassDegreeReduction.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem euclideanStandardSimplexClass_generator_iff_exists_boundary_functional_eq_one :
    Function.Bijective (fun z : ℤ => z • euclideanStandardSimplexClass.{u}) ↔
      ∃ ψ : DifferentialGeometry.Topology.integralSingularHomology 2
          ({(0 : DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)}ᶜ :
            Set (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)) →ₗ[ℤ] ℤ,
        ψ euclideanStandardSimplexBoundaryClass.{u} = 1 := by
  constructor
  · intro h
    have hU : IsUnit
        ((DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
            (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2).trans
          (DifferentialGeometry.Topology.integralSphereTopHomologyEquiv 1
            (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)
            (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1))
          euclideanStandardSimplexBoundaryClass.{u}) :=
      (euclideanStandardSimplexClass_generator_iff_isUnit_boundaryClass).mp h
    obtain ⟨φ, -, hφ⟩ :=
      (isUnit_apply_iff_exists_surjective_functional
        ((DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
            (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2).trans
          (DifferentialGeometry.Topology.integralSphereTopHomologyEquiv 1
            (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)
            (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1)))
        euclideanStandardSimplexBoundaryClass.{u}).mp hU
    exact ⟨φ, hφ⟩
  · rintro ⟨ψ, hψ⟩
    exact euclideanStandardSimplexClass_generator_of_boundaryClass_functional_eq_one ψ hψ

theorem euclideanStandardSimplexClass_generator_iff_puncturedBoundaryClass_generator :
    Function.Bijective (fun z : ℤ => z • euclideanStandardSimplexClass.{u}) ↔
      Function.Bijective (fun z : ℤ => z •
        DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
          (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2
          euclideanStandardSimplexBoundaryClass.{u}) :=
  (euclideanStandardSimplexClass_generator_iff_isUnit_boundaryClass).trans
    (isUnit_apply_iff_bijective_zsmul
      (DifferentialGeometry.Topology.integralSphereTopHomologyEquiv 1
        (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)
        (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1))
      (DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
        (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2
        euclideanStandardSimplexBoundaryClass.{u}))

def euclideanStandardSimplexBoundarySphereClass :
    DifferentialGeometry.Topology.integralSingularHomology 2
      (DifferentialGeometry.Topology.liftedHomotopySphere.{u} 1) :=
  (DifferentialGeometry.Topology.integralSingularHomologyHomotopyEquiv 2
      (DifferentialGeometry.Topology.liftedSphereHomeomorph.{u} 1).toHomotopyEquiv).symm
    (DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
      (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2
      euclideanStandardSimplexBoundaryClass.{u})

theorem euclideanStandardSimplexClass_generator_iff_isSphereHomologyGenerator :
    Function.Bijective (fun z : ℤ => z • euclideanStandardSimplexClass.{u}) ↔
      DifferentialGeometry.Topology.IsSphereHomologyGenerator.{u} 1
        euclideanStandardSimplexBoundarySphereClass.{u} := by
  rw [DifferentialGeometry.Topology.isSphereHomologyGenerator_iff_bijective_zsmul]
  have hdef : euclideanStandardSimplexBoundarySphereClass.{u} =
      (DifferentialGeometry.Topology.integralSingularHomologyHomotopyEquiv 2
        (DifferentialGeometry.Topology.liftedSphereHomeomorph.{u} 1).toHomotopyEquiv).symm
        (DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
          (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2
          euclideanStandardSimplexBoundaryClass.{u}) := rfl
  rw [hdef]
  exact (euclideanStandardSimplexClass_generator_iff_puncturedBoundaryClass_generator).trans
    (bijective_zsmul_iff_of_linearEquiv
      (DifferentialGeometry.Topology.integralSingularHomologyHomotopyEquiv 2
        (DifferentialGeometry.Topology.liftedSphereHomeomorph.{u} 1).toHomotopyEquiv).symm
      (DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
        (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2
        euclideanStandardSimplexBoundaryClass.{u})).symm

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M]

theorem exists_unique_fundamentalClass_iff_exists_and_injective_localization
    (o : TangentOrientationSection M) :
    (∃! z : IntegralHomology M 3, ∀ x : M,
        absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x) ↔
      (∃ z : IntegralHomology M 3, ∀ x : M,
        absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x) ∧
      Function.Injective (fun w : IntegralHomology M 3 =>
        fun x : M => absoluteToRelative M ({x}ᶜ) 3 w) := by
  constructor
  · rintro ⟨z, hz, huniq⟩
    refine ⟨⟨z, hz⟩, ?_⟩
    intro w w' hww
    have hdiff : ∀ x : M, absoluteToRelative M ({x}ᶜ) 3 (w - w') = 0 := by
      intro x
      have hx : absoluteToRelative M ({x}ᶜ) 3 w = absoluteToRelative M ({x}ᶜ) 3 w' :=
        congrFun hww x
      rw [map_sub, hx, sub_self]
    have hzw : ∀ x : M,
        absoluteToRelative M ({x}ᶜ) 3 (z + (w - w')) = localOrientationClass o x := by
      intro x
      rw [map_add, hdiff x, add_zero, hz x]
    have h1 : z + (w - w') = z := huniq _ hzw
    have h0 : w - w' = 0 := by
      have h2 := congrArg (fun t : IntegralHomology M 3 => t - z) h1
      simpa using h2
    exact sub_eq_zero.mp h0
  · rintro ⟨⟨z, hz⟩, hinj⟩
    exact ⟨z, hz, fun z' hz' => hinj (funext fun x => by
      change absoluteToRelative M ({x}ᶜ) 3 z' = absoluteToRelative M ({x}ᶜ) 3 z
      rw [hz' x, hz x])⟩

theorem bijective_zsmul_of_forall_absoluteToRelative_eq_and_injective
    (o : TangentOrientationSection M) (x : M) (z : IntegralHomology M 3)
    (hz : ∀ y : M, absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y)
    (hlocal : Function.Bijective (fun k : ℤ => k • localOrientationClass o x))
    (hinj : Function.Injective (absoluteToRelative M ({x}ᶜ) 3)) :
    Function.Bijective (fun k : ℤ => k • z) := by
  constructor
  · intro a b hab
    apply hlocal.1
    have h := congrArg (absoluteToRelative M ({x}ᶜ) 3) hab
    simpa only [map_zsmul, hz x] using h
  · intro w
    obtain ⟨k, hk⟩ := hlocal.2 (absoluteToRelative M ({x}ᶜ) 3 w)
    refine ⟨k, hinj ?_⟩
    rw [map_zsmul, hz x]
    exact hk

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/LocalOrientationClassDegreeReduction.lean ======
