-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassGeneratorFrontier.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassReduction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassMinimalHypotheses.lean, DifferentialGeometry/Topology/Homology/EuclideanSimplexGeneratorComputation.lean, DifferentialGeometry/Topology/Homology/SimplexBoundaryFilling.lean, DifferentialGeometry/Topology/Homology/HurewiczOneAbelianization.lean, DifferentialGeometry/Topology/Homology/HurewiczOnePathLoopBridge.lean, DifferentialGeometry/Topology/Homology/SimplexLocalHomology.lean, DifferentialGeometry/Topology/Homology/TetrahedronLocalGenerator.lean, DifferentialGeometry/Topology/Simplex/FaceLocalHomeomorph.lean, DifferentialGeometry/Topology/Homology/SimplexFaceLocalHomology.lean, DifferentialGeometry/Topology/Homology/SimplexBoundaryLocalClass.lean, DifferentialGeometry/Topology/Homology/SimplexBoundarySphereGenerator.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`; compile-time axiom-audit `run_cmd` block(s) replaced by a comment.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.LocalOrientationClassDegreeReduction
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.LocalClassRealizationTransport
import Submission.DG.Topology.FundamentalGroup.Sphere
import Submission.DG.Topology.Homology.HurewiczTwoMultiplication
import Submission.DG.External.CanonicalTopology.Topology.Homology.ModuleHomologyClasses
import Submission.DG.Topology.Homology.SquareBoundaryDegree
import Submission.DG.Topology.Homology.UniversalCoefficientsOne
import Submission.DG.Topology.Homology.SphereHurewicz
import Submission.DG.External.CanonicalTopology.Topology.Homology.PathEvaluation
import Submission.DG.Topology.Homotopy.CubeSphereProjection
import Submission.DG.Topology.Simplex.BallCoordinates
import Submission.DG.Topology.Simplex.RelativeHomology
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeHomeomorphism
import Submission.DG.Topology.Homology.EuclideanSimplexGenerator
import Submission.DG.Topology.Homology.SimplexDegreeNaturality
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Submission.DG.Topology.Simplex.Coordinates
import Submission.DG.Topology.Simplex.Face
import Submission.DG.Topology.Simplex.BoundaryRetraction
import Submission.DG.Topology.Homology.LocalGerm
import Submission.DG.Topology.Homology.SimplexBoundaryChain
import Submission.DG.Topology.Homology.SpherePunctureHomology

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassGeneratorFrontier.lean ======
section


noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

def puncturedAbsoluteToRelativeInjective (M : Type u) [TopologicalSpace M] : Prop :=
  ∃ x : M, Function.Injective (absoluteToRelative M ({x}ᶜ) 3)

noncomputable def fundamentalClassCandidate {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    (o : TangentOrientationSection M) : IntegralHomology M 3 := by
  classical
  exact if h : ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x
    then Classical.choose h else 0

theorem fundamentalClassCandidate_eq_choose {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    (o : TangentOrientationSection M)
    (h : ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x) :
    fundamentalClassCandidate o = Classical.choose h := by
  unfold fundamentalClassCandidate
  rw [dite_eq_left h]

theorem fundamentalClassCandidate_local {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    (o : TangentOrientationSection M)
    (h : ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x) :
    ∀ x : M, absoluteToRelative M ({x}ᶜ) 3 (fundamentalClassCandidate o) =
      localOrientationClass o x := by
  intro x
  rw [fundamentalClassCandidate_eq_choose o h]
  exact (Classical.choose_spec h).1 x

theorem injective_of_bijective_zsmul_linearMap {A B : Type*}
    [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (f : A →ₗ[ℤ] B) (z : A) (c : B) (hz : f z = c)
    (hgen : Function.Bijective (fun k : ℤ => k • z))
    (hlocal : Function.Bijective (fun k : ℤ => k • c)) :
    Function.Injective f := by
  intro a b hab
  obtain ⟨p, rfl⟩ := hgen.surjective a
  obtain ⟨q, rfl⟩ := hgen.surjective b
  have hpq : (p - q) • c = 0 := by
    simp only [map_zsmul, hz] at hab
    rw [sub_zsmul]
    simpa only [sub_eq_add_neg] using (sub_eq_zero.mpr hab : p • c - q • c = 0)
  have hpq' : p = q := by
    have h0 : (p - q) • c = (0 : ℤ) • c := by simpa using hpq
    exact sub_eq_zero.mp (hlocal.injective h0)
  rw [hpq']

theorem bijective_zsmul_choose_iff_injective_absoluteToRelative
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]
    (o : TangentOrientationSection M) (x : M)
    (h : ∃! z : IntegralHomology M 3, ∀ y : M,
      absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y)
    (hlocal : Function.Bijective (fun k : ℤ => k • localOrientationClass o x)) :
    Function.Bijective (fun k : ℤ => k • Classical.choose h) ↔
      Function.Injective (absoluteToRelative M ({x}ᶜ) 3) := by
  have hz : ∀ y : M, absoluteToRelative M ({y}ᶜ) 3 (Classical.choose h) =
      localOrientationClass o y := (Classical.choose_spec h).1
  constructor
  · intro hgen
    exact injective_of_bijective_zsmul_linearMap
      ((absoluteToRelative M ({x}ᶜ) 3).hom) (Classical.choose h)
      (localOrientationClass o x) (hz x) hgen hlocal
  · intro hinj
    exact bijective_zsmul_of_forall_absoluteToRelative_eq_and_injective o x
      (Classical.choose h) hz hlocal hinj

theorem bijective_zsmul_choose_of_injective_absoluteToRelative
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]
    (o : TangentOrientationSection M) (x : M)
    (h : ∃! z : IntegralHomology M 3, ∀ y : M,
      absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y)
    (hlocal : Function.Bijective (fun k : ℤ => k • localOrientationClass o x))
    (hinj : Function.Injective (absoluteToRelative M ({x}ᶜ) 3)) :
    Function.Bijective (fun k : ℤ => k • Classical.choose h) :=
  (bijective_zsmul_choose_iff_injective_absoluteToRelative o x h hlocal).mpr hinj

theorem fundamentalClassCandidate_generator_of_injective
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]
    (o : TangentOrientationSection M) (x : M)
    (h : ∃ z : IntegralHomology M 3, ∀ y : M,
      absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y)
    (hlocal : Function.Bijective (fun k : ℤ => k • localOrientationClass o x))
    (hinj : Function.Injective (absoluteToRelative M ({x}ᶜ) 3)) :
    Function.Bijective (fun k : ℤ => k • fundamentalClassCandidate o) := by
  have h' : ∃! z : IntegralHomology M 3, ∀ y : M,
      absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y :=
    exists_unique_fundamentalClass_of_exists o h ⟨x, hinj⟩
  rw [fundamentalClassCandidate_eq_choose o h']
  exact bijective_zsmul_choose_of_injective_absoluteToRelative o x h' hlocal hinj

theorem puncturedAbsoluteToRelativeInjective_of_noncompactThreeManifoldTopHomologyVanishing
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [ConnectedSpace M] [T2Space M]
    (h : noncompactThreeManifoldTopHomologyVanishing.{u}) :
    puncturedAbsoluteToRelativeInjective M := by
  refine ⟨Classical.arbitrary M, ?_⟩
  exact absoluteToRelative_compl_singleton_injective_of_subsingleton
    (Classical.arbitrary M)
    (subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
      h (Classical.arbitrary M))

theorem bijective_zsmul_choose_of_noncompactThreeManifoldTopHomologyVanishing
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [ConnectedSpace M] [T2Space M]
    (o : TangentOrientationSection M) (x : M)
    (h : ∃! z : IntegralHomology M 3, ∀ y : M,
      absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y)
    (hlocal : Function.Bijective (fun k : ℤ => k • localOrientationClass o x))
    (hv : noncompactThreeManifoldTopHomologyVanishing.{u}) :
    Function.Bijective (fun k : ℤ => k • Classical.choose h) :=
  bijective_zsmul_choose_of_injective_absoluteToRelative o x h hlocal
    (absoluteToRelative_compl_singleton_injective_of_subsingleton x
      (subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
        hv x))

theorem fundamentalClassCandidate_generator_of_noncompactThreeManifoldTopHomologyVanishing
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [ConnectedSpace M] [T2Space M]
    (o : TangentOrientationSection M) (x : M)
    (h : ∃ z : IntegralHomology M 3, ∀ y : M,
      absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y)
    (hlocal : Function.Bijective (fun k : ℤ => k • localOrientationClass o x))
    (hv : noncompactThreeManifoldTopHomologyVanishing.{u}) :
    Function.Bijective (fun k : ℤ => k • fundamentalClassCandidate o) :=
  fundamentalClassCandidate_generator_of_injective o x h hlocal
    (absoluteToRelative_compl_singleton_injective_of_subsingleton x
      (subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
        hv x))

theorem puncturedAbsoluteToRelativeInjective_sphereThree :
    puncturedAbsoluteToRelativeInjective
      DifferentialGeometry.Topology.SphereThree :=
  ⟨DifferentialGeometry.Topology.sphereThreeNorth,
    (absoluteToRelative_punctured_threeSphere_bijective
      DifferentialGeometry.Topology.sphereThreeNorth).1⟩

theorem exists_linearMap_eq_and_bijective_zsmul_not_bijective_zsmul :
    ∃ (A B : Type) (_ : AddCommGroup A) (_ : Module ℤ A)
      (_ : AddCommGroup B) (_ : Module ℤ B)
      (f : A →ₗ[ℤ] B) (z : A) (c : B),
      f z = c ∧ Function.Bijective (fun k : ℤ => k • c) ∧
        ¬ Function.Bijective (fun k : ℤ => k • z) := by
  refine ⟨ℤ × ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    LinearMap.snd ℤ ℤ ℤ, (0, 1), 1, rfl, ?_, ?_⟩
  · constructor
    · intro a b hab
      simpa using hab
    · intro b
      exact ⟨b, by simp⟩
  · intro h
    obtain ⟨p, hp⟩ := h.surjective (1, 0)
    have hfst := congrArg Prod.fst hp
    simp at hfst

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

-- [submission] An axiom-audit `run_cmd` block of the library was removed here: at compile
-- time it only checked that the declarations it lists use no axioms beyond propext,
-- Classical.choice and Quot.sound, and it declares nothing.
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassGeneratorFrontier.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassReduction.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology

universe u

def PuncturedThreeManifoldTopHomologyVanishing
    (M : Type u) [TopologicalSpace M]
    (x₀ : M) : Prop :=
  (Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 2) ∧
    Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 3)) ∧
    ∀ x : M, Subsingleton (IntegralHomology ({x}ᶜ : Set M) 3)

theorem exists_unique_fundamentalClass_of_puncturedVanishing_of_localClassTransport
    (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [ConnectedSpace M]
    (x₀ : M) (o : TangentOrientationSection M)
    (hvan : PuncturedThreeManifoldTopHomologyVanishing M x₀)
    (htransport : localClassTransport o) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x := by
  obtain ⟨⟨h₂, h₃⟩, htop⟩ := hvan
  exact exists_unique_fundamentalClass_of_surjective_and_injective o
    (localClassRealizationLocallyConstant_of_localClassTransport o htransport) x₀
    (absoluteToRelative_surjective_of_subsingleton_punctured x₀ h₂)
    (absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ h₃)

def ClosedThreeManifoldFundamentalClassFrontier : Prop :=
  (∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] (x₀ : M), PuncturedThreeManifoldTopHomologyVanishing M x₀) ∧
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] (o : TangentOrientationSection M), localClassTransport o

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

-- [submission] An axiom-audit `run_cmd` block of the library was removed here: at compile
-- time it only checked that the declarations it lists use no axioms beyond propext,
-- Classical.choice and Quot.sound, and it declares nothing.
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassMinimalHypotheses.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology

universe u

def euclideanStandardSimplexClassGenerator : Prop :=
  Function.Bijective (fun z : ℤ => z • euclideanStandardSimplexClass.{u})

theorem euclideanStandardSimplexClassGenerator_iff_exists_boundaryFunctional :
    euclideanStandardSimplexClassGenerator.{u} ↔
      ∃ ψ : integralSingularHomology 2
          ({(0 : liftedSphereSpace.{u} 1)}ᶜ : Set (liftedSphereSpace.{u} 1)) →ₗ[ℤ] ℤ,
        ψ euclideanStandardSimplexBoundaryClass.{u} = 1 :=
  euclideanStandardSimplexClass_generator_iff_exists_boundary_functional_eq_one

theorem euclideanStandardSimplexClassGenerator_iff_isSphereHomologyGenerator :
    euclideanStandardSimplexClassGenerator.{u} ↔
      DifferentialGeometry.Topology.IsSphereHomologyGenerator.{u} 1
        euclideanStandardSimplexBoundarySphereClass.{u} :=
  euclideanStandardSimplexClass_generator_iff_isSphereHomologyGenerator

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]

theorem localOrientationClass_generator_of_euclideanStandardSimplexClassGenerator
    (h : euclideanStandardSimplexClassGenerator.{u}) (o : TangentOrientationSection M) (x : M) :
    Function.Bijective (fun z : ℤ => z • localOrientationClass o x) :=
  localOrientationClass_generator_of_euclideanStandardSimplex o x h

theorem existsFundamentalClassAt_iff_integralRelativeConnecting_eq_zero
    (o : TangentOrientationSection M) (x : M)
    (hgen : Function.Bijective (fun z : ℤ => z • localOrientationClass o x)) :
    existsFundamentalClassAt o x ↔ integralRelativeConnecting 2 ({x}ᶜ : Set M) = 0 :=
  (exists_fundamentalClassAt_iff_surjective o x hgen.2).trans
    (absoluteToRelative_surjective_iff_integralRelativeConnecting_eq_zero x)

omit [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem integralRelativeConnecting_eq_zero_iff_puncturedInclusion_injective (x : M) :
    integralRelativeConnecting 2 ({x}ᶜ : Set M) = 0 ↔
      Function.Injective
        (integralSingularHomologyMap 2 (singularSubspaceInclusion ({x}ᶜ : Set M))) := by
  have hex := LinearMap.exact_iff.mp
    (integralRelative_exact_subspace (X := M) 2 ({x}ᶜ : Set M))
  constructor
  · intro h0
    rw [← LinearMap.ker_eq_bot, hex, h0, LinearMap.range_zero]
  · intro hinj
    ext y
    have hmem : integralRelativeConnecting 2 ({x}ᶜ : Set M) y ∈
        LinearMap.range (integralRelativeConnecting 2 ({x}ᶜ : Set M)) :=
      LinearMap.mem_range_self _ y
    rw [← hex, LinearMap.ker_eq_bot.mpr hinj] at hmem
    simpa using hmem

omit [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem integralRelativeConnecting_eq_zero_of_subsingleton_punctured (x : M)
    (h : Subsingleton (IntegralHomology ({x}ᶜ : Set M) 2)) :
    integralRelativeConnecting 2 ({x}ᶜ : Set M) = 0 :=
  integralRelativeConnecting_eq_zero_of_subsingleton x h

theorem exists_unique_fundamentalClass_of_connecting_eq_zero_of_subsingleton_punctured
    (o : TangentOrientationSection M) [ConnectedSpace M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (hδ : integralRelativeConnecting 2 ({x₀}ᶜ : Set M) = 0)
    (h₃ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  exists_unique_fundamentalClass_of_surjective_and_injective o hprop x₀
    ((absoluteToRelative_surjective_iff_integralRelativeConnecting_eq_zero x₀).mpr hδ)
    (absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ h₃)

theorem exists_unique_fundamentalClass_of_connecting_eq_zero_of_localClassTransport
    (o : TangentOrientationSection M) [ConnectedSpace M] (htransport : localClassTransport o)
    (x₀ : M)
    (hδ : integralRelativeConnecting 2 ({x₀}ᶜ : Set M) = 0)
    (h₃ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  exists_unique_fundamentalClass_of_connecting_eq_zero_of_subsingleton_punctured o
    (localClassRealizationLocallyConstant_of_localClassTransport o htransport) x₀ hδ h₃

def ClosedThreeManifoldPuncturedVanishing
    (M : Type u) [TopologicalSpace M]
    (x : M) : Prop :=
  Subsingleton (IntegralHomology ({x}ᶜ : Set M) 2) ∧
    Subsingleton (IntegralHomology ({x}ᶜ : Set M) 3)

theorem exists_unique_fundamentalClass_of_puncturedVanishing_through_connecting
    {x : M} {o : TangentOrientationSection M} [ConnectedSpace M]
    (h : ClosedThreeManifoldPuncturedVanishing M x) (htransport : localClassTransport o) :
    ∃! z : IntegralHomology M 3, ∀ y : M,
      absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y :=
  exists_unique_fundamentalClass_of_connecting_eq_zero_of_localClassTransport o htransport x
    (integralRelativeConnecting_eq_zero_of_subsingleton x h.1) h.2

theorem bijective_zsmul_choose_of_euclideanStandardSimplexClassGenerator
    (o : TangentOrientationSection M) (x : M)
    (h : ∃! z : IntegralHomology M 3, ∀ y : M,
      absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y)
    (hgen : euclideanStandardSimplexClassGenerator.{u})
    (hinj : Function.Injective (absoluteToRelative M ({x}ᶜ) 3)) :
    Function.Bijective (fun k : ℤ => k • Classical.choose h) :=
  bijective_zsmul_choose_of_injective_absoluteToRelative o x h
    (localOrientationClass_generator_of_euclideanStandardSimplexClassGenerator hgen o x) hinj

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology

theorem subsingleton_integralHomology_two_compl_singleton_sphereThree (v : SphereThree) :
    Subsingleton (IntegralHomology ({v}ᶜ : Set SphereThree) 2) :=
  subsingleton_integralSingularHomology_two_punctured_threeSphere v

theorem subsingleton_integralHomology_three_compl_singleton_sphereThree (v : SphereThree) :
    Subsingleton (IntegralHomology ({v}ᶜ : Set SphereThree) 3) :=
  subsingleton_integralSingularHomology_three_punctured_threeSphere v

theorem integralRelativeConnecting_two_compl_singleton_sphereThree_eq_zero (v : SphereThree) :
    integralRelativeConnecting 2 ({v}ᶜ : Set SphereThree) = 0 :=
  integralRelativeConnecting_eq_zero_of_subsingleton v
    (subsingleton_integralHomology_two_compl_singleton_sphereThree v)

theorem integralRelativeConnecting_two_compl_origin_threeSpace_ne_zero :
    integralRelativeConnecting 2 ({0}ᶜ : Set ThreeSpace) ≠ 0 := fun h0 =>
  not_surjective_absoluteToRelative_threeSpace_compl_origin
    ((absoluteToRelative_surjective_iff_integralRelativeConnecting_eq_zero
      (M := ThreeSpace) (0 : ThreeSpace)).mpr h0)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

-- [submission] An axiom-audit `run_cmd` block of the library was removed here: at compile
-- time it only checked that the declarations it lists use no axioms beyond propext,
-- Classical.choice and Quot.sound, and it declares nothing.
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassMinimalHypotheses.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/EuclideanSimplexGeneratorComputation.lean ======
section


noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Metric Set Module
open scoped Topology Simplicial

namespace DifferentialGeometry.Topology

universe u

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

def liftedTetrahedronFace (i : Fin 4) : C(Convexity.StdSimplex ℝ (Fin 3), Convexity.StdSimplex ℝ (Fin 4)) :=
  ⟨Convexity.StdSimplex.map (SimplexCategory.δ i).toOrderHom,
    Convexity.StdSimplex.continuous_map ℝ (SimplexCategory.δ i).toOrderHom⟩

theorem liftedTetrahedronFace_zero (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)) :
    (liftedTetrahedronFace i q).weights i = 0 := by
  change (q.weights.mapDomain i.succAbove) i = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨j, hj⟩
  exact Fin.succAbove_ne i j hj

def liftedTetrahedronSimplex : C(Convexity.StdSimplex ℝ (Fin 4), liftedSphereSpace.{u} 1) where
  toFun q := (ULift.up (positiveTetrahedron q) : liftedSphereSpace.{u} 1)
  continuous_toFun :=
    (Homeomorph.ulift (X := ThreeSpace) :
        liftedSphereSpace.{u} 1 ≃ₜ ThreeSpace).symm.continuous.comp
      positiveTetrahedron.continuous

theorem liftedTetrahedronSimplex_face_ne_zero (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)) :
    liftedTetrahedronSimplex (liftedTetrahedronFace i q) ≠ (0 : liftedSphereSpace.{u} 1) := by
  intro hh
  exact positiveTetrahedron_face_ne_zero (liftedTetrahedronFace i q) i
    (liftedTetrahedronFace_zero i q) (ULift.up_inj.mp hh)

def euclideanStandardSimplexBoundaryChain :
    integralSingularCoefficients ⟶
      (integralSingularChains ({(0 : liftedSphereSpace.{u} 1)}ᶜ :
        Set (liftedSphereSpace.{u} 1))).X 2 :=
  puncturedSimplexBoundary (0 : liftedSphereSpace.{u} 1) liftedTetrahedronSimplex
    liftedTetrahedronSimplex_face_ne_zero

theorem euclideanStandardSimplexBoundaryChain_boundary :
    euclideanStandardSimplexBoundaryChain ≫
      (integralSingularChains ({(0 : liftedSphereSpace.{u} 1)}ᶜ :
        Set (liftedSphereSpace.{u} 1))).d 2 1 = 0 :=
  puncturedSimplexBoundary_boundary (0 : liftedSphereSpace.{u} 1) liftedTetrahedronSimplex
    liftedTetrahedronSimplex_face_ne_zero

theorem euclideanStandardSimplexBoundaryClass_eq_classOf :
    integralHomologyClassOf 1 euclideanStandardSimplexBoundaryChain
        euclideanStandardSimplexBoundaryChain_boundary =
      euclideanStandardSimplexBoundaryClass.{u} := rfl

theorem euclideanStandardSimplexClass_eq_simplexLocalClass :
    simplexLocalClass (0 : liftedSphereSpace.{u} 1) liftedTetrahedronSimplex
        liftedTetrahedronSimplex_face_ne_zero =
      euclideanStandardSimplexClass.{u} := rfl

def liftedSimplexBoundarySphereMap :
    C(({(0 : liftedSphereSpace.{u} 1)}ᶜ : Set (liftedSphereSpace.{u} 1)),
      liftedHomotopySphere.{u} 1) :=
  (liftedSphereHomeomorph.{u} 1).toHomotopyEquiv.invFun.comp
    (puncturedSpaceSphereHomotopyEquiv (liftedSphereSpace.{u} 1)).toFun

def simplexBoundaryLiftedChain :
    integralSingularCoefficients ⟶
      (integralSingularChains (liftedHomotopySphere.{u} 1)).X 2 :=
  euclideanStandardSimplexBoundaryChain ≫
    (integralSingularChainMap liftedSimplexBoundarySphereMap).f 2

theorem simplexBoundaryLiftedChain_boundary :
    simplexBoundaryLiftedChain ≫
      (integralSingularChains (liftedHomotopySphere.{u} 1)).d 2 1 = 0 := by
  rw [simplexBoundaryLiftedChain, Category.assoc,
    (integralSingularChainMap liftedSimplexBoundarySphereMap).comm 2 1, ← Category.assoc,
    euclideanStandardSimplexBoundaryChain_boundary, Limits.zero_comp]

theorem euclideanStandardSimplexBoundarySphereClass_eq_map :
    euclideanStandardSimplexBoundarySphereClass.{u} =
      integralSingularHomologyMap 2 liftedSimplexBoundarySphereMap
        euclideanStandardSimplexBoundaryClass.{u} := by
  unfold euclideanStandardSimplexBoundarySphereClass
  rw [show integralSingularHomologyMap 2 liftedSimplexBoundarySphereMap =
      (integralSingularHomologyMap 2
        (liftedSphereHomeomorph.{u} 1).toHomotopyEquiv.invFun).comp
      (integralSingularHomologyMap 2
        (puncturedSpaceSphereHomotopyEquiv (liftedSphereSpace.{u} 1)).toFun)
      from integralSingularHomologyMap_comp 2
        (puncturedSpaceSphereHomotopyEquiv (liftedSphereSpace.{u} 1)).toFun
        (liftedSphereHomeomorph.{u} 1).toHomotopyEquiv.invFun]
  rfl

theorem euclideanStandardSimplexBoundarySphereClass_eq_classOf :
    integralHomologyClassOf 1 simplexBoundaryLiftedChain simplexBoundaryLiftedChain_boundary =
      euclideanStandardSimplexBoundarySphereClass.{u} := by
  rw [euclideanStandardSimplexBoundarySphereClass_eq_map,
    ← euclideanStandardSimplexBoundaryClass_eq_classOf,
    integralSingularHomologyMap_integralHomologyClassOf]
  rfl

theorem integralChainHom_squareSphereFundamentalChain_boundary :
    integralChainHom 2 squareSphereFundamentalChain ≫
      (integralSingularChains (liftedHomotopySphere.{u} 1)).d 2 1 = 0 := by
  rw [integralChainHom_d 1 squareSphereFundamentalChain, squareSphereFundamentalChain_boundary,
    integralChainHom_zero]

theorem squareSphereFundamentalClass_eq_classOf :
    integralHomologyClassOf 1 (integralChainHom 2 squareSphereFundamentalChain)
        integralChainHom_squareSphereFundamentalChain_boundary =
      squareSphereFundamentalClass.{u} := rfl

def SimplexBoundarySphereAlignment : Prop :=
  integralHomologyClassOf 1 simplexBoundaryLiftedChain simplexBoundaryLiftedChain_boundary =
      squareSphereFundamentalClass.{u} ∨
    integralHomologyClassOf 1 simplexBoundaryLiftedChain simplexBoundaryLiftedChain_boundary =
      -squareSphereFundamentalClass.{u}

def SimplexBoundarySphereFilling : Prop :=
  ∃ z : integralSingularCoefficients ⟶
      (integralSingularChains (liftedHomotopySphere.{u} 1)).X 3,
    (z ≫ (integralSingularChains (liftedHomotopySphere.{u} 1)).d 3 2 =
        simplexBoundaryLiftedChain - integralChainHom 2 squareSphereFundamentalChain) ∨
      (z ≫ (integralSingularChains (liftedHomotopySphere.{u} 1)).d 3 2 =
        integralChainHom 2 squareSphereFundamentalChain - simplexBoundaryLiftedChain)

theorem simplexBoundarySphereAlignment_of_filling (h : SimplexBoundarySphereFilling.{u}) :
    SimplexBoundarySphereAlignment.{u} := by
  obtain ⟨z, hz | hz⟩ := h
  · left
    refine (integralHomologyClassOf_eq_of_sub_eq 1 simplexBoundaryLiftedChain
      (integralChainHom 2 squareSphereFundamentalChain) simplexBoundaryLiftedChain_boundary
      integralChainHom_squareSphereFundamentalChain_boundary z hz.symm).trans ?_
    exact squareSphereFundamentalClass_eq_classOf.symm
  · left
    exact (integralHomologyClassOf_eq_of_sub_eq 1
      (integralChainHom 2 squareSphereFundamentalChain) simplexBoundaryLiftedChain
      integralChainHom_squareSphereFundamentalChain_boundary simplexBoundaryLiftedChain_boundary
      z hz.symm).symm.trans squareSphereFundamentalClass_eq_classOf

theorem isSphereHomologyGenerator_neg (n : ℕ)
    {c : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n)}
    (h : IsSphereHomologyGenerator n c) : IsSphereHomologyGenerator n (-c) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.trans (LinearEquiv.neg ℤ), ?_⟩
  simp [LinearEquiv.trans_apply, he]

theorem isSphereHomologyGenerator_of_simplexBoundarySphereAlignment
    (halign : SimplexBoundarySphereAlignment.{u})
    (hg : IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u}) :
    IsSphereHomologyGenerator.{u} 1 euclideanStandardSimplexBoundarySphereClass.{u} := by
  rw [← euclideanStandardSimplexBoundarySphereClass_eq_classOf]
  rcases halign with h | h
  · rwa [h]
  · rw [h]
    exact isSphereHomologyGenerator_neg 1 hg

theorem euclideanStandardSimplexClassGenerator_of_simplexBoundarySphereAlignment
    (halign : SimplexBoundarySphereAlignment.{u})
    (hg : IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u}) :
    euclideanStandardSimplexClassGenerator.{u} :=
  euclideanStandardSimplexClass_generator_iff_isSphereHomologyGenerator.mpr
    (isSphereHomologyGenerator_of_simplexBoundarySphereAlignment halign hg)

theorem euclideanStandardSimplexClassGenerator_of_simplexBoundarySphereFilling
    (h : SimplexBoundarySphereFilling.{u})
    (hg : IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u}) :
    euclideanStandardSimplexClassGenerator.{u} :=
  euclideanStandardSimplexClassGenerator_of_simplexBoundarySphereAlignment
    (simplexBoundarySphereAlignment_of_filling h) hg

theorem simplexBoundarySphereAlignment_of_euclideanStandardSimplexClassGenerator
    (h : euclideanStandardSimplexClassGenerator.{u})
    (hg : IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u}) :
    SimplexBoundarySphereAlignment.{u} := by
  have hc := euclideanStandardSimplexClass_generator_iff_isSphereHomologyGenerator.mp h
  rw [← euclideanStandardSimplexBoundarySphereClass_eq_classOf] at hc
  rcases IsSphereHomologyGenerator.eq_or_eq_neg 1 hc hg with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'

theorem euclideanStandardSimplexClassGenerator_iff_simplexBoundarySphereAlignment
    (hg : IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u}) :
    euclideanStandardSimplexClassGenerator.{u} ↔ SimplexBoundarySphereAlignment.{u} :=
  ⟨fun h => simplexBoundarySphereAlignment_of_euclideanStandardSimplexClassGenerator h hg,
    fun h => euclideanStandardSimplexClassGenerator_of_simplexBoundarySphereAlignment h hg⟩

theorem euclideanStandardSimplexBoundarySphereClass_ne_zero_of_simplexBoundarySphereFilling
    (h : SimplexBoundarySphereFilling.{u})
    (hg : IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u}) :
    euclideanStandardSimplexBoundarySphereClass.{u} ≠ 0 :=
  IsSphereHomologyGenerator.ne_zero 1
    (isSphereHomologyGenerator_of_simplexBoundarySphereAlignment
      (simplexBoundarySphereAlignment_of_filling h) hg)

theorem euclideanStandardSimplexBoundarySphereClass_eq_zero_iff_of_simplexBoundarySphereFilling
    (h : SimplexBoundarySphereFilling.{u}) :
    euclideanStandardSimplexBoundarySphereClass.{u} = 0 ↔
      squareSphereFundamentalClass.{u} = 0 := by
  have halign := simplexBoundarySphereAlignment_of_filling h
  rw [← euclideanStandardSimplexBoundarySphereClass_eq_classOf]
  rcases halign with h' | h'
  · rw [h']
  · rw [h', neg_eq_zero]

theorem not_simplexBoundarySphereAlignment_two_zsmul
    (halign : SimplexBoundarySphereAlignment.{u})
    (hg : IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u}) :
    ¬ (integralHomologyClassOf 1 simplexBoundaryLiftedChain simplexBoundaryLiftedChain_boundary =
          (2 : ℤ) • squareSphereFundamentalClass.{u} ∨
        integralHomologyClassOf 1 simplexBoundaryLiftedChain simplexBoundaryLiftedChain_boundary =
          -((2 : ℤ) • squareSphereFundamentalClass.{u})) := by
  obtain ⟨e, he⟩ := hg
  have h2 : e ((2 : ℤ) • squareSphereFundamentalClass.{u}) = 2 := by
    have h : e.toLinearMap ((2 : ℤ) • squareSphereFundamentalClass.{u}) =
        2 • e.toLinearMap squareSphereFundamentalClass.{u} :=
      map_zsmul e.toLinearMap (2 : ℤ) squareSphereFundamentalClass.{u}
    have hone : e.toLinearMap squareSphereFundamentalClass.{u} = 1 := he
    rw [hone] at h
    simpa using h
  have hc : e (integralHomologyClassOf 1 simplexBoundaryLiftedChain
        simplexBoundaryLiftedChain_boundary) = 1 ∨
      e (integralHomologyClassOf 1 simplexBoundaryLiftedChain
        simplexBoundaryLiftedChain_boundary) = -1 := by
    rcases halign with h | h
    · left
      rw [h, he]
    · right
      rw [h, map_neg, he]
  rintro (h | h)
  · rw [h, h2] at hc
    omega
  · rw [h, map_neg, h2] at hc
    omega

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/EuclideanSimplexGeneratorComputation.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/SimplexBoundaryFilling.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module
open scoped Topology Simplicial

namespace DifferentialGeometry.Topology

universe u

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {X : Type u} [TopologicalSpace X]

theorem integralChainHom_apply_one (n : ℕ) (c : (integralSingularChains X).X n) :
    integralChainHom n c (ULift.up (1 : ℤ)) = c := by
  change (integralChainHom n c).hom (ULift.up (1 : ℤ)) = c
  rw [integralChainHom_hom, LinearMap.comp_apply]
  exact LinearMap.toSpanSingleton_apply_one ℤ _ c

theorem integralChainHom_ext {n : ℕ}
    {M : integralSingularCoefficients ⟶ (integralSingularChains X).X n}
    {c : (integralSingularChains X).X n} (h : M (ULift.up (1 : ℤ)) = c) :
    M = integralChainHom n c := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  rcases y with ⟨k⟩
  have hk : (ULift.up k : ULift.{u} ℤ) = k • (ULift.up (1 : ℤ) : ULift.{u} ℤ) := by
    ext
    simp
  rw [hk, map_zsmul, map_zsmul, h, integralChainHom_apply_one]

theorem integralChainHom_sub (n : ℕ) (c d : (integralSingularChains X).X n) :
    integralChainHom n (c - d) = integralChainHom n c - integralChainHom n d := by
  apply ModuleCat.hom_ext
  have hsub : LinearMap.toSpanSingleton ℤ ((integralSingularChains X).X n) (c - d) =
      LinearMap.toSpanSingleton ℤ ((integralSingularChains X).X n) c -
        LinearMap.toSpanSingleton ℤ ((integralSingularChains X).X n) d := by
    apply LinearMap.ext
    intro r
    simp only [LinearMap.sub_apply, LinearMap.toSpanSingleton_apply, smul_sub]
  rw [integralChainHom_hom, ModuleCat.hom_sub, integralChainHom_hom, integralChainHom_hom, hsub,
    LinearMap.sub_comp]

theorem moduleCatCyclesIso_hom_val (S : ShortComplex (ModuleCat.{u} ℤ)) (z : S.cycles) :
    (S.moduleCatCyclesIso.hom z).val = S.iCycles z := by
  have h := congrArg (fun f : S.cycles ⟶ S.X₂ => f z) (ShortComplex.moduleCatCyclesIso_hom_i S)
  simp only [ModuleCat.comp_apply] at h
  exact h

def integralChainLiftCycle (n : ℕ) (c : (integralSingularChains X).X (n + 1))
    (hc : (integralSingularChains X).d (n + 1) n c = 0) :
    integralSingularCoefficients ⟶ ((integralSingularChains X).sc (n + 1)).cycles :=
  (integralSingularChains X).liftCycles (integralChainHom (n + 1) c) n
    ((ComplexShape.down ℕ).next_eq' (by rfl))
    (by rw [integralChainHom_d n c, hc, integralChainHom_zero])

theorem integralChainLiftCycle_apply (n : ℕ) (c : (integralSingularChains X).X (n + 1))
    (hc : (integralSingularChains X).d (n + 1) n c = 0) :
    (integralSingularChains X).iCycles (n + 1)
      (integralChainLiftCycle n c hc (ULift.up (1 : ℤ))) = c := by
  have h := congrArg (fun f : integralSingularCoefficients ⟶
      (integralSingularChains X).X (n + 1) => f (ULift.up (1 : ℤ)))
    ((integralSingularChains X).liftCycles_i (integralChainHom (n + 1) c) n
      ((ComplexShape.down ℕ).next_eq' (by rfl))
      (by rw [integralChainHom_d n c, hc, integralChainHom_zero]))
  rw [ModuleCat.comp_apply, integralChainHom_apply_one] at h
  rw [integralChainLiftCycle]
  exact h

def integralSingularCycleOfChain (n : ℕ) (c : (integralSingularChains X).X (n + 1))
    (hc : (integralSingularChains X).d (n + 1) n c = 0) :
    LinearMap.ker (((integralSingularChains X).sc (n + 1)).g.hom) :=
  ((integralSingularChains X).sc (n + 1)).moduleCatCyclesIso.hom
    (integralChainLiftCycle n c hc (ULift.up 1))

theorem integralSingularCycleOfChain_val (n : ℕ)
    (c : (integralSingularChains X).X (n + 1))
    (hc : (integralSingularChains X).d (n + 1) n c = 0) :
    (integralSingularCycleOfChain n c hc).val = c := by
  have h₁ := moduleCatCyclesIso_hom_val ((integralSingularChains X).sc (n + 1))
    (integralChainLiftCycle n c hc (ULift.up 1))
  rw [integralSingularCycleOfChain, h₁]
  exact integralChainLiftCycle_apply n c hc

theorem integralHomologyClassOf_integralChainHom (n : ℕ)
    (c : (integralSingularChains X).X (n + 1))
    (hc : (integralSingularChains X).d (n + 1) n c = 0)
    {hz : integralChainHom (n + 1) c ≫ (integralSingularChains X).d (n + 1) n = 0} :
    integralHomologyClassOf n (integralChainHom (n + 1) c) hz =
      integralHomologyClass n c hc := rfl

theorem integralHomologyClass_eq_moduleHomologyClass (n : ℕ)
    (c : (integralSingularChains X).X (n + 1))
    (hc : (integralSingularChains X).d (n + 1) n c = 0) :
    integralHomologyClass n c hc =
      moduleHomologyClass ((integralSingularChains X).sc (n + 1))
        (integralSingularCycleOfChain n c hc) := by
  have h : moduleHomologyClass ((integralSingularChains X).sc (n + 1))
      (integralSingularCycleOfChain n c hc) =
      ((integralSingularChains X).sc (n + 1)).homologyπ
        (integralChainLiftCycle n c hc (ULift.up (1 : ℤ))) := by
    rw [moduleHomologyClass, integralSingularCycleOfChain]
    change (((integralSingularChains X).sc (n + 1)).homologyπ.hom ∘ₗ
        ((integralSingularChains X).sc (n + 1)).moduleCatCyclesIso.inv.hom)
      (((integralSingularChains X).sc (n + 1)).moduleCatCyclesIso.hom
        (integralChainLiftCycle n c hc (ULift.up (1 : ℤ)))) = _
    rw [LinearMap.comp_apply, Iso.hom_inv_id_apply]
  rw [h, integralHomologyClass, integralHomologyClassOf, integralChainLiftCycle,
    ModuleCat.comp_apply]
  rfl

theorem exists_chain_of_integralHomologyClass_eq (n : ℕ)
    (c₁ c₂ : (integralSingularChains X).X (n + 1))
    (h₁ : (integralSingularChains X).d (n + 1) n c₁ = 0)
    (h₂ : (integralSingularChains X).d (n + 1) n c₂ = 0)
    (h : integralHomologyClass n c₁ h₁ = integralHomologyClass n c₂ h₂) :
    ∃ b : (integralSingularChains X).X (n + 2),
      (integralSingularChains X).d (n + 2) (n + 1) b = c₁ - c₂ := by
  have hmod : moduleHomologyClass ((integralSingularChains X).sc (n + 1))
        (integralSingularCycleOfChain n c₁ h₁) =
      moduleHomologyClass ((integralSingularChains X).sc (n + 1))
        (integralSingularCycleOfChain n c₂ h₂) := by
    rw [← integralHomologyClass_eq_moduleHomologyClass n c₁ h₁,
      ← integralHomologyClass_eq_moduleHomologyClass n c₂ h₂]
    exact h
  obtain ⟨b, hb⟩ := (moduleHomologyClass_eq_iff ((integralSingularChains X).sc (n + 1))
    (integralSingularCycleOfChain n c₁ h₁) (integralSingularCycleOfChain n c₂ h₂)).mp hmod
  rw [integralSingularCycleOfChain_val n c₁ h₁,
    integralSingularCycleOfChain_val n c₂ h₂] at hb
  let e := ChainComplex.prev ℕ (n + 1)
  refine ⟨((integralSingularChains X).XIsoOfEq e).hom b, ?_⟩
  have hcomp : (integralSingularChains X).d (n + 2) (n + 1)
      (((integralSingularChains X).XIsoOfEq e).hom b) = c₁ - c₂ := by
    have h₁' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.XIsoOfEq_hom_comp_d (integralSingularChains X) e (n + 1))) b
    simp only [ModuleCat.hom_comp] at h₁'
    exact h₁'.trans hb
  exact hcomp

theorem simplexBoundaryLiftedChain_apply_boundary :
    (integralSingularChains (liftedHomotopySphere.{u} 1)).d 2 1
      (simplexBoundaryLiftedChain.{u} (ULift.up (1 : ℤ))) = 0 := by
  have h := congrArg (fun f : integralSingularCoefficients ⟶
      (integralSingularChains (liftedHomotopySphere.{u} 1)).X 1 => f (ULift.up (1 : ℤ)))
    simplexBoundaryLiftedChain_boundary.{u}
  rw [ModuleCat.comp_apply] at h
  simpa using h

theorem integralChainHom_simplexBoundaryLiftedChain :
    integralChainHom 2 (simplexBoundaryLiftedChain.{u} (ULift.up (1 : ℤ))) =
      simplexBoundaryLiftedChain.{u} :=
  (integralChainHom_ext (M := simplexBoundaryLiftedChain.{u})
    (c := simplexBoundaryLiftedChain.{u} (ULift.up (1 : ℤ))) rfl).symm

theorem simplexBoundaryLiftedChain_class_eq_integralHomologyClass :
    integralHomologyClassOf 1 simplexBoundaryLiftedChain simplexBoundaryLiftedChain_boundary =
      integralHomologyClass 1 (simplexBoundaryLiftedChain.{u} (ULift.up (1 : ℤ)))
        simplexBoundaryLiftedChain_apply_boundary := by
  have hz : integralChainHom 2 (simplexBoundaryLiftedChain.{u} (ULift.up (1 : ℤ))) ≫
      (integralSingularChains (liftedHomotopySphere.{u} 1)).d 2 1 = 0 := by
    rw [integralChainHom_d 1 (simplexBoundaryLiftedChain.{u} (ULift.up (1 : ℤ))),
      simplexBoundaryLiftedChain_apply_boundary, integralChainHom_zero]
  exact (integralHomologyClassOf_congr (n := 1)
      (hz := simplexBoundaryLiftedChain_boundary) (hz' := hz)
      integralChainHom_simplexBoundaryLiftedChain.symm).trans
    (integralHomologyClassOf_integralChainHom 1
      (simplexBoundaryLiftedChain.{u} (ULift.up (1 : ℤ)))
      simplexBoundaryLiftedChain_apply_boundary (hz := hz))

theorem squareSphereFundamentalClass_eq_integralHomologyClass :
    squareSphereFundamentalClass.{u} =
      integralHomologyClass 1 squareSphereFundamentalChain squareSphereFundamentalChain_boundary :=
  squareSphereFundamentalClass_eq_classOf.trans
    (integralHomologyClassOf_integralChainHom 1 squareSphereFundamentalChain
      squareSphereFundamentalChain_boundary (hz :=
        integralChainHom_squareSphereFundamentalChain_boundary))

theorem simplexBoundarySphereFilling_iff_exists_filling :
    SimplexBoundarySphereFilling.{u} ↔
      ∃ z : integralSingularCoefficients ⟶
          (integralSingularChains (liftedHomotopySphere.{u} 1)).X 3,
        z ≫ (integralSingularChains (liftedHomotopySphere.{u} 1)).d 3 2 =
          simplexBoundaryLiftedChain - integralChainHom 2 squareSphereFundamentalChain := by
  constructor
  · rintro (⟨z, hz | hz⟩)
    · exact ⟨z, hz⟩
    · exact ⟨-z, by rw [Preadditive.neg_comp, hz, neg_sub]⟩
  · rintro ⟨z, hz⟩
    unfold SimplexBoundarySphereFilling
    exact ⟨z, Or.inl hz⟩

theorem class_eq_of_simplexBoundarySphereFilling (h : SimplexBoundarySphereFilling.{u}) :
    integralHomologyClassOf 1 simplexBoundaryLiftedChain simplexBoundaryLiftedChain_boundary =
      squareSphereFundamentalClass.{u} := by
  obtain ⟨z, hz | hz⟩ := h
  · exact (integralHomologyClassOf_eq_of_sub_eq 1 simplexBoundaryLiftedChain
      (integralChainHom 2 squareSphereFundamentalChain) simplexBoundaryLiftedChain_boundary
      integralChainHom_squareSphereFundamentalChain_boundary z hz.symm).trans
      squareSphereFundamentalClass_eq_classOf.symm
  · exact (integralHomologyClassOf_eq_of_sub_eq 1
      (integralChainHom 2 squareSphereFundamentalChain) simplexBoundaryLiftedChain
      integralChainHom_squareSphereFundamentalChain_boundary simplexBoundaryLiftedChain_boundary
      z hz.symm).symm.trans squareSphereFundamentalClass_eq_classOf

theorem simplexBoundarySphereFilling_of_integralHomologyClass_eq
    (h : integralHomologyClass 1 (simplexBoundaryLiftedChain.{u} (ULift.up (1 : ℤ)))
        simplexBoundaryLiftedChain_apply_boundary =
      integralHomologyClass 1 squareSphereFundamentalChain squareSphereFundamentalChain_boundary) :
    SimplexBoundarySphereFilling.{u} := by
  obtain ⟨b, hb⟩ := exists_chain_of_integralHomologyClass_eq 1
    (simplexBoundaryLiftedChain.{u} (ULift.up (1 : ℤ))) squareSphereFundamentalChain
    simplexBoundaryLiftedChain_apply_boundary squareSphereFundamentalChain_boundary h
  unfold SimplexBoundarySphereFilling
  exact ⟨integralChainHom 3 b, Or.inl (by
    rw [integralChainHom_d 2 b, hb, integralChainHom_sub,
      integralChainHom_simplexBoundaryLiftedChain])⟩

theorem simplexBoundarySphereFilling_iff_integralHomologyClass_eq :
    SimplexBoundarySphereFilling.{u} ↔
      integralHomologyClass 1 (simplexBoundaryLiftedChain.{u} (ULift.up (1 : ℤ)))
          simplexBoundaryLiftedChain_apply_boundary =
        integralHomologyClass 1 squareSphereFundamentalChain
          squareSphereFundamentalChain_boundary :=
  ⟨fun h =>
      simplexBoundaryLiftedChain_class_eq_integralHomologyClass.symm.trans
        ((class_eq_of_simplexBoundarySphereFilling h).trans
          squareSphereFundamentalClass_eq_integralHomologyClass),
    simplexBoundarySphereFilling_of_integralHomologyClass_eq⟩

theorem simplexBoundarySphereFilling_iff_class_eq :
    SimplexBoundarySphereFilling.{u} ↔
      integralHomologyClassOf 1 simplexBoundaryLiftedChain simplexBoundaryLiftedChain_boundary =
        squareSphereFundamentalClass.{u} :=
  by
    rw [simplexBoundaryLiftedChain_class_eq_integralHomologyClass,
      squareSphereFundamentalClass_eq_integralHomologyClass]
    exact simplexBoundarySphereFilling_iff_integralHomologyClass_eq

theorem not_simplexBoundarySphereFilling_of_class_eq_neg
    (hg : IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u})
    (h : integralHomologyClassOf 1 simplexBoundaryLiftedChain simplexBoundaryLiftedChain_boundary =
      -squareSphereFundamentalClass.{u}) :
    ¬ SimplexBoundarySphereFilling.{u} := by
  intro hf
  have hneg : squareSphereFundamentalClass.{u} = -squareSphereFundamentalClass.{u} :=
    (class_eq_of_simplexBoundarySphereFilling hf).symm.trans h
  obtain ⟨e, he⟩ := hg
  have hcoe := congrArg e hneg
  rw [map_neg, he] at hcoe
  norm_num at hcoe

theorem simplexBoundarySphereAlignment_iff_filling_or_class_eq_neg :
    SimplexBoundarySphereAlignment.{u} ↔
      SimplexBoundarySphereFilling.{u} ∨
        integralHomologyClassOf 1 simplexBoundaryLiftedChain simplexBoundaryLiftedChain_boundary =
          -squareSphereFundamentalClass.{u} := by
  simp only [SimplexBoundarySphereAlignment, simplexBoundarySphereFilling_iff_class_eq]

theorem euclideanStandardSimplexClassGenerator_iff_simplexBoundarySphereFilling_or_class_eq_neg
    (hg : IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u}) :
    euclideanStandardSimplexClassGenerator.{u} ↔
      SimplexBoundarySphereFilling.{u} ∨
        integralHomologyClassOf 1 simplexBoundaryLiftedChain simplexBoundaryLiftedChain_boundary =
          -squareSphereFundamentalClass.{u} :=
  (euclideanStandardSimplexClassGenerator_iff_simplexBoundarySphereAlignment hg).trans
    simplexBoundarySphereAlignment_iff_filling_or_class_eq_neg

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/SimplexBoundaryFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/HurewiczOneAbelianization.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial Topology

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

theorem integralConstSimplex_face (n : ℕ) (x : X) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (integralConstSimplex (n + 1) x) =
      integralConstSimplex n x := by
  apply (integralSingularSimplexEquiv n X).injective
  apply ContinuousMap.ext
  intro t
  change (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
    ((TopCat.toSSet.obj (TopCat.of X)).δ i (integralConstSimplex (n + 1) x)) t = x
  rw [integralConstSimplex, TopCat.toSSetObjEquiv_δ_apply]
  rfl

theorem integralConstChain_two_boundary (x : X) :
    (integralSingularChains X).d 2 1 (integralConstChain 2 x) = integralConstChain 1 x := by
  have h := integralSimplexChain_boundary_two (X := X) (integralConstSimplex 2 x)
  simp only [integralConstChain] at h ⊢
  rw [h, integralConstSimplex_face, integralConstSimplex_face, integralConstSimplex_face]
  abel

theorem integralConstChain_one_boundary (x : X) :
    ∃ w : (integralSingularChains X).X 2,
      (integralSingularChains X).d 2 1 w = integralConstChain 1 x :=
  ⟨integralConstChain 2 x, integralConstChain_two_boundary x⟩

theorem integralPathChain_refl_eq_constChain (x : X) :
    integralPathChain (Path.refl x) = integralConstChain 1 x := by
  have h : integralPathSimplex (Path.refl x) = integralConstSimplex 1 x := by
    apply (integralSingularSimplexEquiv 1 X).injective
    apply ContinuousMap.ext
    intro t
    rw [integralPathSimplex_apply]
    rfl
  rw [integralPathChain, integralConstChain, h]

theorem stdSimplex_one_le_one (t : Convexity.StdSimplex ℝ (Fin 2)) : (t.weights 1 : ℝ) ≤ 1 := by
  have hsum : t.weights 0 + t.weights 1 = 1 := by simp
  have h0 : (0 : ℝ) ≤ t.weights 0 := t.weights_nonneg 0
  linarith

theorem squareAffineMap_one_apply_coe (P Q : Square) (t : Convexity.StdSimplex ℝ (Fin 2)) (i : Fin 2) :
    (squareAffineMap 1 ![P, Q] t i : ℝ) =
      (1 - t.weights 1) * (P i : ℝ) + t.weights 1 * (Q i : ℝ) := by
  have ht : t.weights 0 = 1 - t.weights 1 := by
    have h : t.weights 0 + t.weights 1 = 1 := by simp
    linarith
  fin_cases i <;>
    (rw [squareAffineMap_apply_coe, Fin.sum_univ_two, ht]
     simp)

theorem squareAffineMap_one_eq_squarePoint (P Q : Square) (t : Convexity.StdSimplex ℝ (Fin 2)) :
    squareAffineMap 1 ![P, Q] t =
      squarePoint
        ⟨(1 - t.weights 1) * (P 0 : ℝ) + t.weights 1 * (Q 0 : ℝ), by
          have hP := (P 0).property
          have hQ := (Q 0).property
          have ht1 := stdSimplex_one_le_one t
          have ht0 := t.weights_nonneg 1
          exact ⟨by nlinarith [hP.1, hQ.1, ht0, ht1],
            by nlinarith [hP.2, hQ.2, ht0, ht1]⟩⟩
        ⟨(1 - t.weights 1) * (P 1 : ℝ) + t.weights 1 * (Q 1 : ℝ), by
          have hP := (P 1).property
          have hQ := (Q 1).property
          have ht1 := stdSimplex_one_le_one t
          have ht0 := t.weights_nonneg 1
          exact ⟨by nlinarith [hP.1, hQ.1, ht0, ht1],
            by nlinarith [hP.2, hQ.2, ht0, ht1]⟩⟩ := by
  funext i
  apply Subtype.ext
  rw [squareAffineMap_one_apply_coe P Q t i]
  fin_cases i <;> rfl

theorem integralSimplexImageGen_squareSegment (f : C(Square, X)) (P Q : Square)
    (σ : integralSingularSimplex 1 X)
    (h : ∀ t : Convexity.StdSimplex ℝ (Fin 2), f (squareAffineMap 1 ![P, Q] t) =
      (integralSingularSimplexEquiv 1 X σ) t) :
    singularSimplexImageGen 1 f (squareAffineSimplex 1 ![P, Q]) = σ := by
  apply (integralSingularSimplexEquiv 1 X).injective
  rw [singularSimplexImageGen_apply_val, squareAffineSimplex_coe]
  apply ContinuousMap.ext
  intro t
  rw [ContinuousMap.comp_apply]
  exact h t

theorem integralPathChain_squareSegment (f : C(Square, X)) (P Q : Square)
    (σ : integralSingularSimplex 1 X)
    (h : ∀ t : Convexity.StdSimplex ℝ (Fin 2), f (squareAffineMap 1 ![P, Q] t) =
      (integralSingularSimplexEquiv 1 X σ) t) :
    integralSimplexChain 1 (singularSimplexImageGen 1 f (squareAffineSimplex 1 ![P, Q])) =
      integralSimplexChain 1 σ := by
  rw [integralSimplexImageGen_squareSegment f P Q σ h]

theorem singularChainImageGen_squareFundamentalChain_boundary (f : C(Square, X)) :
    (integralSingularChains X).d 2 1 (singularChainImageGen 2 f squareFundamentalChain) =
      integralSimplexChain 1 (singularSimplexImageGen 1 f (squareAffineSimplex 1
        ![squareEast, squareNorthEast])) -
      integralSimplexChain 1 (singularSimplexImageGen 1 f (squareAffineSimplex 1
        ![squareNorth, squareNorthEast])) +
      integralSimplexChain 1 (singularSimplexImageGen 1 f (squareAffineSimplex 1
        ![squareOrigin, squareEast])) -
      integralSimplexChain 1 (singularSimplexImageGen 1 f (squareAffineSimplex 1
        ![squareOrigin, squareNorth])) := by
  rw [singularChainImageGen_d_eq, squareFundamentalChain_boundary]
  simp only [map_sub, map_add, singularChainImageGen_simplex, squareSegmentChain]
  abel

def reverseSquareParam : C(Square, unitInterval) where
  toFun z := ⟨(z 0 : ℝ) * (1 - (z 1 : ℝ)), by
    have h0 := (z 0).property
    have h1 := (z 1).property
    exact ⟨by nlinarith [h0.1, h1.1, h1.2], by nlinarith [h0.2, h1.1, h1.2]⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp (continuous_apply 0)).mul
      (continuous_const.sub (continuous_subtype_val.comp (continuous_apply 1)))

def concatSquareParam : C(Square, unitInterval) where
  toFun z := ⟨(z 0 : ℝ) * (1 + (z 1 : ℝ)) / 2, by
    have h0 := (z 0).property
    have h1 := (z 1).property
    have hz1 : (1 : ℝ) + z 1 ≤ 2 := by linarith [h1.2]
    have hmul : (z 0 : ℝ) * (1 + (z 1 : ℝ)) ≤ 1 * 2 :=
      mul_le_mul h0.2 hz1 (by linarith [h1.1]) (by linarith [h0.1])
    exact ⟨by nlinarith [h0.1, h1.1], by linarith⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (((continuous_subtype_val.comp (continuous_apply 0)).mul
      (continuous_const.add (continuous_subtype_val.comp (continuous_apply 1)))).div_const 2)

def pathReverseSquare {a b : X} (p : Path a b) : C(Square, X) :=
  p.toContinuousMap.comp reverseSquareParam

def pathConcatSquare {a b c : X} (p : Path a b) (q : Path b c) : C(Square, X) :=
  (p.trans q).toContinuousMap.comp concatSquareParam

theorem reverseSquareParam_apply (z : Square) :
    reverseSquareParam z = ⟨(z 0 : ℝ) * (1 - (z 1 : ℝ)), by
      have h0 := (z 0).property
      have h1 := (z 1).property
      exact ⟨by nlinarith [h0.1, h1.1, h1.2], by nlinarith [h0.2, h1.1, h1.2]⟩⟩ := rfl

theorem pathReverseSquare_apply {a b : X} (p : Path a b) (z : Square) :
    pathReverseSquare p z = p (reverseSquareParam z) := rfl

theorem pathConcatSquare_apply {a b c : X} (p : Path a b) (q : Path b c) (z : Square) :
    pathConcatSquare p q z = (p.trans q) (concatSquareParam z) := rfl

theorem reverseSquareParam_squarePoint_zero (s : unitInterval) :
    reverseSquareParam (squarePoint s 0) = s := by
  apply Subtype.ext
  simp only [reverseSquareParam, ContinuousMap.coe_mk, squarePoint_zero, squarePoint_one]
  push_cast
  ring

theorem reverseSquareParam_squarePoint_one (s : unitInterval) :
    reverseSquareParam (squarePoint s 1) = 0 := by
  apply Subtype.ext
  simp only [reverseSquareParam, ContinuousMap.coe_mk, squarePoint_zero, squarePoint_one]
  push_cast
  ring

theorem reverseSquareParam_squarePoint_left (s : unitInterval) :
    reverseSquareParam (squarePoint 0 s) = 0 := by
  apply Subtype.ext
  simp only [reverseSquareParam, ContinuousMap.coe_mk, squarePoint_zero, squarePoint_one]
  push_cast
  ring

theorem reverseSquareParam_squarePoint_right (s : unitInterval) :
    reverseSquareParam (squarePoint 1 s) = ⟨1 - (s : ℝ), by
      have h := s.2
      exact ⟨by linarith [h.2], by linarith [h.1]⟩⟩ := by
  apply Subtype.ext
  simp only [reverseSquareParam, ContinuousMap.coe_mk, squarePoint_zero, squarePoint_one]
  push_cast
  ring

theorem concatSquareParam_squarePoint_bottom (s : unitInterval) :
    concatSquareParam (squarePoint s 0) = ⟨(s : ℝ) / 2, by
      have h := s.2
      exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩ := by
  apply Subtype.ext
  simp only [concatSquareParam, ContinuousMap.coe_mk, squarePoint_zero, squarePoint_one]
  push_cast
  ring

theorem concatSquareParam_squarePoint_top (s : unitInterval) :
    concatSquareParam (squarePoint s 1) = s := by
  apply Subtype.ext
  simp only [concatSquareParam, ContinuousMap.coe_mk, squarePoint_zero, squarePoint_one]
  push_cast
  ring

theorem concatSquareParam_squarePoint_left (s : unitInterval) :
    concatSquareParam (squarePoint 0 s) = 0 := by
  apply Subtype.ext
  simp only [concatSquareParam, ContinuousMap.coe_mk, squarePoint_zero, squarePoint_one]
  push_cast
  ring

theorem concatSquareParam_squarePoint_right (s : unitInterval) :
    concatSquareParam (squarePoint 1 s) = ⟨(1 + (s : ℝ)) / 2, by
      have h := s.2
      exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩ := by
  apply Subtype.ext
  simp only [concatSquareParam, ContinuousMap.coe_mk, squarePoint_zero, squarePoint_one]
  push_cast
  ring

def squareInterpCoord (P Q : Square) (t : Convexity.StdSimplex ℝ (Fin 2)) (i : Fin 2) : unitInterval :=
  ⟨(1 - t.weights 1) * (P i : ℝ) + t.weights 1 * (Q i : ℝ), by
    have hP := (P i).property
    have hQ := (Q i).property
    have ht1 := stdSimplex_one_le_one t
    have ht0 := t.weights_nonneg 1
    exact ⟨by nlinarith [hP.1, hQ.1, ht0, ht1], by nlinarith [hP.2, hQ.2, ht0, ht1]⟩⟩

theorem squareInterpCoord_apply_coe (P Q : Square) (t : Convexity.StdSimplex ℝ (Fin 2)) (i : Fin 2) :
    (squareInterpCoord P Q t i : ℝ) =
      (1 - t.weights 1) * (P i : ℝ) + t.weights 1 * (Q i : ℝ) := rfl

theorem squareAffineMap_one_eq_squarePoint_coord (P Q : Square) (t : Convexity.StdSimplex ℝ (Fin 2)) :
    squareAffineMap 1 ![P, Q] t =
      squarePoint (squareInterpCoord P Q t 0) (squareInterpCoord P Q t 1) := by
  rw [squareAffineMap_one_eq_squarePoint]
  rfl

theorem pathReverseSquare_bottom {a b : X} (p : Path a b) (s : unitInterval) :
    pathReverseSquare p (squarePoint s 0) = p s := by
  rw [pathReverseSquare_apply, reverseSquareParam_squarePoint_zero]

theorem pathReverseSquare_top {a b : X} (p : Path a b) (s : unitInterval) :
    pathReverseSquare p (squarePoint s 1) = p 0 := by
  rw [pathReverseSquare_apply, reverseSquareParam_squarePoint_one]

theorem pathReverseSquare_left {a b : X} (p : Path a b) (s : unitInterval) :
    pathReverseSquare p (squarePoint 0 s) = p 0 := by
  rw [pathReverseSquare_apply, reverseSquareParam_squarePoint_left]

theorem pathReverseSquare_right {a b : X} (p : Path a b) (s : unitInterval) :
    pathReverseSquare p (squarePoint 1 s) = p.symm s := by
  rw [pathReverseSquare_apply, reverseSquareParam_squarePoint_right]
  rfl

theorem pathConcatSquare_bottom {a b c : X} (p : Path a b) (q : Path b c) (s : unitInterval) :
    pathConcatSquare p q (squarePoint s 0) = p s := by
  rw [pathConcatSquare_apply, concatSquareParam_squarePoint_bottom, Path.trans_apply]
  split_ifs with h
  · congr 1
    apply Subtype.ext
    push_cast
    ring
  · exfalso
    apply h
    push_cast
    linarith [s.2.2]

theorem pathConcatSquare_top {a b c : X} (p : Path a b) (q : Path b c) (s : unitInterval) :
    pathConcatSquare p q (squarePoint s 1) = (p.trans q) s := by
  rw [pathConcatSquare_apply, concatSquareParam_squarePoint_top]

theorem pathConcatSquare_left {a b c : X} (p : Path a b) (q : Path b c) (s : unitInterval) :
    pathConcatSquare p q (squarePoint 0 s) = p 0 := by
  rw [pathConcatSquare_apply, concatSquareParam_squarePoint_left, Path.trans_apply]
  rw [dite_eq_left (by norm_num)]
  congr 1
  apply Subtype.ext
  push_cast
  ring

theorem pathConcatSquare_right {a b c : X} (p : Path a b) (q : Path b c) (s : unitInterval) :
    pathConcatSquare p q (squarePoint 1 s) = q s := by
  rw [pathConcatSquare_apply, concatSquareParam_squarePoint_right, Path.trans_apply]
  split_ifs with h
  · have hs : (s : ℝ) = 0 := by linarith [s.2.1, h]
    have hs' : s = 0 := Subtype.ext hs
    subst hs'
    refine (congrArg p ?_).trans (p.target.trans q.source.symm)
    apply Subtype.ext
    push_cast
    ring
  · congr 1
    apply Subtype.ext
    push_cast
    ring

theorem stdSimplexHomeomorphUnitInterval_coe (t : Convexity.StdSimplex ℝ (Fin 2)) :
    ((Convexity.StdSimplex.homeomorphI t : unitInterval) : ℝ) = t.weights 1 := rfl

theorem squareInterpCoord_origin_east_zero (t : Convexity.StdSimplex ℝ (Fin 2)) :
    squareInterpCoord squareOrigin squareEast t 0 = Convexity.StdSimplex.homeomorphI t := by
  apply Subtype.ext
  simp only [squareInterpCoord, Subtype.coe_mk, squareOrigin, squareEast, squarePoint_zero,
    stdSimplexHomeomorphUnitInterval_coe]
  push_cast
  ring

theorem squareInterpCoord_origin_east_one (t : Convexity.StdSimplex ℝ (Fin 2)) :
    squareInterpCoord squareOrigin squareEast t 1 = 0 := by
  apply Subtype.ext
  simp only [squareInterpCoord, Subtype.coe_mk, squareOrigin, squareEast, squarePoint_one]
  push_cast
  ring

theorem squareInterpCoord_east_northEast_zero (t : Convexity.StdSimplex ℝ (Fin 2)) :
    squareInterpCoord squareEast squareNorthEast t 0 = 1 := by
  apply Subtype.ext
  simp only [squareInterpCoord, Subtype.coe_mk, squareEast, squareNorthEast, squarePoint_zero,
    ]
  push_cast
  ring

theorem squareInterpCoord_east_northEast_one (t : Convexity.StdSimplex ℝ (Fin 2)) :
    squareInterpCoord squareEast squareNorthEast t 1 = Convexity.StdSimplex.homeomorphI t := by
  apply Subtype.ext
  simp only [squareInterpCoord, Subtype.coe_mk, squareEast, squareNorthEast, squarePoint_one,
    stdSimplexHomeomorphUnitInterval_coe]
  push_cast
  ring

theorem squareInterpCoord_north_northEast_zero (t : Convexity.StdSimplex ℝ (Fin 2)) :
    squareInterpCoord squareNorth squareNorthEast t 0 = Convexity.StdSimplex.homeomorphI t := by
  apply Subtype.ext
  simp only [squareInterpCoord, Subtype.coe_mk, squareNorth, squareNorthEast, squarePoint_zero,
    stdSimplexHomeomorphUnitInterval_coe]
  push_cast
  ring

theorem squareInterpCoord_north_northEast_one (t : Convexity.StdSimplex ℝ (Fin 2)) :
    squareInterpCoord squareNorth squareNorthEast t 1 = 1 := by
  apply Subtype.ext
  simp only [squareInterpCoord, Subtype.coe_mk, squareNorth, squareNorthEast, squarePoint_one]
  push_cast
  ring

theorem squareInterpCoord_origin_north_zero (t : Convexity.StdSimplex ℝ (Fin 2)) :
    squareInterpCoord squareOrigin squareNorth t 0 = 0 := by
  apply Subtype.ext
  simp only [squareInterpCoord, Subtype.coe_mk, squareOrigin, squareNorth, squarePoint_zero]
  push_cast
  ring

theorem squareInterpCoord_origin_north_one (t : Convexity.StdSimplex ℝ (Fin 2)) :
    squareInterpCoord squareOrigin squareNorth t 1 = Convexity.StdSimplex.homeomorphI t := by
  apply Subtype.ext
  simp only [squareInterpCoord, Subtype.coe_mk, squareOrigin, squareNorth, squarePoint_one,
    stdSimplexHomeomorphUnitInterval_coe]
  push_cast
  ring

theorem pathReverseSquare_edge_bottom {a b : X} (p : Path a b) :
    ∀ t : Convexity.StdSimplex ℝ (Fin 2),
      pathReverseSquare p (squareAffineMap 1 ![squareOrigin, squareEast] t) =
        p (Convexity.StdSimplex.homeomorphI t) := by
  intro t
  rw [squareAffineMap_one_eq_squarePoint_coord, squareInterpCoord_origin_east_zero,
    squareInterpCoord_origin_east_one]
  exact pathReverseSquare_bottom p _

theorem pathReverseSquare_edge_right {a b : X} (p : Path a b) :
    ∀ t : Convexity.StdSimplex ℝ (Fin 2),
      pathReverseSquare p (squareAffineMap 1 ![squareEast, squareNorthEast] t) =
        p.symm (Convexity.StdSimplex.homeomorphI t) := by
  intro t
  rw [squareAffineMap_one_eq_squarePoint_coord, squareInterpCoord_east_northEast_zero,
    squareInterpCoord_east_northEast_one]
  exact pathReverseSquare_right p _

theorem pathReverseSquare_edge_top {a b : X} (p : Path a b) :
    ∀ t : Convexity.StdSimplex ℝ (Fin 2),
      pathReverseSquare p (squareAffineMap 1 ![squareNorth, squareNorthEast] t) =
        (Path.refl a) (Convexity.StdSimplex.homeomorphI t) := by
  intro t
  rw [squareAffineMap_one_eq_squarePoint_coord, squareInterpCoord_north_northEast_zero,
    squareInterpCoord_north_northEast_one]
  exact (pathReverseSquare_top p _).trans (Path.source p)

theorem pathReverseSquare_edge_left {a b : X} (p : Path a b) :
    ∀ t : Convexity.StdSimplex ℝ (Fin 2),
      pathReverseSquare p (squareAffineMap 1 ![squareOrigin, squareNorth] t) =
        (Path.refl a) (Convexity.StdSimplex.homeomorphI t) := by
  intro t
  rw [squareAffineMap_one_eq_squarePoint_coord, squareInterpCoord_origin_north_zero,
    squareInterpCoord_origin_north_one]
  exact (pathReverseSquare_left p _).trans (Path.source p)

theorem pathConcatSquare_edge_bottom {a b c : X} (p : Path a b) (q : Path b c) :
    ∀ t : Convexity.StdSimplex ℝ (Fin 2),
      pathConcatSquare p q (squareAffineMap 1 ![squareOrigin, squareEast] t) =
        p (Convexity.StdSimplex.homeomorphI t) := by
  intro t
  rw [squareAffineMap_one_eq_squarePoint_coord, squareInterpCoord_origin_east_zero,
    squareInterpCoord_origin_east_one]
  exact pathConcatSquare_bottom p q _

theorem pathConcatSquare_edge_right {a b c : X} (p : Path a b) (q : Path b c) :
    ∀ t : Convexity.StdSimplex ℝ (Fin 2),
      pathConcatSquare p q (squareAffineMap 1 ![squareEast, squareNorthEast] t) =
        q (Convexity.StdSimplex.homeomorphI t) := by
  intro t
  rw [squareAffineMap_one_eq_squarePoint_coord, squareInterpCoord_east_northEast_zero,
    squareInterpCoord_east_northEast_one]
  exact pathConcatSquare_right p q _

theorem pathConcatSquare_edge_top {a b c : X} (p : Path a b) (q : Path b c) :
    ∀ t : Convexity.StdSimplex ℝ (Fin 2),
      pathConcatSquare p q (squareAffineMap 1 ![squareNorth, squareNorthEast] t) =
        (p.trans q) (Convexity.StdSimplex.homeomorphI t) := by
  intro t
  rw [squareAffineMap_one_eq_squarePoint_coord, squareInterpCoord_north_northEast_zero,
    squareInterpCoord_north_northEast_one]
  exact pathConcatSquare_top p q _

theorem pathConcatSquare_edge_left {a b c : X} (p : Path a b) (q : Path b c) :
    ∀ t : Convexity.StdSimplex ℝ (Fin 2),
      pathConcatSquare p q (squareAffineMap 1 ![squareOrigin, squareNorth] t) =
        (Path.refl a) (Convexity.StdSimplex.homeomorphI t) := by
  intro t
  rw [squareAffineMap_one_eq_squarePoint_coord, squareInterpCoord_origin_north_zero,
    squareInterpCoord_origin_north_one]
  exact (pathConcatSquare_left p q _).trans (Path.source p)

theorem pathReverseSquare_boundary {a b : X} (p : Path a b) :
    (integralSingularChains X).d 2 1 (singularChainImageGen 2 (pathReverseSquare p)
      squareFundamentalChain) =
      integralPathChain p.symm - integralConstChain 1 a +
        integralPathChain p - integralConstChain 1 a := by
  have h₁ := integralPathChain_squareSegment (pathReverseSquare p) squareEast squareNorthEast
    (integralPathSimplex p.symm) (by
      intro t
      rw [integralPathSimplex_apply]
      exact pathReverseSquare_edge_right p t)
  have h₂ := integralPathChain_squareSegment (pathReverseSquare p) squareNorth squareNorthEast
    (integralConstSimplex 1 a) (by
      intro t
      simpa [integralConstSimplex] using pathReverseSquare_edge_top p t)
  have h₃ := integralPathChain_squareSegment (pathReverseSquare p) squareOrigin squareEast
    (integralPathSimplex p) (by
      intro t
      rw [integralPathSimplex_apply]
      exact pathReverseSquare_edge_bottom p t)
  have h₄ := integralPathChain_squareSegment (pathReverseSquare p) squareOrigin squareNorth
    (integralConstSimplex 1 a) (by
      intro t
      simpa [integralConstSimplex] using pathReverseSquare_edge_left p t)
  rw [singularChainImageGen_squareFundamentalChain_boundary, h₁, h₂, h₃, h₄]
  rfl

theorem pathConcatSquare_boundary {a b c : X} (p : Path a b) (q : Path b c) :
    (integralSingularChains X).d 2 1 (singularChainImageGen 2 (pathConcatSquare p q)
      squareFundamentalChain) =
      integralPathChain q - integralPathChain (p.trans q) +
        integralPathChain p - integralConstChain 1 a := by
  have h₁ := integralPathChain_squareSegment (pathConcatSquare p q) squareEast squareNorthEast
    (integralPathSimplex q) (by
      intro t
      rw [integralPathSimplex_apply]
      exact pathConcatSquare_edge_right p q t)
  have h₂ := integralPathChain_squareSegment (pathConcatSquare p q) squareNorth squareNorthEast
    (integralPathSimplex (p.trans q)) (by
      intro t
      rw [integralPathSimplex_apply]
      exact pathConcatSquare_edge_top p q t)
  have h₃ := integralPathChain_squareSegment (pathConcatSquare p q) squareOrigin squareEast
    (integralPathSimplex p) (by
      intro t
      rw [integralPathSimplex_apply]
      exact pathConcatSquare_edge_bottom p q t)
  have h₄ := integralPathChain_squareSegment (pathConcatSquare p q) squareOrigin squareNorth
    (integralConstSimplex 1 a) (by
      intro t
      simpa [integralConstSimplex] using pathConcatSquare_edge_left p q t)
  rw [singularChainImageGen_squareFundamentalChain_boundary, h₁, h₂, h₃, h₄]
  rfl

theorem exists_integralPathChain_trans_sub_mem_range {a b c : X} (p : Path a b) (q : Path b c) :
    ∃ w : (integralSingularChains X).X 2,
      (integralSingularChains X).d 2 1 w = integralPathChain (p.trans q) -
        integralPathChain p - integralPathChain q := by
  refine ⟨-(singularChainImageGen 2 (pathConcatSquare p q) squareFundamentalChain) -
    integralConstChain 2 a, ?_⟩
  rw [map_sub, map_neg, pathConcatSquare_boundary p q, integralConstChain_two_boundary]
  abel

theorem exists_integralPathChain_add_symm_mem_range {a b : X} (p : Path a b) :
    ∃ w : (integralSingularChains X).X 2,
      (integralSingularChains X).d 2 1 w = integralPathChain p + integralPathChain p.symm := by
  refine ⟨singularChainImageGen 2 (pathReverseSquare p) squareFundamentalChain +
    (2 : ℤ) • integralConstChain 2 a, ?_⟩
  rw [map_add, map_zsmul, pathReverseSquare_boundary p, integralConstChain_two_boundary]
  abel

theorem integralSingularCycleClass_add (n : ℕ) (z w : integralSingularCycles n X) :
    integralSingularCycleClass n X (z + w) =
      integralSingularCycleClass n X z + integralSingularCycleClass n X w := by
  rw [integralSingularCycleClass, integralSingularCycleClass, integralSingularCycleClass]
  rw [show Submodule.Quotient.mk (z + w) = Submodule.Quotient.mk z + Submodule.Quotient.mk w
    from map_add (Submodule.mkQ _) z w]
  exact map_add _ _ _

theorem integralSingularCycleClass_zsmul (n : ℕ) (k : ℤ) (z : integralSingularCycles n X) :
    integralSingularCycleClass n X (k • z) = k • integralSingularCycleClass n X z := by
  rw [integralSingularCycleClass, integralSingularCycleClass]
  rw [show Submodule.Quotient.mk (k • z) = k • Submodule.Quotient.mk z
    from map_zsmul (Submodule.mkQ _) k z]
  exact map_zsmul _ k _

theorem integralSingularCycleClass_eq_of_sub_mem_range (n : ℕ) (z w : integralSingularCycles n X)
    (h : ((z : (integralSingularChains X).X (n + 1)) -
        (w : (integralSingularChains X).X (n + 1))) ∈
      LinearMap.range ((integralSingularChains X).d (n + 2) (n + 1)).hom) :
    integralSingularCycleClass n X z = integralSingularCycleClass n X w := by
  obtain ⟨c, hc⟩ := h
  have hzw : z - w = integralSingularBoundaryToCycles n X c := by
    apply Subtype.ext
    change ((z : (integralSingularChains X).X (n + 1)) -
      (w : (integralSingularChains X).X (n + 1))) = (integralSingularBoundaryToCycles n X c :
        (integralSingularChains X).X (n + 1))
    rw [integralSingularBoundaryToCycles_coe]
    exact hc.symm
  have hz : z = w + integralSingularBoundaryToCycles n X c := by
    rw [← hzw]
    abel
  rw [hz, integralSingularCycleClass_add, integralSingularCycleClass_boundary, add_zero]

theorem integralPathChain_cycle {x : X} (γ : Path x x) :
    (integralSingularChains X).d 1 0 (integralPathChain γ) = 0 := by
  rw [integralPathChain_boundary, sub_self]

def integralPathLoopClass {x : X} (γ : Path x x) : integralSingularHomology 1 X :=
  integralSingularCycleClass 0 X ⟨integralPathChain γ, integralPathChain_cycle γ⟩

theorem integralPathLoopClass_trans {x : X} (γ δ : Path x x) :
    integralPathLoopClass (γ.trans δ) =
      integralPathLoopClass γ + integralPathLoopClass δ := by
  obtain ⟨w, hw⟩ := exists_integralPathChain_trans_sub_mem_range γ δ
  have hdiff : (integralSingularChains X).d 2 1 w = integralPathChain (γ.trans δ) -
      (integralPathChain γ + integralPathChain δ) := by
    rw [hw]
    abel
  have hsum : (integralSingularChains X).d 1 0
      (integralPathChain γ + integralPathChain δ) = 0 := by
    rw [map_add, integralPathChain_cycle, integralPathChain_cycle, add_zero]
  have hkey := integralSingularCycleClass_eq_of_sub_mem_range 0
    ⟨integralPathChain (γ.trans δ), integralPathChain_cycle (γ.trans δ)⟩
    ⟨integralPathChain γ + integralPathChain δ, hsum⟩ ⟨w, hdiff⟩
  have hz : (⟨integralPathChain γ + integralPathChain δ, hsum⟩ : integralSingularCycles 0 X) =
      (⟨integralPathChain γ, integralPathChain_cycle γ⟩ : integralSingularCycles 0 X) +
        ⟨integralPathChain δ, integralPathChain_cycle δ⟩ := Subtype.ext rfl
  rw [hz, integralSingularCycleClass_add] at hkey
  exact hkey

def simplexSourceVertex (σ : integralSingularSimplex 1 X) : X :=
  TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)

def simplexTargetVertex (σ : integralSingularSimplex 1 X) : X :=
  TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)

theorem integralVertexChain_eq_zero_simplex (x : X) :
    integralVertexChain x = integralSimplexChain 0 (TopCat.toSSetObj₀Equiv.symm x) := by
  unfold integralVertexChain
  rfl

def integralSourceVertexMap :
    (integralSingularChains X).X 1 →ₗ[ℤ] (integralSingularChains X).X 0 :=
  (integralSingularChainBasis 1 X).constr (M' := (integralSingularChains X).X 0) ℕ
    (fun σ => integralVertexChain (simplexSourceVertex σ))

def integralTargetVertexMap :
    (integralSingularChains X).X 1 →ₗ[ℤ] (integralSingularChains X).X 0 :=
  (integralSingularChainBasis 1 X).constr (M' := (integralSingularChains X).X 0) ℕ
    (fun σ => integralVertexChain (simplexTargetVertex σ))

theorem integralSourceVertexMap_simplex (σ : integralSingularSimplex 1 X) :
    integralSourceVertexMap (integralSimplexChain 1 σ) =
      integralVertexChain (simplexSourceVertex σ) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 1 X).constr_basis ℕ _ σ

theorem integralTargetVertexMap_simplex (σ : integralSingularSimplex 1 X) :
    integralTargetVertexMap (integralSimplexChain 1 σ) =
      integralVertexChain (simplexTargetVertex σ) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 1 X).constr_basis ℕ _ σ

theorem integralTargetVertexMap_sub_sourceVertexMap :
    integralTargetVertexMap - integralSourceVertexMap =
      ((integralSingularChains X).d 1 0).hom := by
  apply (integralSingularChainBasis 1 X).ext
  intro σ
  rw [integralSingularChainBasis_apply, LinearMap.sub_apply, integralTargetVertexMap_simplex,
    integralSourceVertexMap_simplex, integralSimplexChain_boundary_one,
    integralSimplexChain_zero_vertex, integralSimplexChain_zero_vertex]
  simp only [simplexTargetVertex, simplexSourceVertex]

def integralReversedPathCone [PathConnectedSpace X] (x : X) :
    (integralSingularChains X).X 0 →ₗ[ℤ] (integralSingularChains X).X 1 :=
  (integralSingularChainBasis 0 X).constr (M' := (integralSingularChains X).X 1) ℕ
    (fun σ => integralPathChain (PathConnectedSpace.somePath x (TopCat.toSSetObj₀Equiv σ)).symm)

theorem integralReversedPathCone_simplex [PathConnectedSpace X] (x : X)
    (σ : integralSingularSimplex 0 X) :
    integralReversedPathCone x (integralSimplexChain 0 σ) =
      integralPathChain (PathConnectedSpace.somePath x (TopCat.toSSetObj₀Equiv σ)).symm := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 0 X).constr_basis ℕ _ σ

def pathLoopOfSimplex [PathConnectedSpace X] (x : X) (σ : integralSingularSimplex 1 X) :
    Path x x :=
  (PathConnectedSpace.somePath x (simplexSourceVertex σ)).trans
    ((integralSimplexPath σ).trans (PathConnectedSpace.somePath x (simplexTargetVertex σ)).symm)

noncomputable def integralPathConeNullHomology [PathConnectedSpace X] (x : X)
    (σ : integralSingularSimplex 0 X) : (integralSingularChains X).X 2 :=
  Classical.choose (exists_integralPathChain_add_symm_mem_range
    (PathConnectedSpace.somePath x (TopCat.toSSetObj₀Equiv σ)))

theorem integralPathConeNullHomology_spec [PathConnectedSpace X] (x : X)
    (σ : integralSingularSimplex 0 X) :
    (integralSingularChains X).d 2 1 (integralPathConeNullHomology x σ) =
      integralPathChain (PathConnectedSpace.somePath x (TopCat.toSSetObj₀Equiv σ)) +
        integralPathChain (PathConnectedSpace.somePath x (TopCat.toSSetObj₀Equiv σ)).symm :=
  Classical.choose_spec (exists_integralPathChain_add_symm_mem_range
    (PathConnectedSpace.somePath x (TopCat.toSSetObj₀Equiv σ)))

def integralPathConeNullHomotopy [PathConnectedSpace X] (x : X) :
    (integralSingularChains X).X 0 →ₗ[ℤ] (integralSingularChains X).X 2 :=
  (integralSingularChainBasis 0 X).constr (M' := (integralSingularChains X).X 2) ℕ
    (fun σ => integralPathConeNullHomology x σ)

theorem integralPathConeNullHomotopy_simplex [PathConnectedSpace X] (x : X)
    (σ : integralSingularSimplex 0 X) :
    integralPathConeNullHomotopy x (integralSimplexChain 0 σ) =
      integralPathConeNullHomology x σ := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 0 X).constr_basis ℕ _ σ

theorem integralPathCone_equation [PathConnectedSpace X] (x : X) :
    ((integralSingularChains X).d 2 1).hom.comp (integralPathConeNullHomotopy x) =
      integralVertexPathCone x + integralReversedPathCone x := by
  apply (integralSingularChainBasis 0 X).ext
  intro σ
  rw [integralSingularChainBasis_apply, LinearMap.comp_apply, integralPathConeNullHomotopy_simplex,
    integralPathConeNullHomology_spec, LinearMap.add_apply, integralVertexPathCone_simplex,
    integralReversedPathCone_simplex]

def integralPathLoopChainMap [PathConnectedSpace X] (x : X) :
    (integralSingularChains X).X 1 →ₗ[ℤ] (integralSingularChains X).X 1 :=
  (integralSingularChainBasis 1 X).constr (M' := (integralSingularChains X).X 1) ℕ
    (fun σ => integralPathChain (pathLoopOfSimplex x σ))

theorem integralPathLoopChainMap_simplex [PathConnectedSpace X] (x : X)
    (σ : integralSingularSimplex 1 X) :
    integralPathLoopChainMap x (integralSimplexChain 1 σ) =
      integralPathChain (pathLoopOfSimplex x σ) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 1 X).constr_basis ℕ _ σ

theorem integralSourceVertexMap_eq_targetVertexMap_of_cycle
    (z : integralSingularCycles 0 X) :
    integralSourceVertexMap (z : (integralSingularChains X).X 1) =
      integralTargetVertexMap (z : (integralSingularChains X).X 1) := by
  have h := LinearMap.congr_fun integralTargetVertexMap_sub_sourceVertexMap
    (z : (integralSingularChains X).X 1)
  rw [LinearMap.sub_apply] at h
  have hz : (integralSingularChains X).d 1 0 (z : (integralSingularChains X).X 1) = 0 := z.property
  rw [hz, sub_eq_zero] at h
  exact h.symm

def HurewiczOneLoopGeneration (x : X) : Prop :=
  ∀ y : integralSingularHomology 1 X,
    y ∈ Submodule.span ℤ (Set.range (fun γ : Path x x => integralPathLoopClass γ))

def HurewiczOneVertexPairing [PathConnectedSpace X] (x : X) : Prop :=
  ∀ z : integralSingularCycles 0 X,
    ((z : (integralSingularChains X).X 1) -
      integralPathLoopChainMap x (z : (integralSingularChains X).X 1)) ∈
      LinearMap.range ((integralSingularChains X).d 2 1).hom

def HurewiczOneMultiplicative (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (c : integralSingularHomology (0 + 1) (liftedHomotopySphere.{u} 0))
    (_ : IsSphereHomologyGenerator 0 c) (a b : HomotopyGroup (Fin 1) X x),
    sphereHurewicz 0 x c (a * b) = sphereHurewicz 0 x c a + sphereHurewicz 0 x c b

def HurewiczOneKernel (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (c : integralSingularHomology (0 + 1) (liftedHomotopySphere.{u} 0))
    (_ : IsSphereHomologyGenerator 0 c) (a : HomotopyGroup (Fin 1) X x),
    sphereHurewicz 0 x c a = 0 → a ∈ commutator (HomotopyGroup (Fin 1) X x)

theorem hurewiczOneLoopGeneration_punit (x : PUnit.{u + 1}) : HurewiczOneLoopGeneration x := by
  have hsub : Subsingleton (integralSingularHomology 1 (PUnit.{u + 1})) :=
    integralSingularHomology_subsingleton_of_contractible (X := PUnit.{u + 1}) 1 (by omega)
  intro y
  rw [@Subsingleton.elim _ hsub y 0]
  exact Submodule.zero_mem _

noncomputable def abelianizationEquivOfSurjectiveKerEqCommutator {G : Type*} [Group G]
    {A : Type*} [CommGroup A] (f : G →* A) (hsurj : Function.Surjective f)
    (hker : f.ker = commutator G) : Group.Abelianization G ≃* A :=
  QuotientGroup.liftEquiv (commutator G) hsurj hker.symm

def hurewiczSphereMonoidHom (x : X)
    (c : integralSingularHomology (0 + 1) (liftedHomotopySphere.{u} 0))
    (hmul : ∀ a b : HomotopyGroup (Fin 1) X x,
      sphereHurewicz 0 x c (a * b) = sphereHurewicz 0 x c a + sphereHurewicz 0 x c b) :
    HomotopyGroup (Fin 1) X x →* Multiplicative (integralSingularHomology 1 X) where
  toFun a := Multiplicative.ofAdd (sphereHurewicz 0 x c a)
  map_one' := by rw [sphereHurewicz_one]; rfl
  map_mul' a b := by rw [hmul]; rfl

theorem abelianizationHomotopyGroupOne_equiv_of_hurewiczOne (x : X)
    (c : integralSingularHomology (0 + 1) (liftedHomotopySphere.{u} 0))
    (hmul : ∀ a b : HomotopyGroup (Fin 1) X x,
      sphereHurewicz 0 x c (a * b) = sphereHurewicz 0 x c a + sphereHurewicz 0 x c b)
    (hsurj : Function.Surjective (sphereHurewicz 0 x c))
    (hker : ∀ a : HomotopyGroup (Fin 1) X x, sphereHurewicz 0 x c a = 0 →
      a ∈ commutator (HomotopyGroup (Fin 1) X x)) :
    Nonempty (Group.Abelianization (HomotopyGroup (Fin 1) X x) ≃*
      Multiplicative (integralSingularHomology 1 X)) := by
  refine ⟨abelianizationEquivOfSurjectiveKerEqCommutator
    (hurewiczSphereMonoidHom x c hmul) ?_ ?_⟩
  · intro y
    obtain ⟨a, ha⟩ := hsurj (Multiplicative.toAdd y)
    exact ⟨a, by simpa [hurewiczSphereMonoidHom] using congrArg Multiplicative.ofAdd ha⟩
  · refine le_antisymm ?_ (Abelianization.commutator_subset_ker _)
    intro a ha
    rw [MonoidHom.mem_ker] at ha
    exact hker a (by simpa [hurewiczSphereMonoidHom] using ha)


end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/HurewiczOneAbelianization.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/HurewiczOnePathLoopBridge.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial Topology

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]
variable {Y : Type u} [TopologicalSpace Y]

theorem integralHomologyClass_eq_integralSingularCycleClass (n : ℕ)
    (c : (integralSingularChains X).X (n + 1))
    (hc : (integralSingularChains X).d (n + 1) n c = 0) :
    integralHomologyClass n c hc = integralSingularCycleClass n X ⟨c, hc⟩ := by
  let K := integralSingularChains X
  let x : (K.sc (n + 1)).cycles :=
    K.liftCycles (integralChainHom (n + 1) c) n ((ComplexShape.down ℕ).next_eq' (by rfl))
      (by rw [integralChainHom_d n c, hc, integralChainHom_zero]) (ULift.up 1)
  have hx : K.homologyπ (n + 1) x = integralHomologyClass n c hc := rfl
  have hcomp : (integralSingularHomologyCycleEquiv n X) (integralHomologyClass n c hc) =
      Submodule.Quotient.mk (⟨c, hc⟩ : integralSingularCycles n X) := by
    rw [← hx]
    change (K.sc' (n + 2) (n + 1) n).moduleCatHomologyIso.hom
        ((K.homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp)).hom (K.homologyπ (n + 1) x)) =
      Submodule.Quotient.mk (⟨c, hc⟩ : integralSingularCycles n X)
    have h1 : (K.homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp)).hom (K.homologyπ (n + 1) x) =
        (K.sc' (n + 2) (n + 1) n).homologyπ
          ((K.cyclesIsoSc' (n + 2) (n + 1) n (by simp) (by simp)).hom x) := by
      have h := congrArg ModuleCat.Hom.hom
        (HomologicalComplex.π_homologyIsoSc'_hom K (n + 2) (n + 1) n (by simp) (by simp))
      simp only [ModuleCat.hom_comp] at h
      exact LinearMap.congr_fun h x
    rw [h1]
    set y := (K.cyclesIsoSc' (n + 2) (n + 1) n (by simp) (by simp)).hom x
    have h2 : (K.sc' (n + 2) (n + 1) n).moduleCatHomologyIso.hom
          ((K.sc' (n + 2) (n + 1) n).homologyπ y) =
        (K.sc' (n + 2) (n + 1) n).moduleCatLeftHomologyData.π
          ((K.sc' (n + 2) (n + 1) n).moduleCatCyclesIso.hom y) := by
      have h := congrArg ModuleCat.Hom.hom
        (ShortComplex.π_moduleCatCyclesIso_hom (K.sc' (n + 2) (n + 1) n))
      simp only [ModuleCat.hom_comp] at h
      exact LinearMap.congr_fun h y
    rw [h2]
    have hy : (K.sc' (n + 2) (n + 1) n).moduleCatCyclesIso.hom y =
        (⟨c, hc⟩ : integralSingularCycles n X) := by
      apply Subtype.ext
      rw [moduleCatCyclesIso_hom_val]
      have hi : (K.sc' (n + 2) (n + 1) n).iCycles y = K.iCycles (n + 1) x := by
        have h := congrArg ModuleCat.Hom.hom
          (HomologicalComplex.cyclesIsoSc'_hom_iCycles K (n + 2) (n + 1) n (by simp) (by simp))
        simp only [ModuleCat.hom_comp] at h
        exact LinearMap.congr_fun h x
      rw [hi]
      have hli := congrArg ModuleCat.Hom.hom
        (HomologicalComplex.liftCycles_i K (integralChainHom (n + 1) c) n
          ((ComplexShape.down ℕ).next_eq' (by rfl))
          (by rw [integralChainHom_d n c, hc, integralChainHom_zero]))
      simp only [ModuleCat.hom_comp] at hli
      have hli2 := LinearMap.congr_fun hli (ULift.up 1)
      rw [integralChainHom_apply_one] at hli2
      exact hli2
    rw [hy]
    rfl
  exact (AddEquiv.eq_symm_apply (integralSingularHomologyCycleEquiv n X)).mpr hcomp

theorem integralPathSimplex_map (f : C(X, Y)) {x y : X} (p : Path x y) :
    integralPathSimplex (p.map f.continuous) =
      singularSimplexImageGen 1 f (integralPathSimplex p) := by
  apply (integralSingularSimplexEquiv 1 Y).injective
  apply ContinuousMap.ext
  intro q
  simp only [singularSimplexImageGen_apply_val, ContinuousMap.comp_apply,
    integralPathSimplex_apply]
  rfl

theorem integralPathChain_map_eq_singularChainImageGen (f : C(X, Y)) {x y : X} (p : Path x y) :
    integralPathChain (p.map f.continuous) =
      singularChainImageGen 1 f (integralPathChain p) := by
  rw [integralPathChain, integralPathChain, integralPathSimplex_map, singularChainImageGen_simplex]


def circleSphereLoop :
    Path (ULift.up (cubeSphereBasepoint 0) : liftedHomotopySphere.{u} 0)
      (ULift.up (cubeSphereBasepoint 0) : liftedHomotopySphere.{u} 0) where
  toFun t := ULift.up (cubeSphereProjection 0 (fun _ : Fin 1 => t))
  continuous_toFun := continuous_uliftUp.comp ((cubeSphereProjection 0).continuous.comp
    (continuous_pi (fun _ => continuous_id)))
  source' := by
    rw [cubeSphereProjection_boundary 0 (fun _ : Fin 1 => 0) ⟨default, Or.inl rfl⟩]
  target' := by
    rw [cubeSphereProjection_boundary 0 (fun _ : Fin 1 => 1) ⟨default, Or.inr rfl⟩]

theorem circleSphereLoop_apply (t : unitInterval) :
    circleSphereLoop t = ULift.up (cubeSphereProjection 0 (fun _ : Fin 1 => t)) := rfl

def circleSphereFundamentalChain : (integralSingularChains (liftedHomotopySphere.{u} 0)).X 1 :=
  integralPathChain circleSphereLoop

theorem circleSphereFundamentalChain_boundary :
    (integralSingularChains (liftedHomotopySphere.{u} 0)).d 1 0 circleSphereFundamentalChain =
      0 :=
  integralPathChain_cycle circleSphereLoop

def circleSphereFundamentalClass : integralSingularHomology 1 (liftedHomotopySphere.{u} 0) :=
  integralPathLoopClass circleSphereLoop

theorem integralPathLoopClass_eq_integralHomologyClass {x : X} (p : Path x x) :
    integralPathLoopClass p =
      integralHomologyClass 0 (integralPathChain p) (integralPathChain_cycle p) := by
  rw [integralPathLoopClass,
    ← integralHomologyClass_eq_integralSingularCycleClass 0 (integralPathChain p)]

theorem circleSphereFundamentalClass_eq_integralHomologyClass :
    circleSphereFundamentalClass = integralHomologyClass 0 circleSphereFundamentalChain
      circleSphereFundamentalChain_boundary := by
  rw [show circleSphereFundamentalClass = integralHomologyClass 0
      (integralPathChain circleSphereLoop) (integralPathChain_cycle circleSphereLoop) from
    integralPathLoopClass_eq_integralHomologyClass circleSphereLoop]
  exact integralHomologyClass_congr rfl

private theorem circleSphereLoop_map_apply (x : X) (Γ : GenLoop (Fin 1) X x) (t : unitInterval) :
    (circleSphereLoop.map ((genLoopSphereHomeomorph 0 x Γ).val.comp
        (liftedHomotopySphereDown 0)).continuous) t = (genLoopEquivOfUnique (Fin 1) Γ) t := by
  rw [Path.map_coe, Function.comp_apply, circleSphereLoop_apply]
  exact genLoopSphereHomeomorph_projection 0 x Γ (fun _ : Fin 1 => t)

private theorem circleSphereLoop_map_pathChain (x : X) (Γ : GenLoop (Fin 1) X x) :
    integralPathChain (circleSphereLoop.map ((genLoopSphereHomeomorph 0 x Γ).val.comp
        (liftedHomotopySphereDown 0)).continuous) =
      integralPathChain (genLoopEquivOfUnique (Fin 1) Γ) := by
  unfold integralPathChain
  apply congrArg (integralSimplexChain 1)
  apply (integralSingularSimplexEquiv 1 X).injective
  apply ContinuousMap.ext
  intro q
  rw [integralPathSimplex_apply, integralPathSimplex_apply, circleSphereLoop_map_apply]

theorem sphereHurewicz_circleSphereFundamentalClass_mk (x : X) (Γ : GenLoop (Fin 1) X x) :
    sphereHurewicz 0 x circleSphereFundamentalClass (Quotient.mk _ Γ) =
      integralPathLoopClass (genLoopEquivOfUnique (Fin 1) Γ) := by
  rw [sphereHurewicz_mk, circleSphereFundamentalClass_eq_integralHomologyClass,
    integralPathLoopClass_eq_integralHomologyClass, integralSingularHomologyMap_integralHomologyClass]
  apply integralHomologyClass_congr
  rw [integralSingularChainMap_apply_eq_singularChainImageGen, circleSphereFundamentalChain,
    ← integralPathChain_map_eq_singularChainImageGen, circleSphereLoop_map_pathChain]

theorem sphereHurewicz_circleSphereFundamentalClass_transAt (x : X)
    (Γ Δ : GenLoop (Fin 1) X x) :
    sphereHurewicz 0 x circleSphereFundamentalClass
        (Quotient.mk _ (GenLoop.transAt default Δ Γ)) =
      sphereHurewicz 0 x circleSphereFundamentalClass (Quotient.mk _ Γ) +
        sphereHurewicz 0 x circleSphereFundamentalClass (Quotient.mk _ Δ) := by
  rw [sphereHurewicz_circleSphereFundamentalClass_mk x (GenLoop.transAt default Δ Γ),
    sphereHurewicz_circleSphereFundamentalClass_mk x Γ,
    sphereHurewicz_circleSphereFundamentalClass_mk x Δ,
    HomotopyGroup.genLoopEquivOfUnique_transAt (Fin 1) Γ Δ,
    integralPathLoopClass_trans]
  abel

theorem sphereHurewicz_circleSphereFundamentalClass_mul (x : X)
    (a b : HomotopyGroup (Fin 1) X x) :
    sphereHurewicz 0 x circleSphereFundamentalClass (a * b) =
      sphereHurewicz 0 x circleSphereFundamentalClass a +
        sphereHurewicz 0 x circleSphereFundamentalClass b := by
  induction a using Quotient.inductionOn with
  | h Γ =>
    induction b using Quotient.inductionOn with
    | h Δ =>
      simp only [HomotopyGroup.mul_spec (i := (default : Fin 1))]
      exact sphereHurewicz_circleSphereFundamentalClass_transAt x Γ Δ

theorem sphereHurewicz_integralLiftedSphereGenerator_eq_or_eq_neg
    (hgen : IsSphereHomologyGenerator.{u} 0 circleSphereFundamentalClass.{u}) (x : X)
    (Γ : GenLoop (Fin 1) X x) :
    sphereHurewicz 0 x (integralLiftedSphereGenerator.{u} 0) (Quotient.mk _ Γ) =
        integralPathLoopClass (genLoopEquivOfUnique (Fin 1) Γ) ∨
      sphereHurewicz 0 x (integralLiftedSphereGenerator.{u} 0) (Quotient.mk _ Γ) =
        -integralPathLoopClass (genLoopEquivOfUnique (Fin 1) Γ) := by
  rcases IsSphereHomologyGenerator.eq_or_eq_neg.{u} 0
    (integralLiftedSphereGenerator_isGenerator 0) hgen with h | h
  · left
    rw [h, sphereHurewicz_circleSphereFundamentalClass_mk]
  · right
    rw [h]
    exact (sphereHurewicz_neg 0 x circleSphereFundamentalClass (Quotient.mk _ Γ)).trans
      (congrArg Neg.neg (sphereHurewicz_circleSphereFundamentalClass_mk x Γ))

theorem hurewiczOneMultiplicative_of_circleSphereFundamentalClass_isSphereHomologyGenerator
    (hgen : IsSphereHomologyGenerator.{u} 0 circleSphereFundamentalClass.{u}) :
    HurewiczOneMultiplicative X := by
  intro x c hc a b
  rcases IsSphereHomologyGenerator.eq_or_eq_neg.{u} 0 hc hgen with h | h
  · rw [h]
    exact sphereHurewicz_circleSphereFundamentalClass_mul x a b
  · rw [h]
    rw [show sphereHurewicz 0 x (-circleSphereFundamentalClass) =
        fun a => -sphereHurewicz 0 x circleSphereFundamentalClass a from
      funext fun a => sphereHurewicz_neg 0 x circleSphereFundamentalClass a]
    exact (congrArg Neg.neg (sphereHurewicz_circleSphereFundamentalClass_mul x a b)).trans
      (neg_add _ _)

theorem hurewiczOneMultiplicative_iff_integralLiftedSphereGenerator :
    HurewiczOneMultiplicative X ↔
      ∀ (x : X) (a b : HomotopyGroup (Fin 1) X x),
        sphereHurewicz 0 x (integralLiftedSphereGenerator.{u} 0) (a * b) =
          sphereHurewicz 0 x (integralLiftedSphereGenerator.{u} 0) a +
            sphereHurewicz 0 x (integralLiftedSphereGenerator.{u} 0) b := by
  constructor
  · intro h x a b
    exact h x _ (integralLiftedSphereGenerator_isGenerator 0) a b
  · intro h x c hc a b
    rcases (isSphereHomologyGenerator_iff_eq_or_eq_neg_integralLiftedSphereGenerator.{u} 0
      c).mp hc with rfl | hneg
    · exact h x a b
    · rw [hneg, sphereHurewicz_neg, sphereHurewicz_neg, sphereHurewicz_neg, h x a b, neg_add]

theorem isSphereHomologyGenerator_circleSphereFundamentalClass_iff_coordinate :
    IsSphereHomologyGenerator.{u} 0 circleSphereFundamentalClass.{u} ↔
      integralLiftedSphereTopEquiv.{u} 0 circleSphereFundamentalClass.{u} = 1 ∨
        integralLiftedSphereTopEquiv.{u} 0 circleSphereFundamentalClass.{u} = -1 := by
  constructor
  · intro h
    rcases (isSphereHomologyGenerator_iff_eq_or_eq_neg_integralLiftedSphereGenerator.{u} 0
      circleSphereFundamentalClass.{u}).mp h with h' | h'
    · exact Or.inl (by rw [h', integralLiftedSphereGenerator_coordinate])
    · exact Or.inr (by rw [h', map_neg, integralLiftedSphereGenerator_coordinate])
  · rintro (h | h)
    · exact ⟨integralLiftedSphereTopEquiv 0, h⟩
    · refine ⟨(integralLiftedSphereTopEquiv 0).trans (LinearEquiv.neg ℤ), ?_⟩
      rw [LinearEquiv.trans_apply, h]
      simp [LinearEquiv.neg_apply]

theorem hurewiczOneLoopGeneration_iff_surjective_sphereHurewicz_circleSphereFundamentalClass
    (x : X) :
    HurewiczOneLoopGeneration x ↔
      Function.Surjective (sphereHurewicz 0 x circleSphereFundamentalClass) := by
  let h : HomotopyGroup (Fin 1) X x →* Multiplicative (integralSingularHomology 1 X) :=
    hurewiczSphereMonoidHom x circleSphereFundamentalClass
      (fun a b => sphereHurewicz_circleSphereFundamentalClass_mul x a b)
  let ψ : Additive (HomotopyGroup (Fin 1) X x) →+ integralSingularHomology 1 X :=
    { toFun := fun a => Multiplicative.toAdd (h (Additive.toMul a))
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hψ : ∀ a, ψ a = sphereHurewicz 0 x circleSphereFundamentalClass
      (Additive.toMul a) := fun a => rfl
  have hR_smul : ∀ (k : ℤ) {z : integralSingularHomology 1 X},
      z ∈ ψ.range → k • z ∈ ψ.range := by
    intro k z hz
    simpa only [Int.cast_smul_eq_zsmul ℤ] using ψ.range.zsmul_mem hz k
  let R : Submodule ℤ (integralSingularHomology 1 X) :=
    { carrier := {z | z ∈ ψ.range}
      zero_mem' := by simpa only [Set.mem_ofPred_eq] using ψ.range.zero_mem
      add_mem' := fun hx hy => by
        simpa only [Set.mem_ofPred_eq] using
          ψ.range.add_mem (by simpa only [Set.mem_ofPred_eq] using hx)
            (by simpa only [Set.mem_ofPred_eq] using hy)
      smul_mem' := fun k z hz => by
        have hz' : z ∈ ψ.range := by simpa only [Set.mem_ofPred_eq] using hz
        have h := ψ.range.zsmul_mem hz' k
        rw [← Int.cast_smul_eq_zsmul ℤ k z] at h
        simpa only [Set.mem_ofPred_eq, Int.cast_id] using h }
  have hS_le : Submodule.span ℤ (Set.range (fun γ : Path x x => integralPathLoopClass γ)) ≤
      R := by
    refine Submodule.span_le.mpr fun γ hγ => ?_
    obtain ⟨δ, rfl⟩ := hγ
    change integralPathLoopClass δ ∈ ψ.range
    refine ⟨Additive.ofMul (Quotient.mk _ ((genLoopEquivOfUnique (Fin 1)).symm δ)), ?_⟩
    change sphereHurewicz 0 x circleSphereFundamentalClass
      (Quotient.mk _ ((genLoopEquivOfUnique (Fin 1)).symm δ)) = integralPathLoopClass δ
    rw [sphereHurewicz_circleSphereFundamentalClass_mk, Equiv.apply_symm_apply]
  have hR_le : (ψ.range : Set (integralSingularHomology 1 X)) ⊆
      Submodule.span ℤ (Set.range (fun γ : Path x x => integralPathLoopClass γ)) := by
    rintro y hy
    obtain ⟨a, rfl⟩ := hy
    change sphereHurewicz 0 x circleSphereFundamentalClass (Additive.toMul a) ∈
      Submodule.span ℤ (Set.range (fun γ : Path x x => integralPathLoopClass γ))
    refine Quotient.inductionOn (Additive.toMul a) fun Γ => ?_
    rw [sphereHurewicz_circleSphereFundamentalClass_mk]
    exact Submodule.subset_span ⟨_, rfl⟩
  have hrange : Submodule.span ℤ (Set.range (fun γ : Path x x => integralPathLoopClass γ)) = ⊤ ↔
      ψ.range = ⊤ := by
    rw [Submodule.eq_top_iff', AddSubgroup.eq_top_iff']
    exact ⟨fun h y => hS_le (h y), fun h y => hR_le (h y)⟩
  have hsurj : Function.Surjective (sphereHurewicz 0 x circleSphereFundamentalClass) ↔
      Function.Surjective ψ := by
    constructor
    · intro hf b
      obtain ⟨a, ha⟩ := hf b
      exact ⟨Additive.ofMul a, by rw [hψ]; exact ha⟩
    · intro hf b
      obtain ⟨a, ha⟩ := hf b
      exact ⟨Additive.toMul a, (hψ a).symm.trans ha⟩
  have hloop : HurewiczOneLoopGeneration x ↔
      Submodule.span ℤ (Set.range (fun γ : Path x x => integralPathLoopClass γ)) = ⊤ :=
    ⟨fun h => Submodule.eq_top_iff'.mpr h, fun h y => Submodule.eq_top_iff'.mp h y⟩
  rw [hloop, hrange]
  exact AddMonoidHom.range_eq_top.trans hsurj.symm

theorem abelianizationHomotopyGroupOne_equiv_of_circleSphereFundamentalClass
    (x : X)
    (hsurj : Function.Surjective (sphereHurewicz 0 x circleSphereFundamentalClass))
    (hker : ∀ a : HomotopyGroup (Fin 1) X x,
      sphereHurewicz 0 x circleSphereFundamentalClass a = 0 →
        a ∈ commutator (HomotopyGroup (Fin 1) X x)) :
    Nonempty (Group.Abelianization (HomotopyGroup (Fin 1) X x) ≃*
      Multiplicative (integralSingularHomology 1 X)) :=
  abelianizationHomotopyGroupOne_equiv_of_hurewiczOne x circleSphereFundamentalClass
    (fun a b => sphereHurewicz_circleSphereFundamentalClass_mul x a b) hsurj hker

theorem integralSingularHomologyMap_circleSphereFundamentalClass (x : X)
    (Γ : GenLoop (Fin 1) X x) :
    integralSingularHomologyMap 1 ((genLoopSphereHomeomorph 0 x Γ).val.comp
        (liftedHomotopySphereDown 0)) circleSphereFundamentalClass =
      integralPathLoopClass (genLoopEquivOfUnique (Fin 1) Γ) :=
  (sphereHurewicz_mk 0 x circleSphereFundamentalClass Γ).symm.trans
    (sphereHurewicz_circleSphereFundamentalClass_mk x Γ)

theorem circleSphereFundamentalClass_ne_zero_of_isSphereHomologyGenerator
    (hgen : IsSphereHomologyGenerator.{u} 0 circleSphereFundamentalClass.{u}) :
    circleSphereFundamentalClass.{u} ≠ 0 :=
  IsSphereHomologyGenerator.ne_zero 0 hgen

theorem hurewiczOneMultiplicative_punit : HurewiczOneMultiplicative PUnit.{u + 1} := by
  intro x c hc a b
  exact @Subsingleton.elim (integralSingularHomology 1 PUnit.{u + 1})
    (integralSingularHomology_subsingleton_of_contractible (X := PUnit.{u + 1}) 1 (by omega)) _ _

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/HurewiczOnePathLoopBridge.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/SimplexLocalHomology.lean ======
section


noncomputable section

namespace DifferentialGeometry.Topology

universe u

open Set
open Convexity.StdSimplex (coordinateSet)
open scoped BigOperators

def simplexCoordinateInclusion (n : ℕ) :
    C(coordinateSet ℝ (Fin (n + 1)), Fin n → ℝ) :=
  ⟨fun p i => p.val i.succ, by
      exact continuous_pi (fun i => (continuous_apply i.succ).comp continuous_subtype_val)⟩

theorem simplexCoordinateInclusion_injective (n : ℕ) :
    Function.Injective (simplexCoordinateInclusion n) := by
  intro p q h
  apply (Simplex.stdSimplexCoordinateHomeomorph n).injective
  exact Subtype.ext h

private theorem simplexCoordinateInclusion_mem_interior_iff (n : ℕ)
    (p : coordinateSet ℝ (Fin (n + 1))) :
    simplexCoordinateInclusion n p ∈ interior (Simplex.coordinateSimplex n) ↔
      p ∈ Simplex.openCell (Fin (n + 1)) := by
  rw [Simplex.interior_coordinateSimplex]
  change ((∀ i : Fin n, 0 < p.val i.succ) ∧ ∑ i : Fin n, p.val i.succ < 1) ↔
    ∀ i, 0 < p.val i
  have hs := p.property.2
  rw [Fin.sum_univ_succ] at hs
  constructor
  · rintro ⟨hp, hsum⟩ i
    exact Fin.cases (by linarith) hp i
  · intro hp
    exact ⟨fun i => hp i.succ, by linarith [hp 0]⟩

private def simplexOpenCellCoordinateHomeomorph (n : ℕ) :
    Simplex.openCell (Fin (n + 1)) ≃ₜ interior (Simplex.coordinateSimplex n) where
  toFun p := ⟨simplexCoordinateInclusion n p,
    (simplexCoordinateInclusion_mem_interior_iff n p).mpr p.property⟩
  invFun x := ⟨(Simplex.stdSimplexCoordinateHomeomorph n).symm
      ⟨x.val, interior_subset x.property⟩,
    (simplexCoordinateInclusion_mem_interior_iff n _).mp x.property⟩
  left_inv p := by
    apply Subtype.ext
    exact (Simplex.stdSimplexCoordinateHomeomorph n).symm_apply_apply p.val
  right_inv x := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (Simplex.stdSimplexCoordinateHomeomorph n).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)

theorem simplexCoordinateInclusion_mapsTo_pointComplement (n : ℕ)
    (p : coordinateSet ℝ (Fin (n + 1))) :
    MapsTo (simplexCoordinateInclusion n) ({p}ᶜ : Set (coordinateSet ℝ (Fin (n + 1))))
      ({simplexCoordinateInclusion n p}ᶜ : Set (Fin n → ℝ)) :=
  fun _ hp => (simplexCoordinateInclusion_injective n).ne hp

theorem integralRelativeHomologyMap_simplexCoordinateInclusion_bijective
    (n k : ℕ) (p : coordinateSet ℝ (Fin (n + 1)))
    (hp : p ∈ Simplex.openCell (Fin (n + 1))) :
    Function.Bijective (integralRelativeHomologyMap k (simplexCoordinateInclusion n)
      (simplexCoordinateInclusion_mapsTo_pointComplement n p)) := by
  let f := simplexCoordinateInclusion n
  let e := simplexOpenCellCoordinateHomeomorph n
  have hUV : MapsTo f (Simplex.openCell (Fin (n + 1)))
      (interior (Simplex.coordinateSimplex n)) :=
    fun p hp => (simplexCoordinateInclusion_mem_interior_iff n p).mpr hp
  let Jx := integralLocalHomologyNeighborhoodIso k p (Simplex.openCell (Fin (n + 1)))
    Simplex.isOpen_openCell hp
  let Jy := integralLocalHomologyNeighborhoodIso k (f p)
    (interior (Simplex.coordinateSimplex n)) isOpen_interior (hUV hp)
  let L := integralLocalHomologyHomeomorphIso k e
    (⟨p, hp⟩ : Simplex.openCell (Fin (n + 1)))
  have h := integralLocalHomologyNeighborhoodIso_map k f p
    (simplexCoordinateInclusion_mapsTo_pointComplement n p)
    (Simplex.openCell (Fin (n + 1))) (interior (Simplex.coordinateSimplex n))
    Simplex.isOpen_openCell isOpen_interior hUV hp
  change (integralRelativeHomologyMap k f _).comp Jx.hom.hom =
    Jy.hom.hom.comp L.hom.hom at h
  have hcomp : Function.Bijective ((integralRelativeHomologyMap k f
      (simplexCoordinateInclusion_mapsTo_pointComplement n p)).comp Jx.hom.hom) := by
    rw [h]
    exact Jy.toLinearEquiv.bijective.comp L.toLinearEquiv.bijective
  exact (Function.Bijective.of_comp_iff _ Jx.toLinearEquiv.bijective).mp hcomp

def liftedSimplexCoordinateInclusion (n : ℕ) :
    C(ULift.{u} (coordinateSet ℝ (Fin (n + 1))), ULift.{u} (Fin n → ℝ)) :=
  ⟨fun p => ULift.up (simplexCoordinateInclusion n p.down), by fun_prop⟩

theorem liftedSimplexCoordinateInclusion_injective (n : ℕ) :
    Function.Injective (liftedSimplexCoordinateInclusion.{u} n) := by
  intro p q h
  apply ULift.ext
  exact simplexCoordinateInclusion_injective n (congrArg ULift.down h)

theorem liftedSimplexCoordinateInclusion_mapsTo_pointComplement (n : ℕ)
    (p : ULift.{u} (coordinateSet ℝ (Fin (n + 1)))) :
    MapsTo (liftedSimplexCoordinateInclusion n)
      ({p}ᶜ : Set (ULift.{u} (coordinateSet ℝ (Fin (n + 1)))))
      ({liftedSimplexCoordinateInclusion n p}ᶜ : Set (ULift.{u} (Fin n → ℝ))) :=
  fun _ hp => (liftedSimplexCoordinateInclusion_injective n).ne hp

private def liftedSimplexOpenCell (n : ℕ) :
    Set (ULift.{u} (coordinateSet ℝ (Fin (n + 1)))) :=
  {p | p.down ∈ Simplex.openCell (Fin (n + 1))}

private def liftedCoordinateSimplexInterior (n : ℕ) : Set (ULift.{u} (Fin n → ℝ)) :=
  {x | x.down ∈ interior (Simplex.coordinateSimplex n)}

private theorem isOpen_liftedSimplexOpenCell (n : ℕ) :
    IsOpen (liftedSimplexOpenCell.{u} n) :=
  Simplex.isOpen_openCell.preimage continuous_uliftDown

private theorem isOpen_liftedCoordinateSimplexInterior (n : ℕ) :
    IsOpen (liftedCoordinateSimplexInterior.{u} n) :=
  isOpen_interior.preimage continuous_uliftDown

private def liftedSimplexOpenCellCoordinateHomeomorph (n : ℕ) :
    liftedSimplexOpenCell.{u} n ≃ₜ liftedCoordinateSimplexInterior.{u} n where
  toFun p := ⟨liftedSimplexCoordinateInclusion n p,
    (simplexCoordinateInclusion_mem_interior_iff n p.val.down).mpr p.property⟩
  invFun x := ⟨ULift.up ((simplexOpenCellCoordinateHomeomorph n).symm
    ⟨x.val.down, x.property⟩).val,
    ((simplexOpenCellCoordinateHomeomorph n).symm ⟨x.val.down, x.property⟩).property⟩
  left_inv p := by
    apply Subtype.ext
    apply ULift.ext
    exact congrArg Subtype.val ((simplexOpenCellCoordinateHomeomorph n).symm_apply_apply
      ⟨p.val.down, p.property⟩)
  right_inv x := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_uliftUp.comp
    apply continuous_subtype_val.comp
    exact (simplexOpenCellCoordinateHomeomorph n).symm.continuous.comp
      ((continuous_uliftDown.comp continuous_subtype_val).subtype_mk _)

theorem integralRelativeHomologyMap_liftedSimplexCoordinateInclusion_bijective
    (n k : ℕ) (p : ULift.{u} (coordinateSet ℝ (Fin (n + 1))))
    (hp : p.down ∈ Simplex.openCell (Fin (n + 1))) :
    Function.Bijective (integralRelativeHomologyMap k (liftedSimplexCoordinateInclusion n)
      (liftedSimplexCoordinateInclusion_mapsTo_pointComplement n p)) := by
  let f := liftedSimplexCoordinateInclusion n
  let e := liftedSimplexOpenCellCoordinateHomeomorph.{u} n
  have hUV : MapsTo f (liftedSimplexOpenCell n) (liftedCoordinateSimplexInterior n) :=
    fun p hp => (simplexCoordinateInclusion_mem_interior_iff n p.down).mpr hp
  let Jx := integralLocalHomologyNeighborhoodIso k p (liftedSimplexOpenCell n)
    (isOpen_liftedSimplexOpenCell n) hp
  let Jy := integralLocalHomologyNeighborhoodIso k (f p) (liftedCoordinateSimplexInterior n)
    (isOpen_liftedCoordinateSimplexInterior n) (hUV hp)
  let L := integralLocalHomologyHomeomorphIso k e (⟨p, hp⟩ : liftedSimplexOpenCell n)
  have h := integralLocalHomologyNeighborhoodIso_map k f p
    (liftedSimplexCoordinateInclusion_mapsTo_pointComplement n p)
    (liftedSimplexOpenCell n) (liftedCoordinateSimplexInterior n)
    (isOpen_liftedSimplexOpenCell n) (isOpen_liftedCoordinateSimplexInterior n) hUV hp
  change (integralRelativeHomologyMap k f _).comp Jx.hom.hom =
    Jy.hom.hom.comp L.hom.hom at h
  have hcomp : Function.Bijective ((integralRelativeHomologyMap k f
      (liftedSimplexCoordinateInclusion_mapsTo_pointComplement n p)).comp Jx.hom.hom) := by
    rw [h]
    exact Jy.toLinearEquiv.bijective.comp L.toLinearEquiv.bijective
  exact (Function.Bijective.of_comp_iff _ Jx.toLinearEquiv.bijective).mp hcomp

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/SimplexLocalHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/TetrahedronLocalGenerator.lean ======
section


noncomputable section

namespace DifferentialGeometry.Topology.SimplexDegree

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open Convexity.StdSimplex (coordinateSet coordinateBarycenter coordinateBarycenter_apply
  coordinateHomeomorph)

universe u

def liftedTetrahedronBarycenter : ULift.{u} (coordinateSet ℝ (Fin 4)) :=
  ULift.up coordinateBarycenter

def tetrahedronIdentitySimplex :
    C(coordinateSet ℝ (Fin 4), ULift.{u} (coordinateSet ℝ (Fin 4))) :=
  ⟨ULift.up, continuous_uliftUp⟩

theorem tetrahedronIdentitySimplex_face_ne_barycenter (i : Fin 4)
    (q : coordinateSet ℝ (Fin 3)) :
    tetrahedronIdentitySimplex.{u} (orientedSimplexFace i q) ≠
      liftedTetrahedronBarycenter := by
  intro h
  apply standardTetrahedronSimplex_face_ne_zero.{u} i q
  apply ULift.ext
  apply (positiveTetrahedron_zero_iff _).mpr
  intro j
  have he := congrArg (fun v : ULift.{u} (coordinateSet ℝ (Fin 4)) => v.down.val j) h
  change (orientedSimplexFace i q).val j = 1 / 4
  simpa [tetrahedronIdentitySimplex, liftedTetrahedronBarycenter,
    coordinateBarycenter_apply] using he

private def tetrahedronCoordinateHomeomorph :
    liftedSphereSpace.{u} 1 ≃ₜ ULift.{u} (Fin 3 → ℝ) where
  toFun v := ULift.up ![(1 + 3 * v.down 0 - v.down 1 - v.down 2) / 4,
    (1 - v.down 0 + 3 * v.down 1 - v.down 2) / 4,
    (1 - v.down 0 - v.down 1 + 3 * v.down 2) / 4]
  invFun t := ULift.up (WithLp.toLp 2 ![2 * t.down 0 + t.down 1 + t.down 2 - 1,
    t.down 0 + 2 * t.down 1 + t.down 2 - 1,
    t.down 0 + t.down 1 + 2 * t.down 2 - 1])
  left_inv v := by
    apply ULift.ext
    ext i
    fin_cases i <;> simp <;> ring
  right_inv t := by
    apply ULift.ext
    funext i
    fin_cases i <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def tetrahedronCoordinateSimplex :
    C(coordinateSet ℝ (Fin 4), ULift.{u} (Fin 3 → ℝ)) :=
  ⟨fun q => ULift.up (fun i => q.val i.succ),
    continuous_uliftUp.comp (continuous_pi fun i =>
      (continuous_apply i.succ).comp continuous_subtype_val)⟩

private theorem tetrahedronCoordinateHomeomorph_zero :
    tetrahedronCoordinateHomeomorph.{u} 0 = ULift.up (fun _ => (1 / 4 : ℝ)) := by
  apply ULift.ext
  funext i
  fin_cases i <;> norm_num [tetrahedronCoordinateHomeomorph]

private theorem tetrahedronCoordinateHomeomorph_standardTetrahedronSimplex :
    (⟨tetrahedronCoordinateHomeomorph.{u}, tetrahedronCoordinateHomeomorph.continuous⟩ :
      C(liftedSphereSpace.{u} 1, ULift.{u} (Fin 3 → ℝ))).comp
        standardTetrahedronSimplex = tetrahedronCoordinateSimplex := by
  ext q i
  have hq := q.property.2
  simp [Fin.sum_univ_succ] at hq
  change (tetrahedronCoordinateHomeomorph.{u} (ULift.up (positiveTetrahedron ((coordinateHomeomorph ℝ _).symm q)))).down i =
    q.val i.succ
  have hw (j : Fin 4) : ((coordinateHomeomorph ℝ _).symm q).weights j = q.val j := rfl
  fin_cases i <;>
    simp [tetrahedronCoordinateHomeomorph, positiveTetrahedron_coordinate, hw] <;> linarith

private theorem tetrahedronCoordinateSimplex_face_ne_center (i : Fin 4)
    (q : coordinateSet ℝ (Fin 3)) :
    tetrahedronCoordinateSimplex.{u} (orientedSimplexFace i q) ≠
      ULift.up (fun _ => (1 / 4 : ℝ)) := by
  rw [← tetrahedronCoordinateHomeomorph_standardTetrahedronSimplex,
    ← tetrahedronCoordinateHomeomorph_zero]
  exact tetrahedronCoordinateHomeomorph.injective.ne
    (standardTetrahedronSimplex_face_ne_zero i q)

private theorem tetrahedronCoordinateSimplex_localClass_generator_aux :
    Function.Bijective (fun z : ℤ => z •
      simplexLocalClass (tetrahedronCoordinateHomeomorph.{u} 0)
        tetrahedronCoordinateSimplex.{u} (fun i q => by
          rw [← tetrahedronCoordinateHomeomorph_standardTetrahedronSimplex]
          exact tetrahedronCoordinateHomeomorph.injective.ne
            (standardTetrahedronSimplex_face_ne_zero i q))) := by
  let e := (integralLocalHomologyHomeomorphIso 3
    tetrahedronCoordinateHomeomorph.{u} 0).toLinearEquiv
  have hgen : Function.Bijective (fun z : ℤ => z • e euclideanStandardSimplexClass) :=
    (bijective_zsmul_iff_of_linearEquiv e euclideanStandardSimplexClass).mpr
      euclideanStandardSimplexClass_generator
  change Function.Bijective (fun z : ℤ => z •
    (integralLocalHomologyHomeomorphIso 3 tetrahedronCoordinateHomeomorph.{u} 0).hom.hom
      (simplexLocalClass 0 standardTetrahedronSimplex
        standardTetrahedronSimplex_face_ne_zero)) at hgen
  simpa only [integralLocalHomologyHomeomorphIso_simplexLocalClass,
    tetrahedronCoordinateHomeomorph_standardTetrahedronSimplex] using hgen

private theorem tetrahedronCoordinateSimplex_localClass_generator :
    Function.Bijective (fun z : ℤ => z •
      simplexLocalClass (ULift.up (fun _ => (1 / 4 : ℝ)))
        tetrahedronCoordinateSimplex.{u} tetrahedronCoordinateSimplex_face_ne_center) := by
  have transport (p q : ULift.{u} (Fin 3 → ℝ)) (heq : p = q)
      (hp : ∀ i t, tetrahedronCoordinateSimplex (orientedSimplexFace i t) ≠ p)
      (hq : ∀ i t, tetrahedronCoordinateSimplex (orientedSimplexFace i t) ≠ q) :
      Function.Bijective (fun z : ℤ => z •
        simplexLocalClass p tetrahedronCoordinateSimplex hp) →
      Function.Bijective (fun z : ℤ => z •
        simplexLocalClass q tetrahedronCoordinateSimplex hq) := by
    subst q
    exact id
  exact transport _ _ tetrahedronCoordinateHomeomorph_zero _ _
    tetrahedronCoordinateSimplex_localClass_generator_aux

private theorem liftedSimplexCoordinateInclusion_barycenter :
    liftedSimplexCoordinateInclusion 3 liftedTetrahedronBarycenter.{u} =
      ULift.up (fun _ => (1 / 4 : ℝ)) := by
  apply ULift.ext
  funext i
  norm_num [liftedSimplexCoordinateInclusion, simplexCoordinateInclusion,
    liftedTetrahedronBarycenter, coordinateBarycenter_apply]

theorem simplexIdentityLocalClass_generator :
    Function.Bijective (fun z : ℤ => z • simplexLocalClass
      liftedTetrahedronBarycenter.{u} tetrahedronIdentitySimplex
        tetrahedronIdentitySimplex_face_ne_barycenter) := by
  let p := liftedTetrahedronBarycenter.{u}
  let c := simplexLocalClass p tetrahedronIdentitySimplex
    tetrahedronIdentitySimplex_face_ne_barycenter
  let f := integralRelativeHomologyMap 3 (liftedSimplexCoordinateInclusion 3)
    (liftedSimplexCoordinateInclusion_mapsTo_pointComplement 3 p)
  have hf : Function.Bijective f :=
    integralRelativeHomologyMap_liftedSimplexCoordinateInclusion_bijective 3 3 p
      Simplex.barycenter_mem_openCell
  have hfaces (i : Fin 4) (q : coordinateSet ℝ (Fin 3)) :
      tetrahedronCoordinateSimplex.{u} (orientedSimplexFace i q) ≠
        liftedSimplexCoordinateInclusion 3 p := by
    rw [show p = liftedTetrahedronBarycenter from rfl,
      liftedSimplexCoordinateInclusion_barycenter]
    exact tetrahedronCoordinateSimplex_face_ne_center i q
  have himg : f c = simplexLocalClass (liftedSimplexCoordinateInclusion 3 p)
      tetrahedronCoordinateSimplex hfaces :=
    integralRelativeHomologyMap_simplexLocalClass
      (liftedSimplexCoordinateInclusion 3) _ _ _ _ _
  have htarget : Function.Bijective (fun z : ℤ => z •
      simplexLocalClass (liftedSimplexCoordinateInclusion 3 p)
        tetrahedronCoordinateSimplex hfaces) := by
    have transport (p q : ULift.{u} (Fin 3 → ℝ)) (heq : p = q)
        (hp : ∀ i t, tetrahedronCoordinateSimplex (orientedSimplexFace i t) ≠ p)
        (hq : ∀ i t, tetrahedronCoordinateSimplex (orientedSimplexFace i t) ≠ q) :
        Function.Bijective (fun z : ℤ => z •
          simplexLocalClass p tetrahedronCoordinateSimplex hp) →
        Function.Bijective (fun z : ℤ => z •
          simplexLocalClass q tetrahedronCoordinateSimplex hq) := by
      subst q
      exact id
    exact transport _ _ liftedSimplexCoordinateInclusion_barycenter.symm _ _
      tetrahedronCoordinateSimplex_localClass_generator
  have hgen : Function.Bijective (fun z : ℤ => f (z • c)) := by
    simpa only [map_zsmul, himg] using htarget
  exact ⟨fun a b h => hgen.1 (congrArg f h), fun y => by
    obtain ⟨z, hz⟩ := hgen.2 (f y)
    exact ⟨z, hf.1 hz⟩⟩

end DifferentialGeometry.Topology.SimplexDegree
end
end
-- ====== end DifferentialGeometry/Topology/Homology/TetrahedronLocalGenerator.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/FaceLocalHomeomorph.lean ======
section


noncomputable section

open Set

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

universe u

variable {n : ℕ}

def faceToBoundary (i : Fin (n + 2)) :
    C(coordinateSet ℝ (Fin (n + 1)), boundary (Fin (n + 2))) :=
  ⟨fun p => ⟨coordinateMap i.succAbove p, ⟨i, map_succAbove_apply_pivot i p⟩⟩,
    (continuous_coordinateMap i.succAbove).subtype_mk _⟩

@[simp]
theorem faceToBoundary_val (i : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 1))) :
    (faceToBoundary i p).val = coordinateMap i.succAbove p := rfl

theorem faceToBoundary_injective (i : Fin (n + 2)) :
    Function.Injective (faceToBoundary i) := by
  intro p q h
  apply Subtype.ext
  funext j
  have hj := congrArg (fun z : boundary (Fin (n + 2)) => z.val.val (i.succAbove j)) h
  exact (map_succAbove_apply_image i p j).symm.trans
    (hj.trans (map_succAbove_apply_image i q j))

private def faceInterior (i : Fin (n + 2)) : Set (boundary (Fin (n + 2))) :=
  {p | ∀ j : Fin (n + 1), 0 < p.val.val (i.succAbove j)}

private theorem faceInterior_pivot_eq_zero (i : Fin (n + 2))
    {p : boundary (Fin (n + 2))} (hp : p ∈ faceInterior i) : p.val.val i = 0 := by
  obtain ⟨j, hj⟩ := p.property
  by_cases hji : j = i
  · exact hji ▸ hj
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    exact False.elim ((ne_of_gt (hp k)) hj)

private def faceFromBoundary (i : Fin (n + 2))
    (p : boundary (Fin (n + 2))) : coordinateSet ℝ (Fin (n + 1)) :=
  if hp : p.val.val i = 0 then faceDelete i ⟨p.val, hp⟩ else coordinateBarycenter

private theorem faceFromBoundary_apply (i : Fin (n + 2))
    {p : boundary (Fin (n + 2))} (hp : p.val.val i = 0) :
    faceFromBoundary i p = faceDelete i ⟨p.val, hp⟩ := by
  simp [faceFromBoundary, hp]

private theorem faceFromBoundary_faceToBoundary (i : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 1))) :
    faceFromBoundary i (faceToBoundary i p) = p := by
  rw [faceFromBoundary_apply i (map_succAbove_apply_pivot i p)]
  exact faceDelete_faceInsert i p

def faceOpenPartialHomeomorph (i : Fin (n + 2)) :
    OpenPartialHomeomorph (coordinateSet ℝ (Fin (n + 1))) (boundary (Fin (n + 2))) where
  toFun := faceToBoundary i
  invFun := faceFromBoundary i
  source := (boundary (Fin (n + 1)))ᶜ
  target := faceInterior i
  map_source' := by
    intro p hp j
    change 0 < (coordinateMap i.succAbove p).val (i.succAbove j)
    rw [map_succAbove_apply_image]
    exact lt_of_le_of_ne (p.property.1 j) (Ne.symm (fun hj => hp ⟨j, hj⟩))
  map_target' := by
    intro p hp
    rw [faceFromBoundary_apply i (faceInterior_pivot_eq_zero i hp)]
    rintro ⟨j, hj⟩
    exact (ne_of_gt (hp j)) hj
  left_inv' := fun p _ => faceFromBoundary_faceToBoundary i p
  right_inv' := by
    intro p hp
    rw [faceFromBoundary_apply i (faceInterior_pivot_eq_zero i hp)]
    apply Subtype.ext
    change coordinateMap i.succAbove (faceDelete i ⟨p.val, _⟩) = p.val
    exact congrArg Subtype.val (faceInsert_faceDelete i ⟨p.val, faceInterior_pivot_eq_zero i hp⟩)
  open_source := isClosed_boundary.isOpen_compl
  open_target := by
    change IsOpen {p : boundary (Fin (n + 2)) | ∀ j : Fin (n + 1), 0 < p.val.val (i.succAbove j)}
    simp only [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_lt continuous_const ((continuous_apply (i.succAbove j)).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  continuousOn_toFun := (faceToBoundary i).continuous.continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f : C(faceInterior i, face i) :=
      ⟨fun p => ⟨p.val.val, faceInterior_pivot_eq_zero i p.property⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have he : (fun p : faceInterior i => faceFromBoundary i p.val) =
        fun p : faceInterior i => faceDelete i (f p) := by
      funext p
      exact faceFromBoundary_apply i (faceInterior_pivot_eq_zero i p.property)
    change Continuous (fun p : faceInterior i => faceFromBoundary i p.val)
    rw [he]
    exact (faceDelete i).continuous.comp f.continuous

@[simp]
theorem faceOpenPartialHomeomorph_apply (i : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 1))) :
    faceOpenPartialHomeomorph i p = faceToBoundary i p := rfl

@[simp]
theorem faceOpenPartialHomeomorph_source (i : Fin (n + 2)) :
    (faceOpenPartialHomeomorph i).source = (boundary (Fin (n + 1)))ᶜ := rfl

@[simp]
theorem faceOpenPartialHomeomorph_target (i : Fin (n + 2)) :
    (faceOpenPartialHomeomorph i).target =
      {p | ∀ j : Fin (n + 1), 0 < p.val.val (i.succAbove j)} := rfl


def liftedFaceToBoundary (i : Fin (n + 2)) :
    C(ULift.{u} (coordinateSet ℝ (Fin (n + 1))), ULift.{u} (boundary (Fin (n + 2)))) :=
  ⟨fun p => ULift.up (faceToBoundary i p.down),
    continuous_uliftUp.comp ((faceToBoundary i).continuous.comp continuous_uliftDown)⟩

theorem liftedFaceToBoundary_injective (i : Fin (n + 2)) :
    Function.Injective (liftedFaceToBoundary.{u} i) := by
  intro p q h
  apply ULift.ext
  exact faceToBoundary_injective i (congrArg ULift.down h)

def liftedFaceOpenPartialHomeomorph (i : Fin (n + 2)) :
    OpenPartialHomeomorph (ULift.{u} (coordinateSet ℝ (Fin (n + 1))))
      (ULift.{u} (boundary (Fin (n + 2)))) :=
  (Homeomorph.ulift.transOpenPartialHomeomorph
    (faceOpenPartialHomeomorph i)).transHomeomorph Homeomorph.ulift.symm

@[simp]
theorem liftedFaceOpenPartialHomeomorph_apply (i : Fin (n + 2))
    (p : ULift.{u} (coordinateSet ℝ (Fin (n + 1)))) :
    liftedFaceOpenPartialHomeomorph i p = liftedFaceToBoundary i p := rfl

@[simp]
theorem liftedFaceOpenPartialHomeomorph_source (i : Fin (n + 2)) :
    (liftedFaceOpenPartialHomeomorph.{u} i).source =
      {p | p.down ∈ (boundary (Fin (n + 1)))ᶜ} := rfl

theorem liftedFaceToBoundary_mapsTo (i : Fin (n + 2))
    (p : ULift.{u} (coordinateSet ℝ (Fin (n + 1)))) :
    MapsTo (liftedFaceToBoundary i) ({p}ᶜ : Set _)
      ({liftedFaceToBoundary i p}ᶜ : Set _) :=
  fun _ hq h => hq (liftedFaceToBoundary_injective i h)

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/FaceLocalHomeomorph.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/SimplexFaceLocalHomology.lean ======
section


noncomputable section

open Set

universe u

namespace DifferentialGeometry.Topology

theorem integralRelativeHomologyMap_liftedFaceToBoundary_bijective
    {n : ℕ} (k : ℕ) (i : Fin (n + 2))
    (p : ULift.{u} (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))))
    (hp : p.down ∉ Simplex.boundary (Fin (n + 1))) :
    Function.Bijective (integralRelativeHomologyMap k (Simplex.liftedFaceToBoundary i)
      (Simplex.liftedFaceToBoundary_mapsTo i p)) := by
  let e := Simplex.liftedFaceOpenPartialHomeomorph.{u} i
  have hmap := integralRelativeHomologyMap_eq_of_eqOn_openPartialHomeomorph k
    (Simplex.liftedFaceToBoundary i) e p e.source e.open_source hp Subset.rfl
    (fun _ _ => rfl) (Simplex.liftedFaceToBoundary_mapsTo i p)
  have hbij : Function.Bijective
      (integralLocalHomologyOpenPartialHomeomorphIso k e p hp).hom.hom :=
    (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  exact hmap.symm ▸ hbij

theorem integralRelativeHomologyMap_liftedFaceToBoundary_barycenter_bijective
    {n : ℕ} (k : ℕ) (i : Fin (n + 2)) :
    Function.Bijective (integralRelativeHomologyMap k (Simplex.liftedFaceToBoundary.{u} i)
      (Simplex.liftedFaceToBoundary_mapsTo i
        (ULift.up Convexity.StdSimplex.coordinateBarycenter))) := by
  apply integralRelativeHomologyMap_liftedFaceToBoundary_bijective
  exact fun h => Simplex.boundary_ne_barycenter h rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/SimplexFaceLocalHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/SimplexBoundaryLocalClass.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open Convexity.StdSimplex (coordinateSet coordinateMap coordinateEquiv coordinateHomeomorph
  coordinateBarycenter barycenter)
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

private theorem simplexChainHom_eq {X : Type u} [TopologicalSpace X]
    (n : ℕ) (σ : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)) :
    integralChainHom n (integralSimplexChain n
      ((integralSingularSimplexEquiv n X).symm σ)) =
      SimplexDegree.integralSimplexChain n
        (σ.comp ⟨(coordinateHomeomorph ℝ _).symm, (coordinateHomeomorph ℝ _).symm.continuous⟩) := by
  have hσ : (σ.comp ⟨(coordinateHomeomorph ℝ _).symm,
      (coordinateHomeomorph ℝ _).symm.continuous⟩).comp
        ⟨coordinateEquiv ℝ _, (coordinateHomeomorph ℝ _).continuous⟩ = σ := by
    ext p
    exact congrArg σ ((coordinateHomeomorph ℝ _).symm_apply_apply p)
  unfold SimplexDegree.integralSimplexChain
  rw [hσ]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  rcases y with ⟨k⟩
  have hk : (ULift.up k : ULift.{u} ℤ) = k • (ULift.up (1 : ℤ) : ULift.{u} ℤ) := by
    ext
    simp
  rw [hk, map_zsmul, map_zsmul]
  congr 1
  exact integralChainHom_apply_one n _

private theorem simplexChain_projection_zero {X : Type u} [TopologicalSpace X]
    (n : ℕ) (A : Set X) (σ : C(coordinateSet ℝ (Fin (n + 1)), X))
    (hσ : ∀ t, σ t ∈ A) :
    SimplexDegree.integralSimplexChain n σ ≫ (integralRelativeProjection A).f n = 0 := by
  let τ : C(coordinateSet ℝ (Fin (n + 1)), A) :=
    ⟨fun t => ⟨σ t, hσ t⟩, σ.continuous.subtype_mk _⟩
  have hchain : SimplexDegree.integralSimplexChain n τ ≫
      (integralSingularChainMap (singularSubspaceInclusion A)).f n =
      SimplexDegree.integralSimplexChain n σ :=
    SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of A))
      (TopCat.toSSet.obj (TopCat.of X))
      (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A)))
      integralSingularCoefficients
      ((TopCat.toSSetObjEquiv (TopCat.of A) (.op ⦋n⦌)).symm
        (τ.comp ⟨coordinateEquiv ℝ _, (coordinateHomeomorph ℝ _).continuous⟩))
  have hπ : (integralSingularChainMap (singularSubspaceInclusion A)).f n ≫
      (integralRelativeProjection A).f n = 0 :=
    congrArg (fun f => f.f n) (integralRelativeProjection_condition A)
  rw [← hchain]
  erw [Category.assoc, hπ, Limits.comp_zero]

theorem simplexBoundaryFace_ne_face_zero_barycenter (n : ℕ)
    (i : Fin (n + 3)) (hi : i ≠ 0) (q : Convexity.StdSimplex ℝ (Fin (n + 2))) :
    simplexBoundaryFace.{u} n i q ≠ simplexBoundaryFace n 0 barycenter := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  intro h
  have he := congrArg (fun p : ULift.{u} (Simplex.boundary (Fin (n + 3))) =>
    p.down.val.val j.succ) h
  change (coordinateMap j.succ.succAbove (coordinateEquiv ℝ _ q)).val j.succ =
    (coordinateMap (0 : Fin (n + 3)).succAbove (coordinateEquiv ℝ _ barycenter)).val j.succ at he
  rw [Simplex.map_succAbove_apply_pivot] at he
  have hj : (0 : Fin (n + 3)).succAbove j = j.succ := rfl
  rw [← hj, Simplex.map_succAbove_apply_image] at he
  change 0 = (barycenter : Convexity.StdSimplex ℝ (Fin (n + 2))).weights j at he
  rw [Convexity.StdSimplex.weights_barycenter_apply] at he
  have hn : (0 : ℝ) < Fintype.card (Fin (n + 2)) := by positivity
  exact (ne_of_gt (inv_pos.mpr hn)) he.symm

private theorem integralChainHom_sum_smul {X : Type u} [TopologicalSpace X]
    {ι : Type*} [Fintype ι] (n : ℕ) (a : ι → ℤ)
    (c : ι → (integralSingularChains X).X n) :
    integralChainHom n (∑ i, a i • c i) = ∑ i, a i • integralChainHom n (c i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  rcases y with ⟨k⟩
  simp only [ModuleCat.hom_sum, ModuleCat.hom_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, integralChainHom_hom, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

theorem simplexBoundaryChain_comp_projection_face_zero (n : ℕ) :
    integralChainHom (n + 1) (simplexBoundaryChain.{u} n) ≫
      (integralRelativeProjection
        ({simplexBoundaryFace n 0 barycenter}ᶜ :
          Set (ULift.{u} (Simplex.boundary (Fin (n + 3)))))).f (n + 1) =
      SimplexDegree.integralSimplexChain (n + 1)
        ((simplexBoundaryFace n 0).comp
          ⟨(coordinateHomeomorph ℝ _).symm, (coordinateHomeomorph ℝ _).symm.continuous⟩) ≫
        (integralRelativeProjection
          ({simplexBoundaryFace n 0 barycenter}ᶜ :
            Set (ULift.{u} (Simplex.boundary (Fin (n + 3)))))).f (n + 1) := by
  classical
  rw [simplexBoundaryChain, integralChainHom_sum_smul]
  simp_rw [simplexChainHom_eq]
  rw [Preadditive.sum_comp, Finset.sum_eq_single (0 : Fin (n + 3))]
  · simp
  · intro i _ hi
    rw [Linear.smul_comp, simplexChain_projection_zero]
    · exact smul_zero _
    · exact fun q => simplexBoundaryFace_ne_face_zero_barycenter n i hi
        ((coordinateHomeomorph ℝ _).symm q)
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem coordinate_barycenter (n : ℕ) :
    coordinateEquiv ℝ (Fin (n + 2)) barycenter = coordinateBarycenter := by
  apply Subtype.ext
  funext i
  exact Convexity.StdSimplex.weights_barycenter_apply i

private theorem simplexBoundaryFace_barycenter (n : ℕ) (i : Fin (n + 3)) :
    simplexBoundaryFace.{u} n i barycenter =
      Simplex.liftedFaceToBoundary i (ULift.up coordinateBarycenter) := by
  change ULift.up (Simplex.faceToBoundary i (coordinateEquiv ℝ _ barycenter)) = _
  rw [coordinate_barycenter]
  rfl

private theorem simplexBoundaryFace_coordinates (n : ℕ) (i : Fin (n + 3)) :
    (simplexBoundaryFace.{u} n i).comp
      ⟨(coordinateHomeomorph ℝ _).symm, (coordinateHomeomorph ℝ _).symm.continuous⟩ =
      (Simplex.liftedFaceToBoundary i).comp ⟨ULift.up, continuous_uliftUp⟩ := by
  apply ContinuousMap.ext
  intro p
  change ULift.up (Simplex.faceToBoundary i
    (coordinateHomeomorph ℝ _ ((coordinateHomeomorph ℝ _).symm p))) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

private theorem simplexBoundaryFace_zero_faces_ne_barycenter
    (i : Fin 4) (q : coordinateSet ℝ (Fin 3)) :
    simplexBoundaryFace.{u} 2 0
      ((coordinateHomeomorph ℝ _).symm (SimplexDegree.orientedSimplexFace i q)) ≠
      simplexBoundaryFace 2 0 barycenter := by
  intro h
  apply SimplexDegree.tetrahedronIdentitySimplex_face_ne_barycenter.{u} i q
  rw [simplexBoundaryFace_barycenter] at h
  have hc := congrArg (fun f => f (SimplexDegree.orientedSimplexFace i q))
    (simplexBoundaryFace_coordinates.{u} 2 0)
  exact Simplex.liftedFaceToBoundary_injective (0 : Fin 5) (hc.symm.trans h)

theorem integralAbsoluteToRelative_simplexBoundaryChain_face_zero :
    integralAbsoluteToRelative 3
      ({simplexBoundaryFace 2 0 barycenter}ᶜ :
        Set (ULift.{u} (Simplex.boundary (Fin 5))))
      (integralHomologyClass 2 (simplexBoundaryChain 2) (simplexBoundaryChain_boundary 2)) =
      SimplexDegree.simplexLocalClass (simplexBoundaryFace 2 0 barycenter)
        ((simplexBoundaryFace 2 0).comp
          ⟨(coordinateHomeomorph ℝ _).symm, (coordinateHomeomorph ℝ _).symm.continuous⟩)
        simplexBoundaryFace_zero_faces_ne_barycenter := by
  have hz : (integralChainHom 3 (simplexBoundaryChain.{u} 2) ≫
      (integralRelativeProjection
        ({simplexBoundaryFace 2 0 barycenter}ᶜ :
          Set (ULift.{u} (Simplex.boundary (Fin 5))))).f 3) ≫
      (integralRelativeChains ({simplexBoundaryFace 2 0 barycenter}ᶜ :
        Set (ULift.{u} (Simplex.boundary (Fin 5))))).d 3 2 = 0 := by
    rw [simplexBoundaryChain_comp_projection_face_zero]
    exact integralRelativeChain_projection_boundary 1 _ _
      (SimplexDegree.puncturedSimplexBoundary _ _ simplexBoundaryFace_zero_faces_ne_barycenter)
      (SimplexDegree.puncturedSimplexBoundary_chain _ _ simplexBoundaryFace_zero_faces_ne_barycenter)
  rw [integralAbsoluteToRelative_homologyClass 2 _ _ _ hz]
  exact integralRelativeClassOf_congr 2 _ (simplexBoundaryChain_comp_projection_face_zero 2)

theorem simplexBoundaryFace_zero_localClass_generator :
    Function.Bijective (fun z : ℤ => z •
      SimplexDegree.simplexLocalClass (simplexBoundaryFace.{u} 2 0 barycenter)
        ((simplexBoundaryFace 2 0).comp
          ⟨(coordinateHomeomorph ℝ _).symm, (coordinateHomeomorph ℝ _).symm.continuous⟩)
        simplexBoundaryFace_zero_faces_ne_barycenter) := by
  let f := integralRelativeHomologyMap 3 (Simplex.liftedFaceToBoundary.{u} (0 : Fin 5))
    (Simplex.liftedFaceToBoundary_mapsTo 0 SimplexDegree.liftedTetrahedronBarycenter)
  have hf : Function.Bijective f :=
    integralRelativeHomologyMap_liftedFaceToBoundary_barycenter_bijective 3 0
  have h := hf.comp SimplexDegree.simplexIdentityLocalClass_generator.{u}
  have hmap (z : ℤ) : f (z • SimplexDegree.simplexLocalClass
      SimplexDegree.liftedTetrahedronBarycenter SimplexDegree.tetrahedronIdentitySimplex
        SimplexDegree.tetrahedronIdentitySimplex_face_ne_barycenter) =
      z • SimplexDegree.simplexLocalClass
        (Simplex.liftedFaceToBoundary 0 SimplexDegree.liftedTetrahedronBarycenter)
        ((Simplex.liftedFaceToBoundary 0).comp SimplexDegree.tetrahedronIdentitySimplex)
        (fun i q => (Simplex.liftedFaceToBoundary_injective 0).ne
          (SimplexDegree.tetrahedronIdentitySimplex_face_ne_barycenter i q)) := by
    rw [map_zsmul]
    congr 1
    exact SimplexDegree.integralRelativeHomologyMap_simplexLocalClass
      (Simplex.liftedFaceToBoundary 0) _ _ _ _ _
  simp only [Function.comp_def, hmap] at h
  have transport
      (p : ULift.{u} (Simplex.boundary (Fin 5)))
      (σ : C(coordinateSet ℝ (Fin 4), ULift.{u} (Simplex.boundary (Fin 5))))
      (hp : p = Simplex.liftedFaceToBoundary 0 SimplexDegree.liftedTetrahedronBarycenter)
      (hσ : σ = (Simplex.liftedFaceToBoundary 0).comp SimplexDegree.tetrahedronIdentitySimplex)
      (hface : ∀ i q, σ (SimplexDegree.orientedSimplexFace i q) ≠ p) :
      Function.Bijective (fun z : ℤ => z • SimplexDegree.simplexLocalClass p σ hface) := by
    subst p
    subst σ
    exact h
  exact transport _ _ (simplexBoundaryFace_barycenter 2 0)
    (simplexBoundaryFace_coordinates 2 0) simplexBoundaryFace_zero_faces_ne_barycenter

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/SimplexBoundaryLocalClass.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/SimplexBoundarySphereGenerator.lean ======
section


noncomputable section

open CategoryTheory AlgebraicTopology
open scoped Simplicial

namespace DifferentialGeometry.Topology

universe u

private def tetrahedronBoundaryMap :
    C(ULift.{u} (Simplex.boundary (Fin 4)), SimplexDegree.puncturedThreeSpace.{u}) :=
  ⟨fun p => ⟨SimplexDegree.standardTetrahedronSimplex p.down.val, by
    intro hz
    have hz' : DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.positiveTetrahedron
        ((Convexity.StdSimplex.coordinateHomeomorph ℝ _).symm p.down.val) = 0 :=
      ULift.up_inj.mp hz
    obtain ⟨i, hi⟩ := p.down.property
    exact DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.positiveTetrahedron_face_ne_zero
      ((Convexity.StdSimplex.coordinateHomeomorph ℝ _).symm p.down.val) i hi hz'⟩,
    by
      apply Continuous.subtype_mk
      exact SimplexDegree.standardTetrahedronSimplex.continuous.comp
        (continuous_subtype_val.comp continuous_uliftDown)⟩

private theorem tetrahedronBoundaryMap_chain :
    (integralSingularChainMap tetrahedronBoundaryMap).f 2 (simplexBoundaryChain.{u} 1) =
      SimplexDegree.euclideanStandardSimplexBoundaryChain.{u} (ULift.up 1) := by
  rw [simplexBoundaryChain, map_sum]
  simp only [map_zsmul]
  change (∑ i : Fin 4, (-1 : ℤ) ^ i.val •
    (integralSingularChainMap tetrahedronBoundaryMap).f 2
      (integralSimplexChain 2 ((integralSingularSimplexEquiv 2 _).symm
        (simplexBoundaryFace 1 i)))) = _
  simp only [SimplexDegree.euclideanStandardSimplexBoundaryChain,
    SimplexDegree.puncturedSimplexBoundary]
  change _ = (∑ i : Fin 4, (-1 : ℤ) ^ i.val •
    (SimplexDegree.integralSimplexChain 2 _).hom) (ULift.up 1)
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [integralSimplexChain_map]
  rfl

private def sphereTetrahedronBoundaryMap :
    C(liftedHomotopySphere.{u} 1, SimplexDegree.puncturedThreeSpace.{u}) :=
  tetrahedronBoundaryMap.comp
    ⟨fun p => ULift.up ((Simplex.stdSimplexNormedBoundarySphereHomeomorph
        (EuclideanSpace.equiv (Fin 3) ℝ).symm).symm p.down),
      continuous_uliftUp.comp ((Simplex.stdSimplexNormedBoundarySphereHomeomorph
        (EuclideanSpace.equiv (Fin 3) ℝ).symm).symm.continuous.comp continuous_uliftDown)⟩

private theorem sphereTetrahedronBoundaryMap_comp :
    sphereTetrahedronBoundaryMap.comp (simplexBoundarySphereMap.{u} 1) =
      tetrahedronBoundaryMap := by
  apply ContinuousMap.ext
  intro p
  change tetrahedronBoundaryMap (ULift.up
    ((Simplex.stdSimplexNormedBoundarySphereHomeomorph
      (EuclideanSpace.equiv (Fin 3) ℝ).symm).symm
        (Simplex.stdSimplexNormedBoundarySphereHomeomorph
          (EuclideanSpace.equiv (Fin 3) ℝ).symm p.down))) = _
  rw [Homeomorph.symm_apply_apply]

private theorem sphereTetrahedronBoundaryMap_chain :
    (integralSingularChainMap sphereTetrahedronBoundaryMap).f 2
      (simplexBoundarySphereChain.{u} 1) =
        SimplexDegree.euclideanStandardSimplexBoundaryChain.{u} (ULift.up 1) := by
  have hc := congrArg (fun k => k.f 2)
    (integralSingularChainMap_comp (simplexBoundarySphereMap.{u} 1) sphereTetrahedronBoundaryMap)
  change (integralSingularChainMap (sphereTetrahedronBoundaryMap.comp
    (simplexBoundarySphereMap.{u} 1))).f 2 =
    (integralSingularChainMap (simplexBoundarySphereMap.{u} 1)).f 2 ≫
      (integralSingularChainMap sphereTetrahedronBoundaryMap).f 2 at hc
  change (integralSingularChainMap sphereTetrahedronBoundaryMap).f 2
    ((integralSingularChainMap (simplexBoundarySphereMap.{u} 1)).f 2
      (simplexBoundaryChain.{u} 1)) = _
  rw [← ModuleCat.comp_apply, ← hc, sphereTetrahedronBoundaryMap_comp]
  exact tetrahedronBoundaryMap_chain

private theorem sphereTetrahedronBoundaryMap_class :
    integralSingularHomologyMap 2 sphereTetrahedronBoundaryMap
      (simplexBoundarySphereClass.{u} 1) =
        SimplexDegree.euclideanStandardSimplexBoundaryClass.{u} := by
  rw [simplexBoundarySphereClass, ← integralHomologyClass_eq_integralSingularCycleClass,
    integralSingularHomologyMap_integralHomologyClass]
  unfold integralHomologyClass
  rw [← SimplexDegree.euclideanStandardSimplexBoundaryClass_eq_classOf]
  apply integralHomologyClassOf_congr
  exact (SimplexDegree.integralChainHom_ext sphereTetrahedronBoundaryMap_chain.symm).symm

def simplexBoundarySphereDegree :
    integralSingularHomology 2 (liftedHomotopySphere.{u} 1) →ₗ[ℤ] ℤ :=
  SimplexDegree.euclideanSimplexBoundaryDegree.comp
    (integralSingularHomologyMap 2 sphereTetrahedronBoundaryMap)

theorem simplexBoundarySphereDegree_simplexBoundarySphereClass :
    simplexBoundarySphereDegree (simplexBoundarySphereClass.{u} 1) = 1 := by
  rw [simplexBoundarySphereDegree, LinearMap.comp_apply, sphereTetrahedronBoundaryMap_class]
  exact SimplexDegree.euclideanSimplexBoundaryDegree_euclideanStandardSimplexBoundaryClass

theorem isSphereHomologyGenerator_simplexBoundarySphereClass :
    IsSphereHomologyGenerator 1 (simplexBoundarySphereClass.{u} 1) :=
  (isSphereHomologyGenerator_iff_exists_functional 1 _).mpr
    ⟨simplexBoundarySphereDegree, simplexBoundarySphereDegree_simplexBoundarySphereClass⟩

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory Set

universe u

namespace DifferentialGeometry.Topology

private def simplexBoundarySphereHomeomorph (n : ℕ) :
    ULift.{u} (Simplex.boundary (Fin (n + 3))) ≃ₜ liftedHomotopySphere.{u} n :=
  Homeomorph.ulift.trans
    ((Simplex.stdSimplexNormedBoundarySphereHomeomorph
      (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm).trans Homeomorph.ulift.symm)

private theorem integralSingularHomologyMap_simplexBoundarySphereMap (n : ℕ) :
    integralSingularHomologyMap (n + 1) (simplexBoundarySphereMap.{u} n)
      (integralHomologyClass n (simplexBoundaryChain n) (simplexBoundaryChain_boundary n)) =
      simplexBoundarySphereClass n := by
  rw [simplexBoundarySphereClass, ← integralHomologyClass_eq_integralSingularCycleClass,
    integralSingularHomologyMap_integralHomologyClass]
  rfl

theorem isSphereHomologyGenerator_simplexBoundarySphereClass_three :
    IsSphereHomologyGenerator 2 (simplexBoundarySphereClass.{u} 2) := by
  let e := simplexBoundarySphereHomeomorph.{u} 2
  let p := simplexBoundaryFace.{u} 2 0 Convexity.StdSimplex.barycenter
  let L := integralLocalHomologyHomeomorphIso 3 e p
  let g := integralAbsoluteToRelative 3 ({e p}ᶜ : Set (liftedHomotopySphere.{u} 2))
  let c := integralAbsoluteToRelative 3 ({p}ᶜ : Set (ULift.{u} (Simplex.boundary (Fin 5))))
    (integralHomologyClass 2 (simplexBoundaryChain 2) (simplexBoundaryChain_boundary 2))
  have hc : Function.Bijective (fun z : ℤ => z • c) := by
    dsimp only [c, p]
    rw [integralAbsoluteToRelative_simplexBoundaryChain_face_zero]
    exact simplexBoundaryFace_zero_localClass_generator
  have hg : Function.Bijective g :=
    integralAbsoluteToRelative_liftedSphere_puncture_bijective 2 1 (e p)
  have heq : L.hom.hom c = g (simplexBoundarySphereClass 2) := by
    have hnat := LinearMap.congr_fun (integralAbsoluteToRelative_natural 3
      (⟨e, e.continuous⟩ : C(ULift.{u} (Simplex.boundary (Fin 5)), liftedHomotopySphere.{u} 2))
      (show MapsTo e ({p}ᶜ : Set (ULift.{u} (Simplex.boundary (Fin 5))))
        ({e p}ᶜ : Set (liftedHomotopySphere.{u} 2)) from fun _ hx => e.injective.ne hx))
      (integralHomologyClass 2 (simplexBoundaryChain 2) (simplexBoundaryChain_boundary 2))
    change g (integralSingularHomologyMap 3 (simplexBoundarySphereMap 2)
      (integralHomologyClass 2 (simplexBoundaryChain 2) (simplexBoundaryChain_boundary 2))) =
      L.hom.hom c at hnat
    rw [integralSingularHomologyMap_simplexBoundarySphereMap] at hnat
    exact hnat.symm
  apply (isSphereHomologyGenerator_iff_forall_exists_zsmul 2
    (simplexBoundarySphereClass 2)).mpr
  intro y
  obtain ⟨a, ha⟩ := L.toLinearEquiv.surjective (g y)
  obtain ⟨k, hk⟩ := hc.2 a
  change k • c = a at hk
  refine ⟨k, hg.1 ?_⟩
  rw [map_zsmul, ← heq, ← map_zsmul, hk]
  exact ha.symm

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/SimplexBoundarySphereGenerator.lean ======
