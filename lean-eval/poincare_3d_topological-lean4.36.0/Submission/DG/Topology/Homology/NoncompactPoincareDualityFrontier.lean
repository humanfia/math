-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/HomologyTwoFrontier.lean, DifferentialGeometry/Topology/Homology/CohomologyHomeomorphInvariance.lean, DifferentialGeometry/Topology/Homology/NoncompactPoincareDualityFrontier.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.CanonicalTopology.Topology.Homology.CochainCones
import Submission.DG.Topology.Homology.HurewiczFrontier
import Submission.DG.External.CanonicalTopology.Topology.Homology.CochainMaps
import Mathlib.Topology.Compactification.OnePoint.Basic
import Submission.DG.Topology.Homology.SpherePuncture
import Submission.DG.External.CanonicalTopology.Topology.Homology.SphereHomologyVanishing
import Submission.DG.External.CanonicalTopology.Topology.Homology.SphereTopHomology
import Submission.DG.Topology.FundamentalGroup.Sphere

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/HomologyTwoFrontier.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

theorem subsingleton_integralSingularHomology_two_of_subsingleton_homotopyGroup_two
    [Nonempty X] (h : SphereHurewiczTwoCanonical X)
    (hpi : ∀ x : X, Subsingleton (HomotopyGroup (Fin 2) X x)) :
    Subsingleton (integralSingularHomology 2 X) := by
  refine ⟨fun a b => ?_⟩
  let x : X := Classical.choice (inferInstance : Nonempty X)
  have hb := (sphereHurewicz_two_isomorphism_of_canonical_generator h x
    (integralLiftedSphereGenerator 1) (integralLiftedSphereGenerator_isGenerator 1)).1
  obtain ⟨a', rfl⟩ := hb.2 a
  obtain ⟨b', rfl⟩ := hb.2 b
  exact congrArg (sphereHurewicz 1 x (integralLiftedSphereGenerator 1))
    (Subsingleton.elim a' b')

theorem subsingleton_integralSingularHomology_two_of_cohomology_one
    (e : integralSingularHomology 2 X ≅ integralSingularCohomology 1 X)
    [Subsingleton (integralSingularCohomology 1 X)] :
    Subsingleton (integralSingularHomology 2 X) := by
  refine ⟨fun a b => ?_⟩
  have hb : Function.Bijective
      (e.hom.hom : integralSingularHomology 2 X → integralSingularCohomology 1 X) :=
    (ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance
  exact hb.1 (Subsingleton.elim _ _)

theorem subsingleton_integralSingularHomology_two_of_poincareDual [SimplyConnectedSpace X]
    (e : integralSingularHomology 2 X ≅ integralSingularCohomology 1 X) :
    Subsingleton (integralSingularHomology 2 X) :=
  haveI : Subsingleton (integralSingularCohomology 1 X) :=
    integralSingularCohomology_one_subsingleton (X := X)
  subsingleton_integralSingularHomology_two_of_cohomology_one e

theorem subsingleton_integralSingularHomology_two_of_injective_cohomology_one
    [SimplyConnectedSpace X]
    (f : integralSingularHomology 2 X →ₗ[ℤ] integralSingularCohomology 1 X)
    (hf : Function.Injective f) :
    Subsingleton (integralSingularHomology 2 X) :=
  @Function.Injective.subsingleton _ _ f hf
    (integralSingularCohomology_one_subsingleton (X := X))

theorem subsingleton_integralSingularHomology_two_of_injective_intersection_pairing
    [SimplyConnectedSpace X]
    (β : integralSingularHomology 2 X →ₗ[ℤ] (integralSingularHomology 1 X →ₗ[ℤ] ℤ))
    (hβ : Function.Injective β) :
    Subsingleton (integralSingularHomology 2 X) :=
  haveI : Subsingleton (integralSingularHomology 1 X) :=
    integralSingularHomology_one_subsingleton (X := X)
  @Function.Injective.subsingleton _ _ β hβ inferInstance

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/HomologyTwoFrontier.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CohomologyHomeomorphInvariance.lean ======
section


noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

noncomputable def integralSingularCohomologyEquivOfHomeomorph (e : X ≃ₜ Y) (n : ℕ) :
    integralSingularCohomology n X ≃ₗ[ℤ] integralSingularCohomology n Y where
  toFun := ⇑(integralSingularCohomologyMap n (e.symm : C(Y, X)))
  invFun := ⇑(integralSingularCohomologyMap n (e : C(X, Y)))
  map_add' := (integralSingularCohomologyMap n (e.symm : C(Y, X))).map_add
  map_smul' := (integralSingularCohomologyMap n (e.symm : C(Y, X))).map_smul
  left_inv a := by
    have hcomp : (integralSingularCohomologyMap n (e : C(X, Y))).comp
        (integralSingularCohomologyMap n (e.symm : C(Y, X))) = LinearMap.id := by
      have h : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X :=
        ContinuousMap.ext fun x => e.left_inv x
      calc
        (integralSingularCohomologyMap n (e : C(X, Y))).comp
            (integralSingularCohomologyMap n (e.symm : C(Y, X)))
            = integralSingularCohomologyMap n ((e.symm : C(Y, X)).comp (e : C(X, Y))) :=
              (integralSingularCohomologyMap_comp n (e : C(X, Y)) (e.symm : C(Y, X))).symm
        _ = integralSingularCohomologyMap n (ContinuousMap.id X) := by rw [h]
        _ = LinearMap.id := integralSingularCohomologyMap_id n
    exact LinearMap.congr_fun hcomp a
  right_inv a := by
    have hcomp : (integralSingularCohomologyMap n (e.symm : C(Y, X))).comp
        (integralSingularCohomologyMap n (e : C(X, Y))) = LinearMap.id := by
      have h : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y :=
        ContinuousMap.ext fun y => e.right_inv y
      calc
        (integralSingularCohomologyMap n (e.symm : C(Y, X))).comp
            (integralSingularCohomologyMap n (e : C(X, Y)))
            = integralSingularCohomologyMap n ((e : C(X, Y)).comp (e.symm : C(Y, X))) :=
              (integralSingularCohomologyMap_comp n (e.symm : C(Y, X)) (e : C(X, Y))).symm
        _ = integralSingularCohomologyMap n (ContinuousMap.id Y) := by rw [h]
        _ = LinearMap.id := integralSingularCohomologyMap_id n
    exact LinearMap.congr_fun hcomp a

theorem subsingleton_integralSingularCohomology_of_homeomorph (e : X ≃ₜ Y) (n : ℕ)
    [Subsingleton (integralSingularCohomology n X)] :
    Subsingleton (integralSingularCohomology n Y) :=
  (integralSingularCohomologyEquivOfHomeomorph e n).surjective.subsingleton

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/CohomologyHomeomorphInvariance.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/NoncompactPoincareDualityFrontier.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set
open scoped Topology

universe u

namespace DifferentialGeometry.Topology

abbrev integralCompactSupportCohomologyOne (X : Type u) [TopologicalSpace X] :
    ModuleCat.{u} ℤ :=
  integralSingularCohomology 1 (OnePoint X)

def noncompactPoincareDualityTwoOne (X : Type u) [TopologicalSpace X] : Prop :=
  Nonempty (integralSingularHomology 2 X ≅ integralCompactSupportCohomologyOne X)

variable {X : Type u} [TopologicalSpace X]

theorem noncompactPoincareDualityTwoOne_of_subsingleton
    [Subsingleton (integralSingularHomology 2 X)]
    [Subsingleton (integralCompactSupportCohomologyOne X)] :
    noncompactPoincareDualityTwoOne X := by
  refine ⟨?_⟩
  refine ⟨ModuleCat.ofHom 0, ModuleCat.ofHom 0, ?_, ?_⟩
  · apply ModuleCat.hom_ext
    ext x
    exact Subsingleton.elim _ _
  · apply ModuleCat.hom_ext
    ext x
    exact Subsingleton.elim _ _

theorem subsingleton_integralSingularHomology_two_of_noncompactPoincareDualityTwoOne
    (h : noncompactPoincareDualityTwoOne X)
    [Subsingleton (integralCompactSupportCohomologyOne X)] :
    Subsingleton (integralSingularHomology 2 X) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨e⟩ := h
  have hb : Function.Bijective
      (e.hom.hom : integralSingularHomology 2 X → integralCompactSupportCohomologyOne X) :=
    (ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance
  exact hb.1 (Subsingleton.elim _ _)

variable [T2Space X] [CompactSpace X]

noncomputable def compactSupportCohomologyComplSingletonHomeomorph (x : X) :
    OnePoint ({x}ᶜ : Set X) ≃ₜ X :=
  OnePoint.equivOfIsEmbeddingOfRangeEq x Subtype.val Topology.IsEmbedding.subtypeVal (by
    ext y
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl⟩
      exact z.2
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩)

theorem nonempty_linearEquiv_compactSupportCohomologyOne_compl_singleton (x : X) :
    Nonempty (integralCompactSupportCohomologyOne ({x}ᶜ : Set X) ≃ₗ[ℤ]
      integralSingularCohomology 1 X) :=
  ⟨integralSingularCohomologyEquivOfHomeomorph
    (compactSupportCohomologyComplSingletonHomeomorph x) 1⟩

theorem subsingleton_integralCompactSupportCohomologyOne_compl_singleton (x : X)
    [Subsingleton (integralSingularCohomology 1 X)] :
    Subsingleton (integralCompactSupportCohomologyOne ({x}ᶜ : Set X)) :=
  subsingleton_integralSingularCohomology_of_homeomorph
    (compactSupportCohomologyComplSingletonHomeomorph x).symm 1

theorem subsingleton_integralSingularHomology_two_compl_singleton_of_noncompactPoincareDuality
    (x : X) (h : noncompactPoincareDualityTwoOne ({x}ᶜ : Set X))
    [Subsingleton (integralSingularCohomology 1 X)] :
    Subsingleton (integralSingularHomology 2 ({x}ᶜ : Set X)) :=
  @subsingleton_integralSingularHomology_two_of_noncompactPoincareDualityTwoOne
    ({x}ᶜ : Set X) inferInstance h
    (subsingleton_integralCompactSupportCohomologyOne_compl_singleton x)

theorem subsingleton_integralSingularHomology_two_sphereThree_compl_singleton
    (v : SphereThree) :
    Subsingleton (integralSingularHomology 2 ({v}ᶜ : Set SphereThree)) := by
  exact @integralSingularHomology_subsingleton_of_contractible 2 (by norm_num)
    ({v}ᶜ : Set SphereThree) inferInstance (spherePuncture_contractible v)

theorem noncompactPoincareDualityTwoOne_sphereThree_compl_singleton (v : SphereThree) :
    noncompactPoincareDualityTwoOne ({v}ᶜ : Set SphereThree) :=
  @noncompactPoincareDualityTwoOne_of_subsingleton
    ({v}ᶜ : Set SphereThree) inferInstance
    (subsingleton_integralSingularHomology_two_sphereThree_compl_singleton v)
    (@subsingleton_integralCompactSupportCohomologyOne_compl_singleton SphereThree _ _ _ v
      (integralSingularCohomology_one_subsingleton (X := SphereThree)))

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/NoncompactPoincareDualityFrontier.lean ======
