-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SphereSeparation/CircleComparison.lean, DifferentialGeometry/Topology/SphereSeparation/TopologicalRelativeUnion.lean, DifferentialGeometry/Topology/SphereSeparation/ContractibleAmbient.lean, DifferentialGeometry/Topology/SphereSeparation/SphereH1.lean, DifferentialGeometry/Topology/SphereSeparation/ManifoldInverseFunction.lean, DifferentialGeometry/Topology/SphereSeparation/TubularBicollar.lean, DifferentialGeometry/Topology/SphereSeparation/OpenThreeSpace.lean, DifferentialGeometry/Topology/SphereSeparation/NestingSeparation.lean, DifferentialGeometry/Topology/SphereSeparation/SeparationAssembly.lean, DifferentialGeometry/Topology/SphereSeparation/BicollarRelativeHomology.lean, DifferentialGeometry/Topology/SphereSeparation/TubularExcision.lean, DifferentialGeometry/Topology/SphereSeparation/BicollarCertificates.lean, DifferentialGeometry/Topology/SphereSeparation/BicollarSeparationAssembly.lean, DifferentialGeometry/Topology/SphereSeparation/GlobalBicollarAssembly.lean, DifferentialGeometry/Topology/SphereSeparation/SourceTheorems.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Homotopy.Equiv
import Submission.DG.Topology.SphereSeparation.SphereCellularComparison
import Submission.DG.Topology.SphereSeparation.SmallChainsPrism
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Operator.Banach
import Submission.DG.Topology.SphereSeparation.RadialExtensionDerivative
import Submission.DG.Topology.Manifold.InverseFunction
import Submission.DG.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import Submission.DG.Topology.SphereSeparation.JordanBrouwer
import Submission.DG.Topology.SphereSeparation.SmoothEmbeddingComposition
import Submission.DG.Topology.SphereSeparation.Transport
import Submission.DG.Topology.SphereSeparation.Nesting
import Submission.DG.Topology.SphereSeparation.HalfSpaceClosure
import Mathlib.Analysis.Convex.Contractible
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Submission.DG.Topology.SphereSeparation.BicollarOrientation
import Submission.DG.Topology.SphereSeparation.StandardSphere
import Submission.DG.Topology.SphereSeparation.BicollarSliceSeparation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/CircleComparison.lean ======
section


set_option autoImplicit false

open CategoryTheory
open unitInterval

namespace DifferentialGeometry.Topology.SphereSeparation


abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)


noncomputable abbrev CircleOne := Metric.sphere (0 : EuclideanPlane) 1


abbrev PuncturedPlane := ({0}ᶜ : Set EuclideanPlane)


noncomputable def puncturedPlaneRadialProjection : C(PuncturedPlane, CircleOne) where
  toFun x := ⟨NormedSpace.normalize x.1, by
    rw [mem_sphere_zero_iff_norm]
    exact NormedSpace.norm_normalize x.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_norm.comp continuous_subtype_val).inv₀
      (fun x ↦ norm_ne_zero_iff.mpr x.2)).smul continuous_subtype_val


def circleOneInclusionPuncturedPlane : C(CircleOne, PuncturedPlane) where
  toFun x := ⟨x.1, by
    intro hx
    have hnorm : ‖(x.1 : EuclideanPlane)‖ = 1 := by
      simpa only [mem_sphere_zero_iff_norm] using x.2
    rw [hx, norm_zero] at hnorm
    norm_num at hnorm⟩
  continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val

@[simp]
theorem puncturedPlaneRadialProjection_circleOneInclusion (x : CircleOne) :
  puncturedPlaneRadialProjection (circleOneInclusionPuncturedPlane x) = x := by
  apply Subtype.ext
  change NormedSpace.normalize x.1 = x.1
  exact NormedSpace.normalize_eq_self_of_norm_eq_one
    (by simpa only [mem_sphere_zero_iff_norm] using x.2)

private theorem radialHomotopyCoefficient_pos
    (t : unitInterval) (x : PuncturedPlane) :
    0 < (1 - (t : ℝ)) * ‖(x.1 : EuclideanPlane)‖⁻¹ + (t : ℝ) := by
  have hnorm : 0 < ‖(x.1 : EuclideanPlane)‖ := norm_pos_iff.mpr x.2
  by_cases ht : (t : ℝ) = 1
  · simp [ht]
  · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht
    have hone : 0 < 1 - (t : ℝ) := sub_pos.mpr htlt
    have hinv : 0 < ‖(x.1 : EuclideanPlane)‖⁻¹ := inv_pos.mpr hnorm
    exact add_pos_of_pos_of_nonneg (mul_pos hone hinv) t.2.1

noncomputable def puncturedPlaneRadialHomotopy :
    ContinuousMap.Homotopy
      (circleOneInclusionPuncturedPlane.comp puncturedPlaneRadialProjection)
      (ContinuousMap.id PuncturedPlane) where
  toFun tx :=
    ⟨((1 - (tx.1 : ℝ)) * ‖(tx.2.1 : EuclideanPlane)‖⁻¹ + (tx.1 : ℝ)) • tx.2.1,
      by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        apply norm_ne_zero_iff.mp
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (radialHomotopyCoefficient_pos tx.1 tx.2)]
        exact mul_ne_zero (radialHomotopyCoefficient_pos tx.1 tx.2).ne'
          (norm_ne_zero_iff.mpr tx.2.2)⟩
  continuous_toFun := by
    have ht : Continuous (fun tx : unitInterval × PuncturedPlane ↦ (tx.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous
        (fun tx : unitInterval × PuncturedPlane ↦ (tx.2.1 : EuclideanPlane)) :=
      continuous_subtype_val.comp continuous_snd
    have hnorm : Continuous
        (fun tx : unitInterval × PuncturedPlane ↦ ‖(tx.2.1 : EuclideanPlane)‖) :=
      hx.norm
    have hinv : Continuous
        (fun tx : unitInterval × PuncturedPlane ↦ ‖(tx.2.1 : EuclideanPlane)‖⁻¹) :=
      hnorm.inv₀ (fun tx ↦ norm_ne_zero_iff.mpr tx.2.2)
    apply Continuous.subtype_mk
    exact ((continuous_const.sub ht).mul hinv |>.add ht).smul hx
  map_zero_left x := by
    apply Subtype.ext
    dsimp [puncturedPlaneRadialProjection, circleOneInclusionPuncturedPlane,
      NormedSpace.normalize]
    change ((1 - (0 : ℝ)) * ‖(x.1 : EuclideanPlane)‖⁻¹ + 0) • x.1 =
      ‖(x.1 : EuclideanPlane)‖⁻¹ • x.1
    simp
  map_one_left x := by
    apply Subtype.ext
    simp

noncomputable def puncturedPlaneHomotopyEquivCircleOne :
    ContinuousMap.HomotopyEquiv PuncturedPlane CircleOne where
  toFun := puncturedPlaneRadialProjection
  invFun := circleOneInclusionPuncturedPlane
  left_inv := ⟨puncturedPlaneRadialHomotopy⟩
  right_inv := by
    rw [show puncturedPlaneRadialProjection.comp circleOneInclusionPuncturedPlane =
      ContinuousMap.id CircleOne by
        apply ContinuousMap.ext
        intro x
        exact puncturedPlaneRadialProjection_circleOneInclusion x]

noncomputable def singularChainsPuncturedPlaneHomotopyEquivCircleOne :
    HomotopyEquiv
      (integerSingularChains (TopCat.of PuncturedPlane))
      (integerSingularChains (TopCat.of CircleOne)) :=
  singularChainHomotopyEquivOfHomotopyEquiv
    puncturedPlaneHomotopyEquivCircleOne

def euclideanPlanePunctureHomeomorphPuncturedPlane (a : EuclideanPlane) :
    ({a}ᶜ : Set EuclideanPlane) ≃ₜ PuncturedPlane :=
  (Homeomorph.subRight a).subtype (by
    intro x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff,
      Homeomorph.coe_subRight, sub_ne_zero])

noncomputable def euclideanPlanePunctureHomotopyEquivCircleOne
    (a : EuclideanPlane) :
    ContinuousMap.HomotopyEquiv ({a}ᶜ : Set EuclideanPlane) CircleOne :=
  (euclideanPlanePunctureHomeomorphPuncturedPlane a).toHomotopyEquiv.trans
    puncturedPlaneHomotopyEquivCircleOne

noncomputable def singularChainsEuclideanPlanePunctureHomotopyEquivCircleOne
    (a : EuclideanPlane) :
    HomotopyEquiv
      (integerSingularChains (TopCat.of ({a}ᶜ : Set EuclideanPlane)))
      (integerSingularChains (TopCat.of CircleOne)) :=
  singularChainHomotopyEquivOfHomotopyEquiv
    (euclideanPlanePunctureHomotopyEquivCircleOne a)

def twoPointComplHomeomorphNestedCompl
    {X : Type} [TopologicalSpace X] (p q : X) (hpq : p ≠ q) :
    ({p, q}ᶜ : Set X) ≃ₜ
      ({(⟨q, hpq.symm⟩ : ({p}ᶜ : Set X))}ᶜ : Set ({p}ᶜ : Set X)) where
  toFun x := ⟨⟨x.1, by
      have hx : x.1 ≠ p ∧ x.1 ≠ q := by
        constructor
        · intro h
          exact x.2 (by simp [h])
        · intro h
          exact x.2 (by simp [h])
      exact hx.1⟩, by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.ext_iff]
        have hx : x.1 ≠ p ∧ x.1 ≠ q := by
          constructor
          · intro h
            exact x.2 (by simp [h])
          · intro h
            exact x.2 (by simp [h])
        exact hx.2⟩
  invFun x := ⟨x.1.1, by
    have hxp : x.1.1 ≠ p := by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using x.1.2
    have hxq : x.1.1 ≠ q := by
      intro hx
      apply x.2
      apply Subtype.ext
      exact hx
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or]
    exact ⟨hxp, hxq⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

noncomputable def sphereTwoTwoPointComplHomotopyEquivCircleOne
    (p q : SphereTwo) (hpq : p ≠ q) :
    ContinuousMap.HomotopyEquiv ({p, q}ᶜ : Set SphereTwo) CircleOne := by
  let qp : ({p}ᶜ : Set SphereTwo) := ⟨q, by simp [hpq.symm]⟩
  let e := sphereTwoPunctureHomeomorph p
  let a : EuclideanPlane := e qp
  let er : ({qp}ᶜ : Set ({p}ᶜ : Set SphereTwo)) ≃ₜ
      ({a}ᶜ : Set EuclideanPlane) :=
    e.subtype (by
      intro x
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · intro hx h
        exact hx (e.injective h)
      · intro hx h
        exact hx (congr_arg e h))
  exact ((twoPointComplHomeomorphNestedCompl p q hpq).trans er).toHomotopyEquiv.trans
    (euclideanPlanePunctureHomotopyEquivCircleOne a)

noncomputable def singularChainsSphereTwoTwoPointComplHomotopyEquivCircleOne
    (p q : SphereTwo) (hpq : p ≠ q) :
    HomotopyEquiv
      (integerSingularChains (TopCat.of ({p, q}ᶜ : Set SphereTwo)))
      (integerSingularChains (TopCat.of CircleOne)) :=
  singularChainHomotopyEquivOfHomotopyEquiv
    (sphereTwoTwoPointComplHomotopyEquivCircleOne p q hpq)

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/CircleComparison.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/TopologicalRelativeUnion.lean ======
section


set_option autoImplicit false

open CategoryTheory
open CategoryTheory.Limits

namespace DifferentialGeometry.Topology.SphereSeparation

def topologicalIntersectionToRight
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    TopCat.of (A ∩ B : Set X) ⟶ TopCat.of B :=
  TopCat.ofHom
    ⟨fun x ↦ ⟨x.1, x.2.2⟩, by fun_prop⟩


def topologicalIntersectionToLeft
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    TopCat.of (A ∩ B : Set X) ⟶ TopCat.of A :=
  TopCat.ofHom
    ⟨fun x ↦ ⟨x.1, x.2.1⟩, by fun_prop⟩

set_option backward.isDefEq.respectTransparency false in
theorem singularChainsIntersectionToRight_eq_chainMap
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    singularChainsIntersectionToRight A B =
      integerSingularChainMap (topologicalIntersectionToRight A B) := by
  change singularChainsIntersectionToRight A B =
    SSet.chainComplexMap
      (TopCat.toSSet.map (topologicalIntersectionToRight A B))
      (ModuleCat.of ℤ ℤ)
  apply HomologicalComplex.hom_ext
  intro n
  apply SSet.chainComplex_hom_ext
  intro s
  simp [singularChainsIntersectionToRight,
    singularChainsIntersectionInfIso, singularChainsSubspaceRangeIso,
    topologicalIntersectionToRight]
  congr 1

set_option backward.isDefEq.respectTransparency false in
theorem singularChainsIntersectionToLeft_eq_chainMap
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    singularChainsIntersectionToLeft A B =
      integerSingularChainMap (topologicalIntersectionToLeft A B) := by
  change singularChainsIntersectionToLeft A B =
    SSet.chainComplexMap
      (TopCat.toSSet.map (topologicalIntersectionToLeft A B))
      (ModuleCat.of ℤ ℤ)
  apply HomologicalComplex.hom_ext
  intro n
  apply SSet.chainComplex_hom_ext
  intro s
  simp [singularChainsIntersectionToLeft,
    singularChainsIntersectionInfIso, singularChainsSubspaceRangeIso,
    topologicalIntersectionToLeft]
  congr 1

set_option backward.isDefEq.respectTransparency false in
theorem singularChainsLeftToSmall_comp_inclusion
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    singularChainsLeftToSmall A B ≫
        smallSingularChainInclusion (TopCat.of X) A B =
      integerSingularChainMap (topologicalSubspaceInclusion A) := by
  change singularChainsLeftToSmall A B ≫
      SSet.chainComplexMap
        (smallSingularSubcomplex (TopCat.of X) A B).ι
        (ModuleCat.of ℤ ℤ) =
    SSet.chainComplexMap
      (TopCat.toSSet.map (topologicalSubspaceInclusion A))
      (ModuleCat.of ℤ ℤ)
  apply HomologicalComplex.hom_ext
  intro n
  apply SSet.chainComplex_hom_ext
  intro s
  simp [singularChainsLeftToSmall, singularChainsSubspaceRangeIso,
    smallSingularSubcomplex]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem singularChainsRightToSmall_comp_inclusion
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    singularChainsRightToSmall A B ≫
        smallSingularChainInclusion (TopCat.of X) A B =
      integerSingularChainMap (topologicalSubspaceInclusion B) := by
  change singularChainsRightToSmall A B ≫
      SSet.chainComplexMap
        (smallSingularSubcomplex (TopCat.of X) A B).ι
        (ModuleCat.of ℤ ℤ) =
    SSet.chainComplexMap
      (TopCat.toSSet.map (topologicalSubspaceInclusion B))
      (ModuleCat.of ℤ ℤ)
  apply HomologicalComplex.hom_ext
  intro n
  apply SSet.chainComplex_hom_ext
  intro s
  simp [singularChainsRightToSmall, singularChainsSubspaceRangeIso,
    smallSingularSubcomplex]



def subspaceOutsideHomeomorphInterCompl
    {X : Type} [TopologicalSpace X] (A U : Set X) :
    subspaceOutside A U ≃ₜ (A ∩ Uᶜ : Set X) :=
  subspaceOutsideHomeomorphDiff A U

def subspaceOutsideToIntersection
    {X : Type} [TopologicalSpace X] (A U : Set X) :
    TopCat.of (subspaceOutside A U) ⟶ TopCat.of (A ∩ Uᶜ : Set X) :=
  (TopCat.isoOfHomeo (subspaceOutsideHomeomorphInterCompl A U)).hom

theorem subspaceOutside_intersection_comm
    {X : Type} [TopologicalSpace X] (A U : Set X) :
    topologicalSubspaceInclusion (subspaceOutside A U) ≫
        𝟙 (TopCat.of (Uᶜ : Set X)) =
      subspaceOutsideToIntersection A U ≫
        topologicalIntersectionToRight A Uᶜ := by
  rfl

noncomputable def relativeSubspaceOutsideToIntersection
    {X : Type} [TopologicalSpace X] (A U : Set X) :
    relativeSingularChainComplex
        (topologicalSubspaceInclusion (subspaceOutside A U)) ⟶
      relativeSingularChainComplex
        (topologicalIntersectionToRight A Uᶜ) :=
  relativeSingularChainMap
    (topologicalSubspaceInclusion (subspaceOutside A U))
    (topologicalIntersectionToRight A Uᶜ)
    (subspaceOutsideToIntersection A U)
    (𝟙 (TopCat.of (Uᶜ : Set X)))
    (subspaceOutside_intersection_comm A U)

theorem isIso_relativeSubspaceOutsideToIntersection
    {X : Type} [TopologicalSpace X] (A U : Set X) :
    IsIso (relativeSubspaceOutsideToIntersection A U) := by
  let _ : IsIso (subspaceOutsideToIntersection A U) := by
    unfold subspaceOutsideToIntersection
    infer_instance
  let _ : IsIso (𝟙 (TopCat.of (Uᶜ : Set X))) := by infer_instance
  exact isIso_relativeSingularChainMap
    (topologicalSubspaceInclusion (subspaceOutside A U))
    (topologicalIntersectionToRight A Uᶜ)
    (subspaceOutsideToIntersection A U)
    (𝟙 (TopCat.of (Uᶜ : Set X)))
    (subspaceOutside_intersection_comm A U)

noncomputable def relativeSubspaceOutsideIsoMayerVietoris
    {X : Type} [TopologicalSpace X] (A U : Set X) :
    relativeSingularChainComplex
        (topologicalSubspaceInclusion (subspaceOutside A U)) ≅
      cokernel (integerSingularChainMap
        (topologicalIntersectionToRight A Uᶜ)) := by
  let _ := isIso_relativeSubspaceOutsideToIntersection A U
  exact asIso (relativeSubspaceOutsideToIntersection A U)

@[reassoc]
theorem relativeProjection_comp_relativeSubspaceOutsideIsoMayerVietoris_hom
    {X : Type} [TopologicalSpace X] (A U : Set X) :
    relativeSingularChainProjection
          (topologicalSubspaceInclusion (subspaceOutside A U)) ≫
        (relativeSubspaceOutsideIsoMayerVietoris A U).hom =
      integerSingularChainMap (𝟙 (TopCat.of (Uᶜ : Set X))) ≫
        cokernel.π (integerSingularChainMap
          (topologicalIntersectionToRight A Uᶜ)) := by
  change relativeSingularChainProjection
          (topologicalSubspaceInclusion (subspaceOutside A U)) ≫
        relativeSubspaceOutsideToIntersection A U = _
  exact relativeSingularChainProjection_naturality
    (topologicalSubspaceInclusion (subspaceOutside A U))
    (topologicalIntersectionToRight A Uᶜ)
    (subspaceOutsideToIntersection A U)
    (𝟙 (TopCat.of (Uᶜ : Set X)))
    (subspaceOutside_intersection_comm A U)

noncomputable def topologicalRelativeUnionComparison
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    cokernel (integerSingularChainMap
        (topologicalIntersectionToRight A B)) ⟶
      cokernel (singularChainsLeftToSmall A B) :=
  cokernel.map _ _
    (integerSingularChainMap (topologicalIntersectionToLeft A B))
    (singularChainsRightToSmall A B) (by
      rw [← singularChainsIntersectionToRight_eq_chainMap,
        ← singularChainsIntersectionToLeft_eq_chainMap]
      exact (integerSingularChains_isPushout_subspaces A B).w.symm)

@[reassoc (attr := simp)]
theorem topologicalRelativeUnionComparison_projection
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    cokernel.π (integerSingularChainMap
          (topologicalIntersectionToRight A B)) ≫
        topologicalRelativeUnionComparison A B =
      singularChainsRightToSmall A B ≫
        cokernel.π (singularChainsLeftToSmall A B) := by
  simp [topologicalRelativeUnionComparison]


theorem isIso_topologicalRelativeUnionComparison
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    IsIso (topologicalRelativeUnionComparison A B) := by
  have h₀ := integerSingularChains_isPushout_subspaces A B
  rw [singularChainsIntersectionToRight_eq_chainMap,
    singularChainsIntersectionToLeft_eq_chainMap] at h₀
  let h := h₀.flip
  exact isIso_cokernel_map_of_isPushout h


noncomputable def topologicalRelativeUnionIso
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    cokernel (integerSingularChainMap
        (topologicalIntersectionToRight A B)) ≅
      cokernel (singularChainsLeftToSmall A B) := by
  let _ := isIso_topologicalRelativeUnionComparison A B
  exact asIso (topologicalRelativeUnionComparison A B)

noncomputable def excisionSourceRelativeIsoSmallRelative
    {X : Type} [TopologicalSpace X] (A U : Set X) :
    relativeSingularChainComplex
        (topologicalSubspaceInclusion (subspaceOutside A U)) ≅
      cokernel (singularChainsLeftToSmall A Uᶜ) :=
  relativeSubspaceOutsideIsoMayerVietoris A U ≪≫
    topologicalRelativeUnionIso A Uᶜ

@[reassoc]
theorem excisionSourceRelativeIsoSmallRelative_projection
    {X : Type} [TopologicalSpace X] (A U : Set X) :
    relativeSingularChainProjection
          (topologicalSubspaceInclusion (subspaceOutside A U)) ≫
        (excisionSourceRelativeIsoSmallRelative A U).hom =
      singularChainsRightToSmall A Uᶜ ≫
        cokernel.π (singularChainsLeftToSmall A Uᶜ) := by
  change relativeSingularChainProjection
          (topologicalSubspaceInclusion (subspaceOutside A U)) ≫
        (relativeSubspaceOutsideIsoMayerVietoris A U).hom ≫
          (topologicalRelativeUnionIso A Uᶜ).hom = _
  rw [← Category.assoc,
    relativeProjection_comp_relativeSubspaceOutsideIsoMayerVietoris_hom,
    integerSingularChainMap_id, Category.id_comp]
  change cokernel.π (integerSingularChainMap
        (topologicalIntersectionToRight A Uᶜ)) ≫
      topologicalRelativeUnionComparison A Uᶜ = _
  exact topologicalRelativeUnionComparison_projection A Uᶜ

noncomputable def smallRelativeToFullRelativeChainMap
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    cokernel (singularChainsLeftToSmall A B) ⟶
      relativeSingularChainComplex (topologicalSubspaceInclusion A) :=
  cokernel.map
    (singularChainsLeftToSmall A B)
    (integerSingularChainMap (topologicalSubspaceInclusion A))
    (𝟙 (integerSingularChains (TopCat.of A)))
    (smallSingularChainInclusion (TopCat.of X) A B)
    (by simpa using singularChainsLeftToSmall_comp_inclusion A B)

@[reassoc (attr := simp)]
theorem smallRelativeToFullRelativeChainMap_projection
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    cokernel.π (singularChainsLeftToSmall A B) ≫
        smallRelativeToFullRelativeChainMap A B =
      smallSingularChainInclusion (TopCat.of X) A B ≫
        relativeSingularChainProjection (topologicalSubspaceInclusion A) := by
  simp only [smallRelativeToFullRelativeChainMap, cokernel.π_desc]
  rfl

theorem quasiIso_smallRelativeToFullRelativeChainMap
    {X : Type} [TopologicalSpace X] (A B : Set X)
    (hsmall : QuasiIso
      (smallSingularChainInclusion (TopCat.of X) A B)) :
    QuasiIso (smallRelativeToFullRelativeChainMap A B) := by
  let j := SSet.Subcomplex.homOfLE
    (le_sup_left : singularSubspaceRange (A := A) ≤
      singularSubspaceRange (A := A) ⊔ singularSubspaceRange (A := B))
  let _ : Mono (SSet.chainComplexMap j (ModuleCat.of ℤ ℤ)) :=
    mono_integerSimplicialChainMap j
  let _ : Mono (singularChainsLeftToSmall A B) := by
    dsimp [singularChainsLeftToSmall]
    infer_instance
  let _ : Mono
      (integerSingularChainMap (topologicalSubspaceInclusion A)) :=
    mono_integerSingularChainMap_subspace A
  apply quasiIso_cokernelMap
    (singularChainsLeftToSmall A B)
    (integerSingularChainMap (topologicalSubspaceInclusion A))
    (𝟙 (integerSingularChains (TopCat.of A)))
    (smallSingularChainInclusion (TopCat.of X) A B)
    (by simpa using singularChainsLeftToSmall_comp_inclusion A B)
  · infer_instance
  · exact hsmall



noncomputable def excisionRelativeSingularChainMapViaSmall
    {X : Type} [TopologicalSpace X] (A U : Set X) :
    relativeSingularChainComplex
        (topologicalSubspaceInclusion (subspaceOutside A U)) ⟶
      relativeSingularChainComplex (topologicalSubspaceInclusion A) :=
  (excisionSourceRelativeIsoSmallRelative A U).hom ≫
    smallRelativeToFullRelativeChainMap A Uᶜ

set_option backward.isDefEq.respectTransparency false in
theorem excisionRelativeSingularChainMapViaSmall_eq
    {X : Type} [TopologicalSpace X] (A U : Set X) :
    excisionRelativeSingularChainMapViaSmall A U =
      excisionRelativeSingularChainMap A U := by
  apply (cancel_epi (relativeSingularChainProjection
    (topologicalSubspaceInclusion (subspaceOutside A U)))).1
  rw [excisionRelativeSingularChainMapViaSmall,
    excisionSourceRelativeIsoSmallRelative_projection_assoc,
    smallRelativeToFullRelativeChainMap_projection,
    singularChainsRightToSmall_comp_inclusion_assoc]
  simp [excisionRelativeSingularChainMap,
    relativeSingularChainMapOfSubspaces]
  rfl

theorem quasiIso_excisionRelativeSingularChainMap
    {X : Type} [TopologicalSpace X] (A U : Set X)
    (h : closure U ⊆ interior A) :
    QuasiIso (excisionRelativeSingularChainMap A U) := by
  rw [← excisionRelativeSingularChainMapViaSmall_eq A U]
  let _ : QuasiIso
      ((excisionSourceRelativeIsoSmallRelative A U).hom) := by
    infer_instance
  have hsmall : QuasiIso
      (smallSingularChainInclusion (TopCat.of X) A Uᶜ) :=
    quasiIso_smallSingularChainInclusion_of_openCover_refines
      (TopCat.of X)
      (isOpen_excisionCoverNear A)
      (isOpen_excisionCoverFar U)
      (excisionCover_union h)
      (excisionCoverNear_subset A)
      (excisionCoverFar_subset U)
  let _ : QuasiIso (smallRelativeToFullRelativeChainMap A Uᶜ) :=
    quasiIso_smallRelativeToFullRelativeChainMap A Uᶜ hsmall
  change QuasiIso
    ((excisionSourceRelativeIsoSmallRelative A U).hom ≫
      smallRelativeToFullRelativeChainMap A Uᶜ)
  exact inferInstance

theorem singularExcisionFor
    {X : Type} [TopologicalSpace X] (A U : Set X) :
    SingularExcisionFor A U := by
  intro h n
  let _ : QuasiIso (excisionRelativeSingularChainMap A U) :=
    quasiIso_excisionRelativeSingularChainMap A U h
  change IsIso (HomologicalComplex.homologyMap
    (excisionRelativeSingularChainMap A U) n)
  rw [← quasiIsoAt_iff_isIso_homologyMap]
  infer_instance

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/TopologicalRelativeUnion.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/ContractibleAmbient.lean ======
section


set_option autoImplicit false

open CategoryTheory
open CategoryTheory.Limits

namespace DifferentialGeometry.Topology.SphereSeparation

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem singularHomologyZeroAugmentation_naturality
    {X Y : TopCat} (f : X ⟶ Y) :
    HomologicalComplex.homologyMap (integerSingularChainMap f) 0 ≫
        Y.singularHomology₀ε (ModuleCat.of ℤ ℤ) =
      X.singularHomology₀ε (ModuleCat.of ℤ ℤ) := by
  let K := integerSingularChainComplex X
  let L := integerSingularChainComplex Y
  apply (cancel_epi (K.homologyπ 0)).1
  rw [HomologicalComplex.homologyπ_naturality_assoc]
  apply (cancel_epi K.cycles₀Iso.inv).1
  apply Sigma.hom_ext
  intro x
  let SX := TopCat.toSSet.obj X
  have hlift :
      SX.ιChainComplex x ≫ K.cycles₀Iso.inv =
        K.liftCycles (SX.ιChainComplex x) 0 (by simp) (by simp) := by
    apply (cancel_mono (K.iCycles 0)).1
    rw [HomologicalComplex.liftCycles_i]
    change SX.ιChainComplex x ≫
      (K.cycles₀Iso.inv ≫ K.cycles₀Iso.hom) = SX.ιChainComplex x
    rw [K.cycles₀Iso.inv_hom_id]
    exact Category.comp_id _
  change SX.ιChainComplex x ≫ K.cycles₀Iso.inv ≫
      HomologicalComplex.cyclesMap (integerSingularChainMap f) 0 ≫
        L.homologyπ 0 ≫ Y.singularHomology₀ε (ModuleCat.of ℤ ℤ) =
    SX.ιChainComplex x ≫ K.cycles₀Iso.inv ≫
      K.homologyπ 0 ≫ X.singularHomology₀ε (ModuleCat.of ℤ ℤ)
  rw [← Category.assoc, hlift,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  calc
    _ = 𝟙 (ModuleCat.of ℤ ℤ) := by
      change HomologicalComplex.liftCycles
          ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℤ ℤ))
          ((TopCat.toSSet.obj X).ιChainComplex x ≫
            (SSet.chainComplexMap (TopCat.toSSet.map f)
              (ModuleCat.of ℤ ℤ)).f 0)
          0 (by simp) (by simp) ≫
        HomologicalComplex.homologyπ
            ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℤ ℤ)) 0 ≫
          (TopCat.toSSet.obj Y).homology₀ε (ModuleCat.of ℤ ℤ) =
        𝟙 (ModuleCat.of ℤ ℤ)
      simpa only [SSet.ι_chainComplexMap_f] using
        SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε
          (TopCat.toSSet.obj Y) (ModuleCat.of ℤ ℤ)
          ((TopCat.toSSet.map f).app _ x)
    _ = SX.ιChainComplex x ≫ K.cycles₀Iso.inv ≫
          K.homologyπ 0 ≫ X.singularHomology₀ε (ModuleCat.of ℤ ℤ) := by
      rw [← Category.assoc, hlift]
      symm
      exact SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε
        (TopCat.toSSet.obj X) (ModuleCat.of ℤ ℤ) x

@[reassoc]
theorem subspaceSingularHomologyMap_comp_augmentation
    {X : Type} [TopologicalSpace X] (A : Set X) :
    subspaceSingularHomologyMap A 0 ≫
        (TopCat.of X).singularHomology₀ε (ModuleCat.of ℤ ℤ) =
      (TopCat.of A).singularHomology₀ε (ModuleCat.of ℤ ℤ) :=
  singularHomologyZeroAugmentation_naturality
    (topologicalSubspaceInclusion A)

noncomputable def reducedSingularH0IsoKernelSubspaceMap
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (A : Set X) :
    reducedSingularH0 (TopCat.of A) ≅
      kernel (subspaceSingularHomologyMap A 0) :=
  kernel.mapIso
    (f := (TopCat.of A).singularHomology₀ε (ModuleCat.of ℤ ℤ))
    (f' := subspaceSingularHomologyMap A 0)
    (p := Iso.refl _)
    (q := (asIso ((TopCat.of X).singularHomology₀ε
      (ModuleCat.of ℤ ℤ))).symm)
    (by
      apply (cancel_mono ((TopCat.of X).singularHomology₀ε
        (ModuleCat.of ℤ ℤ))).1
      change (((TopCat.of A).singularHomology₀ε (ModuleCat.of ℤ ℤ) ≫
          inv ((TopCat.of X).singularHomology₀ε (ModuleCat.of ℤ ℤ))) ≫
            (TopCat.of X).singularHomology₀ε (ModuleCat.of ℤ ℤ)) =
        ((𝟙 _ ≫ subspaceSingularHomologyMap A 0) ≫
          (TopCat.of X).singularHomology₀ε (ModuleCat.of ℤ ℤ))
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id,
        Category.id_comp, subspaceSingularHomologyMap_comp_augmentation])

noncomputable def relativeBoundaryToKernelSubspaceMap
    {X : Type} [TopologicalSpace X] (A : Set X) :
    relativeSingularHomologyOfSubspace A 1 ⟶
      kernel (subspaceSingularHomologyMap A 0) :=
  kernel.lift
    (subspaceSingularHomologyMap A 0)
    (relativeSingularBoundary A 0)
    (by
      exact (relativeSingularChainSequence_shortExact A).δ_comp
        1 0 (by simp))

theorem epi_relativeBoundaryToKernelSubspaceMap
    {X : Type} [TopologicalSpace X] (A : Set X) :
    Epi (relativeBoundaryToKernelSubspaceMap A) := by
  exact (relativeSingularHomology_exact_at_subspace A 0).epi_kernelLift

theorem mono_relativeBoundaryToKernelSubspaceMap
    {X : Type} [TopologicalSpace X] (A : Set X)
    (hH1 : IsZero (integerSingularHomology (TopCat.of X) 1)) :
    Mono (relativeBoundaryToKernelSubspaceMap A) := by
  have habs : absoluteToRelativeSingularHomology A 1 = 0 :=
    hH1.eq_of_src _ _
  let _ : Mono (relativeSingularBoundary A 0) :=
    (relativeSingularHomology_exact_at_relative A 0).mono_g habs
  exact mono_of_mono_fac
    (kernel.lift_ι
      (subspaceSingularHomologyMap A 0)
      (relativeSingularBoundary A 0)
      (by
        exact (relativeSingularChainSequence_shortExact A).δ_comp
          1 0 (by simp)))

theorem isIso_relativeBoundaryToKernelSubspaceMap
    {X : Type} [TopologicalSpace X] (A : Set X)
    (hH1 : IsZero (integerSingularHomology (TopCat.of X) 1)) :
    IsIso (relativeBoundaryToKernelSubspaceMap A) := by
  let _ : Epi (relativeBoundaryToKernelSubspaceMap A) :=
    epi_relativeBoundaryToKernelSubspaceMap A
  let _ : Mono (relativeBoundaryToKernelSubspaceMap A) :=
    mono_relativeBoundaryToKernelSubspaceMap A hH1
  exact isIso_of_mono_of_epi _

noncomputable def relativeH1IsoReducedH0
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (A : Set X)
    (hH1 : IsZero (integerSingularHomology (TopCat.of X) 1)) :
    relativeSingularHomologyOfSubspace A 1 ≅
      reducedSingularH0 (TopCat.of A) := by
  let _ := isIso_relativeBoundaryToKernelSubspaceMap A hH1
  exact asIso (relativeBoundaryToKernelSubspaceMap A) ≪≫
    (reducedSingularH0IsoKernelSubspaceMap A).symm

theorem reducedSingularH0IsoInt_of_relativeH1
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (A : Set X)
    (hH1 : IsZero (integerSingularHomology (TopCat.of X) 1))
    (hrel : Nonempty
      (relativeSingularHomologyOfSubspace A 1 ≅ ModuleCat.of ℤ ℤ)) :
    Nonempty
      (reducedSingularH0 (TopCat.of A) ≅ ModuleCat.of ℤ ℤ) := by
  obtain ⟨e⟩ := hrel
  exact ⟨(relativeH1IsoReducedH0 A hH1).symm ≪≫ e⟩


theorem isZero_integerSingularHomology_one_of_contractible
    (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    IsZero (integerSingularHomology (TopCat.of X) 1) := by
  let e := singularChainsHomotopyEquivSingleZeroOfContractible X
  exact IsZero.of_iso
    (HomologicalComplex.isZero_single_obj_homology
      (ComplexShape.down ℕ) 0
      (ModuleCat.of ℤ ℤ) 1 (by omega))
    (e.toHomologyIso 1)

theorem hasAlexanderDualityH0Certificate_of_relativeH1
    (e : SphereTwo → EuclideanThree)
    (hrel : Nonempty
      (relativeSingularHomologyOfSubspace
          ({x : EuclideanThree | x ∉ Set.range e} : Set EuclideanThree) 1 ≅
        ModuleCat.of ℤ ℤ)) :
    HasAlexanderDualityH0Certificate e := by
  exact reducedSingularH0IsoInt_of_relativeH1
    ({x : EuclideanThree | x ∉ Set.range e} : Set EuclideanThree)
    (isZero_integerSingularHomology_one_of_contractible EuclideanThree)
    hrel

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/ContractibleAmbient.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/SphereH1.lean ======
section


set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace DifferentialGeometry.Topology.SphereSeparation

theorem isZero_mayerVietorisMiddleHomology_one
    {X : Type} [TopologicalSpace X] (A B : Set X)
    (hA : IsZero (integerSingularHomology (TopCat.of A) 1))
    (hB : IsZero (integerSingularHomology (TopCat.of B) 1)) :
    IsZero
      ((integerSingularChains_isPushout_subspaces A B).shortComplex.X₂.homology 1) := by
  let H := HomologicalComplex.homologyFunctor
    (ModuleCat ℤ) (ComplexShape.down ℕ) 1
  let : H.Additive := inferInstance
  let : PreservesFiniteBiproducts H :=
    Functor.preservesFiniteBiproductsOfAdditive H
  let : PreservesBinaryBiproduct
      (integerSingularChainComplex (TopCat.of A))
      (integerSingularChainComplex (TopCat.of B)) H :=
    preservesBinaryBiproduct_of_preservesBiproduct H _ _
  apply IsZero.of_iso _
    (H.mapBiprod
      (integerSingularChainComplex (TopCat.of A))
      (integerSingularChainComplex (TopCat.of B)))
  exact (biprod_isZero_iff _ _).2 ⟨hA, hB⟩

theorem mono_homologyMap_intersectionToLeft_zero
    {X : Type} [TopologicalSpace X] (A B : Set X)
    [PathConnectedSpace (A ∩ B : Set X)] :
    Mono (HomologicalComplex.homologyMap
      (singularChainsIntersectionToLeft A B) 0) := by
  rw [singularChainsIntersectionToLeft_eq_chainMap]
  let f := topologicalIntersectionToLeft A B
  let : IsIso ((TopCat.of (A ∩ B : Set X)).singularHomology₀ε
      (ModuleCat.of ℤ ℤ)) := inferInstance
  let hεmono : Mono ((TopCat.of (A ∩ B : Set X)).singularHomology₀ε
      (ModuleCat.of ℤ ℤ)) := IsIso.mono_of_iso _
  exact @mono_of_mono_fac _ _ _ _ _ _ _ _ hεmono
    (singularHomologyZeroAugmentation_naturality f)

theorem mono_mayerVietorisIntersectionHomologyMap_zero
    {X : Type} [TopologicalSpace X] (A B : Set X)
    [PathConnectedSpace (A ∩ B : Set X)] :
    Mono (HomologicalComplex.homologyMap
      (integerSingularChains_isPushout_subspaces A B).shortComplex.f 0) := by
  let left := singularChainsIntersectionToLeft A B
  let right := singularChainsIntersectionToRight A B
  change Mono (HomologicalComplex.homologyMap
    (biprod.lift left (-right)) 0)
  let p :
      (integerSingularChains (TopCat.of A) ⊞
          integerSingularChains (TopCat.of B)) ⟶
        integerSingularChains (TopCat.of A) := biprod.fst
  have : Mono (HomologicalComplex.homologyMap left 0) :=
    mono_homologyMap_intersectionToLeft_zero A B
  have hcomp :
      HomologicalComplex.homologyMap
          (biprod.lift left (-right)) 0 ≫
        HomologicalComplex.homologyMap p 0 =
      HomologicalComplex.homologyMap left 0 := by
    rw [← HomologicalComplex.homologyMap_comp]
    rw [biprod.lift_fst]
  have : Mono
      (HomologicalComplex.homologyMap
          (biprod.lift left (-right)) 0 ≫
        HomologicalComplex.homologyMap p 0) := by
    rw [hcomp]
    infer_instance
  exact mono_of_mono_fac hcomp

noncomputable def singularMayerVietorisBoundaryOneZero
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    (smallSingularChainComplex (TopCat.of X) A B).homology 1 ⟶
      (integerSingularChainComplex (TopCat.of (A ∩ B : Set X))).homology 0 :=
  (integerSingularChains_mayerVietoris_shortExact_subspaces A B).δ
    1 0 (by simp)

theorem mono_singularMayerVietorisBoundaryOneZero_of_memberVanishing
    {X : Type} [TopologicalSpace X] (A B : Set X)
    (hA : IsZero (integerSingularHomology (TopCat.of A) 1))
    (hB : IsZero (integerSingularHomology (TopCat.of B) 1)) :
    Mono (singularMayerVietorisBoundaryOneZero A B) := by
  let hS := integerSingularChains_mayerVietoris_shortExact_subspaces A B
  apply (hS.homology_exact₃ 1 0 (by simp)).mono_g
  exact (isZero_mayerVietorisMiddleHomology_one A B hA hB).eq_of_src _ _

@[reassoc]
theorem singularMayerVietorisBoundaryOneZero_comp
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    singularMayerVietorisBoundaryOneZero A B ≫
        HomologicalComplex.homologyMap
          (integerSingularChains_isPushout_subspaces A B).shortComplex.f 0 = 0 := by
  exact (integerSingularChains_mayerVietoris_shortExact_subspaces A B).δ_comp
    1 0 (by simp)

theorem singularMayerVietorisBoundaryOneZero_eq_zero
    {X : Type} [TopologicalSpace X] (A B : Set X)
    [PathConnectedSpace (A ∩ B : Set X)] :
    singularMayerVietorisBoundaryOneZero A B = 0 := by
  exact
    ((integerSingularChains_mayerVietoris_shortExact_subspaces A B
      ).homology_exact₁ 1 0 (by simp)).mono_g_iff.mp
        (mono_mayerVietorisIntersectionHomologyMap_zero A B)

theorem isZero_smallSingularHomology_one_of_memberVanishing
    (X : TopCat) (A B : Set X)
    [PathConnectedSpace (A ∩ B : Set X)]
    (hA : IsZero (integerSingularHomology (TopCat.of A) 1))
    (hB : IsZero (integerSingularHomology (TopCat.of B) 1)) :
    IsZero ((smallSingularChainComplex X A B).homology 1) := by
  let δ := singularMayerVietorisBoundaryOneZero A B
  have : Mono δ :=
    mono_singularMayerVietorisBoundaryOneZero_of_memberVanishing A B hA hB
  have hδzero : δ = 0 :=
    singularMayerVietorisBoundaryOneZero_eq_zero A B
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_mono δ).1
  simp [hδzero]

theorem isZero_integerSingularHomology_one_of_openCover
    (X : TopCat) (A B : Set X)
    (hAopen : IsOpen A) (hBopen : IsOpen B)
    (hcover : A ∪ B = Set.univ)
    [PathConnectedSpace (A ∩ B : Set X)]
    (hA : IsZero (integerSingularHomology (TopCat.of A) 1))
    (hB : IsZero (integerSingularHomology (TopCat.of B) 1)) :
    IsZero (integerSingularHomology X 1) := by
  have hsmall : IsZero ((smallSingularChainComplex X A B).homology 1) :=
    isZero_smallSingularHomology_one_of_memberVanishing X A B hA hB
  have hq : QuasiIso (smallSingularChainInclusion X A B) :=
    quasiIso_smallSingularChainInclusion X A B hAopen hBopen hcover
  let : QuasiIso (smallSingularChainInclusion X A B) := hq
  let : IsIso (HomologicalComplex.homologyMap
      (smallSingularChainInclusion X A B) 1) := inferInstance
  exact IsZero.of_iso hsmall
    (asIso (HomologicalComplex.homologyMap
      (smallSingularChainInclusion X A B) 1)).symm




noncomputable def sphereTwoNorthPoint : SphereTwo :=
  ⟨EuclideanSpace.single 0 1, by simp [SphereTwo]⟩


noncomputable def sphereTwoSouthPoint : SphereTwo :=
  ⟨EuclideanSpace.single 0 (-1), by simp [SphereTwo]⟩


theorem sphereTwoNorthPoint_ne_southPoint :
    sphereTwoNorthPoint ≠ sphereTwoSouthPoint := by
  intro h
  have hcoord := congrArg (fun x : SphereTwo ↦ x.1 0) h
  norm_num [sphereTwoNorthPoint, sphereTwoSouthPoint] at hcoord

theorem sphereTwoPunctureIntersection_pathConnectedSpace
    (p q : SphereTwo) (hpq : p ≠ q) :
    PathConnectedSpace
      (({p}ᶜ : Set SphereTwo) ∩ {q}ᶜ : Set SphereTwo) := by
  let qp : ({p}ᶜ : Set SphereTwo) := ⟨q, by simp [hpq.symm]⟩
  let e := sphereTwoPunctureHomeomorph p
  let a : EuclideanPlane := e qp
  let er : ({qp}ᶜ : Set ({p}ᶜ : Set SphereTwo)) ≃ₜ
      ({a}ᶜ : Set EuclideanPlane) :=
    e.subtype (by
      intro x
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · intro hx h
        exact hx (e.injective h)
      · intro hx h
        exact hx (congrArg e h))
  let E : (({p}ᶜ : Set SphereTwo) ∩ {q}ᶜ : Set SphereTwo) ≃ₜ
      ({a}ᶜ : Set EuclideanPlane) :=
    (Homeomorph.setCongr (sphereTwoPuncture_inter p q)).trans
      ((twoPointComplHomeomorphNestedCompl p q hpq).trans er)
  have hrank : 1 < Module.rank ℝ EuclideanPlane := by
    rw [← Module.finrank_eq_rank']
    norm_num [EuclideanPlane, Module.finrank_fin_fun]
  let : PathConnectedSpace ({a}ᶜ : Set EuclideanPlane) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_compl_singleton_of_one_lt_rank hrank a)
  exact E.symm.surjective.pathConnectedSpace E.symm.continuous

theorem isZero_integerSingularHomology_sphereTwo_one :
    IsZero (integerSingularHomology (TopCat.of SphereTwo) 1) := by
  let p := sphereTwoNorthPoint
  let q := sphereTwoSouthPoint
  have hpq : p ≠ q := sphereTwoNorthPoint_ne_southPoint
  let : ContractibleSpace ({p}ᶜ : Set SphereTwo) :=
    sphereTwoPuncture_contractible p
  let : ContractibleSpace ({q}ᶜ : Set SphereTwo) :=
    sphereTwoPuncture_contractible q
  let : PathConnectedSpace
      (({p}ᶜ : Set SphereTwo) ∩ {q}ᶜ : Set SphereTwo) :=
    sphereTwoPunctureIntersection_pathConnectedSpace p q hpq
  exact isZero_integerSingularHomology_one_of_openCover
    (TopCat.of SphereTwo) ({p}ᶜ : Set SphereTwo) {q}ᶜ
    (isOpen_sphereTwoPuncture p) (isOpen_sphereTwoPuncture q)
    (sphereTwoPunctureCover hpq)
    (isZero_integerSingularHomology_one_of_contractible _)
    (isZero_integerSingularHomology_one_of_contractible _)

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/SphereH1.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/ManifoldInverseFunction.lean ======
section


set_option autoImplicit false

open Function Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.SphereSeparation

theorem exists_nhds_isOpenEmbedding_domRestrict_of_contMDiffAt_of_bijective_mfderiv
    {E F H G M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace H] [TopologicalSpace G]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    [I.Boundaryless] [J.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N]
    {n : ℕ∞ω}
    {f : M → N} {x : M}
    (hn : n ≠ 0)
    (hf : ContMDiffAt I J n f x)
    (hbij : Function.Bijective (mfderiv I J f x)) :
    ∃ U ∈ 𝓝 x, IsOpen U ∧
      Topology.IsOpenEmbedding (U.domRestrict f) := by
  let g : E → F := writtenInExtChartAt I J x f
  let a : E := extChartAt I x x
  have hgContWithin : ContDiffWithinAt ℝ n g (Set.range I) a := by
    simpa [g, a] using (contMDiffAt_iff.mp hf).2
  have hgCont : ContDiffAt ℝ n g a := by
    rw [I.range_eq_univ, contDiffWithinAt_univ] at hgContWithin
    exact hgContWithin
  let D : E →L[ℝ] F := fderiv ℝ g a
  have hmf : mfderiv I J f x = D := by
    rw [(hf.mdifferentiableAt hn).mfderiv_abuse]
    rw [I.range_eq_univ, fderivWithin_univ]
  have hDbij : Function.Bijective D := by
    rw [← hmf]
    exact hbij
  let L : E ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hDbij.1)
    (LinearMap.range_eq_top.mpr hDbij.2)
  have hgDerivD : HasFDerivAt g D a :=
    (hgCont.differentiableAt hn).hasFDerivAt
  have hL : (L : E →L[ℝ] F) = D := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have hgDeriv : HasFDerivAt g (L : E →L[ℝ] F) a := by
    rw [hL]
    exact hgDerivD
  let φ : OpenPartialHomeomorph E F :=
    hgCont.toOpenPartialHomeomorph g hgDeriv hn
  let c : OpenPartialHomeomorph M E :=
    (chartAt H x).transHomeomorph I.toHomeomorph
  let d : OpenPartialHomeomorph N F :=
    (chartAt G (f x)).transHomeomorph J.toHomeomorph
  have hfxSource : f x ∈ d.source := by
    simp [d, OpenPartialHomeomorph.transHomeomorph_source]
  have hpre : f ⁻¹' d.source ∈ 𝓝 x :=
    (contMDiffAt_iff.mp hf).1.preimage_mem_nhds
      (d.open_source.mem_nhds hfxSource)
  obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp hpre
  let cV : OpenPartialHomeomorph M E := c.restrOpen V hVopen
  let e : OpenPartialHomeomorph M N := (cV.trans φ).trans d.symm
  have hcxSource : cV x ∈ φ.source := by
    change a ∈ φ.source
    exact hgCont.mem_toOpenPartialHomeomorph_source hgDeriv hn
  have hphi_cx : φ (cV x) = d (f x) := by
    change g (c x) = d (f x)
    simp only [g, writtenInExtChartAt, Function.comp_apply]
    rw [show c x = extChartAt I x x by rfl]
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
    rfl
  have hxe : x ∈ e.source := by
    change x ∈ ((cV.trans φ).trans d.symm).source
    rw [OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.trans_source]
    refine ⟨⟨?_, hcxSource⟩, ?_⟩
    · exact ⟨mem_chart_source (H := H) x, hxV⟩
    · change φ (cV x) ∈ d.target
      rw [hphi_cx]
      exact d.map_source hfxSource
  have heq : Set.EqOn f e e.source := by
    intro y hy
    have hycV : y ∈ cV.source := by
      exact hy.1.1
    have hyV : y ∈ V := hycV.2
    have hyfSource : f y ∈ d.source := hVsub hyV
    change f y = d.symm (φ (cV y))
    have hphi : φ (cV y) = d (f y) := by
      change g (c y) = d (f y)
      simp only [g, writtenInExtChartAt, Function.comp_apply]
      rw [show c y = extChartAt I x y by rfl]
      rw [(extChartAt I x).left_inv (by simpa [c,
        OpenPartialHomeomorph.transHomeomorph_source] using hycV.1)]
      rfl
    rw [hphi, d.left_inv hyfSource]
  have hlocal : IsLocalHomeomorphOn f ({x} : Set M) := by
    apply IsLocalHomeomorphOn.mk f {x}
    intro y hy
    have hyx : y = x := by simpa using hy
    subst y
    exact ⟨e, hxe, heq⟩
  obtain ⟨ef, hxef, hfun⟩ := hlocal x (by simp)
  refine ⟨ef.source, ef.open_source.mem_nhds hxef, ef.open_source, ?_⟩
  rw [hfun]
  exact ef.isOpenEmbedding_restrict

theorem exists_nhds_injOn_of_contMDiffAt_of_bijective_mfderiv
    {E F H G M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace H] [TopologicalSpace G]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    [I.Boundaryless] [J.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N]
    {n : ℕ∞ω}
    {f : M → N} {x : M}
    (hn : n ≠ 0)
    (hf : ContMDiffAt I J n f x)
    (hbij : Function.Bijective (mfderiv I J f x)) :
    ∃ U ∈ 𝓝 x, Set.InjOn f U := by
  obtain ⟨U, hU, -, hUemb⟩ :=
    exists_nhds_isOpenEmbedding_domRestrict_of_contMDiffAt_of_bijective_mfderiv
      I J hn hf hbij
  exact ⟨U, hU, Set.injOn_iff_injective.mpr hUemb.injective⟩

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/ManifoldInverseFunction.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/TubularBicollar.lean ======
section


set_option autoImplicit false

open Function Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.SphereSeparation


def normalFieldParametrization
    (e ν : SphereTwo → EuclideanThree) : SphereTwo × ℝ → EuclideanThree :=
  fun z ↦ e z.1 + z.2 • ν z.1

@[simp]
theorem normalFieldParametrization_zero
    (e ν : SphereTwo → EuclideanThree) (p : SphereTwo) :
    normalFieldParametrization e ν (p, 0) = e p := by
  simp [normalFieldParametrization]


def normalZeroSection : Set (SphereTwo × ℝ) :=
  Set.range fun p : SphereTwo ↦ (p, (0 : ℝ))


theorem isCompact_normalZeroSection : IsCompact normalZeroSection := by
  rw [normalZeroSection, ← Set.image_univ]
  exact isCompact_univ.image (continuous_id.prodMk continuous_const)

theorem exists_uniform_axial_interval_subset
    {U : Set (SphereTwo × ℝ)} (hU : IsOpen U)
    (hzero : normalZeroSection ⊆ U) :
    ∃ a : ℝ, 0 < a ∧ Set.univ ×ˢ Ioo (-a) a ⊆ U := by
  have hprod : (Set.univ : Set SphereTwo) ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨p, t⟩ ⟨-, ht⟩
    have ht0 : t = 0 := by simpa using ht
    subst t
    exact hzero ⟨p, rfl⟩
  obtain ⟨u, v, hu, hv, huniv, hzero_v, huv⟩ :=
    generalized_tube_lemma (s := (Set.univ : Set SphereTwo))
      isCompact_univ (t := ({0} : Set ℝ)) isCompact_singleton hU hprod
  have hv_nhds : v ∈ 𝓝 (0 : ℝ) :=
    hv.mem_nhds (hzero_v (by simp))
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp hv_nhds
  refine ⟨a, ha, ?_⟩
  intro z hz
  apply huv
  refine ⟨huniv (by simp), hball ?_⟩
  simpa [Real.ball_zero_eq_Ioo] using hz.2

theorem contMDiff_normalFieldParametrization
    {e ν : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (hν : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ ν) :
    ContMDiff
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
        (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersSelf ℝ EuclideanThree) ∞
      (normalFieldParametrization e ν) := by
  exact (he.contMDiff.comp contMDiff_fst).add
    ((contMDiff_snd.smul (hν.comp contMDiff_fst)))

theorem mvfderiv_normalFieldParametrization_zero_apply
    {e ν : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (hν : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ ν)
    (p : SphereTwo)
    (v : TangentSpace
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
        (modelWithCornersSelf ℝ ℝ)) (p, 0)) :
    NormedSpace.fromTangentSpace (normalFieldParametrization e ν (p, 0))
      (mfderiv
        ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
          (modelWithCornersSelf ℝ ℝ))
        (modelWithCornersSelf ℝ EuclideanThree)
        (normalFieldParametrization e ν) (p, 0) v) =
        mvfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) e p v.1 +
          v.2 • ν p := by
  have hF : MDifferentiableAt
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
        (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersSelf ℝ EuclideanThree)
      (normalFieldParametrization e ν) (p, 0) :=
    (contMDiff_normalFieldParametrization he hν (p, 0)).mdifferentiableAt
      (by simp)
  have hfirst :
      NormedSpace.fromTangentSpace (normalFieldParametrization e ν (p, 0))
        (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          (modelWithCornersSelf ℝ EuclideanThree)
          (fun z : SphereTwo ↦ normalFieldParametrization e ν (z, 0)) p v.1) =
        mvfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) e p v.1 := by
    rw [show (fun z : SphereTwo ↦ normalFieldParametrization e ν (z, 0)) = e by
      funext z
      simp [normalFieldParametrization]]
    rw [normalFieldParametrization_zero]
    rfl
  have hsecond :
      NormedSpace.fromTangentSpace (normalFieldParametrization e ν (p, 0))
        (mfderiv (modelWithCornersSelf ℝ ℝ)
          (modelWithCornersSelf ℝ EuclideanThree)
          (fun y : ℝ ↦ normalFieldParametrization e ν (p, y)) 0 v.2) =
        v.2 • ν p := by
    rw [mfderiv_eq_fderiv]
    have hd := ((hasFDerivAt_const (x := (0 : ℝ)) (c := e p)).add
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (ν p))).fderiv
    have hd' : fderiv ℝ (fun y : ℝ ↦ e p + y • ν p) 0 =
        0 + (ContinuousLinearMap.id ℝ ℝ).smulRight (ν p) := by
      convert hd using 1
      ext y
      simp
    rw [show (fun y : ℝ ↦ normalFieldParametrization e ν (p, y)) =
        (fun y : ℝ ↦ e p + y • ν p) by rfl]
    rw [hd']
    rw [zero_add]
    rw [normalFieldParametrization_zero]
    rfl
  rw [mfderiv_prod_eq_add_apply hF, map_add, hfirst, hsecond]

theorem injective_mfderiv_normalFieldParametrization_zero
    {e ν : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (hν : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ ν)
    (hνnormal : ∀ p, ν p ∈ embeddedSphereNormalLine e p)
    (hνne : ∀ p, ν p ≠ 0)
    (p : SphereTwo) :
    Function.Injective
      (mfderiv
        ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
          (modelWithCornersSelf ℝ ℝ))
        (modelWithCornersSelf ℝ EuclideanThree)
        (normalFieldParametrization e ν) (p, (0 : ℝ))) := by
  intro v w hvw
  have hvw' := congrArg
    (NormedSpace.fromTangentSpace
      (normalFieldParametrization e ν (p, 0))) hvw
  rw [mvfderiv_normalFieldParametrization_zero_apply he hν p v,
    mvfderiv_normalFieldParametrization_zero_apply he hν p w] at hvw'
  let A := mvfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) e p
  let v₁ : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p := v.1
  let w₁ : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p := w.1
  let v₂ : ℝ := v.2
  let w₂ : ℝ := w.2
  have hvw_components : A v₁ + v₂ • ν p = A w₁ + w₂ • ν p := by
    simpa [A, v₁, w₁, v₂, w₂] using hvw'
  have hcommon : A (v₁ - w₁) = (w₂ - v₂) • ν p := by
    rw [map_sub, sub_smul]
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa [add_comm] using hvw_components
  have htangent : A (v₁ - w₁) ∈ embeddedSphereTangentPlane e p := by
    exact ⟨v₁ - w₁, rfl⟩
  have hnormal : A (v₁ - w₁) ∈ embeddedSphereNormalLine e p := by
    rw [hcommon]
    exact Submodule.smul_mem _ _ (hνnormal p)
  have hcommon_zero : A (v₁ - w₁) = 0 := by
    have hb : A (v₁ - w₁) ∈ (⊥ : Submodule ℝ EuclideanThree) :=
      (isCompl_embeddedSphereTangentPlane_normalLine e p).disjoint.le_bot
        ⟨htangent, hnormal⟩
    simpa using hb
  have hAinj : Function.Injective A :=
    injective_mvfderiv_of_isImmersionAtOfComplement_real
      (isImmersionAtOfComplement_real_of_isSmoothEmbedding he p)
  have hfst : v₁ = w₁ := by
    apply sub_eq_zero.mp
    apply hAinj
    rw [map_zero]
    exact hcommon_zero
  have hsnd : v₂ = w₂ := by
    apply smul_left_injective ℝ (hνne p)
    simpa [hfst] using hvw_components
  apply Prod.ext
  · change v₁ = w₁
    exact hfst
  · change v₂ = w₂
    exact hsnd

theorem bijective_mfderiv_normalFieldParametrization_zero
    {e ν : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (hν : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ ν)
    (hνnormal : ∀ p, ν p ∈ embeddedSphereNormalLine e p)
    (hνne : ∀ p, ν p ≠ 0)
    (p : SphereTwo) :
    Function.Bijective
      (mfderiv
        ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
          (modelWithCornersSelf ℝ ℝ))
        (modelWithCornersSelf ℝ EuclideanThree)
        (normalFieldParametrization e ν) (p, 0)) := by
  let L := mfderiv
    ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
      (modelWithCornersSelf ℝ ℝ))
    (modelWithCornersSelf ℝ EuclideanThree)
    (normalFieldParametrization e ν) (p, (0 : ℝ))
  have hinj : Function.Injective L :=
    injective_mfderiv_normalFieldParametrization_zero
      he hν hνnormal hνne p
  let finiteSource : FiniteDimensional ℝ
      (TangentSpace
        ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
          (modelWithCornersSelf ℝ ℝ)) (p, (0 : ℝ))) := by
    change FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)
    infer_instance
  let finiteTarget : FiniteDimensional ℝ
      (TangentSpace (modelWithCornersSelf ℝ EuclideanThree)
        (normalFieldParametrization e ν (p, (0 : ℝ)))) := by
    change FiniteDimensional ℝ EuclideanThree
    infer_instance
  have hdim : Module.finrank ℝ
      (TangentSpace
        ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
          (modelWithCornersSelf ℝ ℝ)) (p, (0 : ℝ))) =
      Module.finrank ℝ
        (TangentSpace (modelWithCornersSelf ℝ EuclideanThree)
          (normalFieldParametrization e ν (p, (0 : ℝ)))) := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
      Module.finrank ℝ EuclideanThree
    norm_num [EuclideanThree, Module.finrank_fin_fun]
  refine ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj

noncomputable def normalFieldParametrizationDifferentialLinearEquiv
    {e ν : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (hν : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ ν)
    (hνnormal : ∀ p, ν p ∈ embeddedSphereNormalLine e p)
    (hνne : ∀ p, ν p ≠ 0)
    (p : SphereTwo) :
    TangentSpace
        ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
          (modelWithCornersSelf ℝ ℝ)) (p, (0 : ℝ)) ≃ₗ[ℝ]
      TangentSpace (modelWithCornersSelf ℝ EuclideanThree)
        (normalFieldParametrization e ν (p, (0 : ℝ))) := by
  let L := mfderiv
    ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
      (modelWithCornersSelf ℝ ℝ))
    (modelWithCornersSelf ℝ EuclideanThree)
    (normalFieldParametrization e ν) (p, (0 : ℝ))
  exact LinearEquiv.ofBijective L.toLinearMap
    (bijective_mfderiv_normalFieldParametrization_zero
      he hν hνnormal hνne p)

theorem isOpenEmbedding_normalFieldParametrization_restrict
    {e ν : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (hν : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ ν)
    {S : Set (SphereTwo × ℝ)} (hS : IsOpen S)
    (hinj : Set.InjOn (normalFieldParametrization e ν) S)
    (hlocal : IsLocalDiffeomorphOn
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
        (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersSelf ℝ EuclideanThree) ∞
      (normalFieldParametrization e ν) S) :
    Topology.IsOpenEmbedding
      (fun z : S ↦ normalFieldParametrization e ν z.1) := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (contMDiff_normalFieldParametrization he hν).continuous.comp
      continuous_subtype_val
  · intro x y hxy
    exact Subtype.ext (hinj x.2 y.2 hxy)
  · intro O hO
    rw [show (fun z : S ↦ normalFieldParametrization e ν z.1) '' O =
        normalFieldParametrization e ν '' (Subtype.val '' O) by
      ext y
      simp]
    have hOambient : IsOpen (Subtype.val '' O) :=
      hS.isOpenMap_subtype_val O hO
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨x, hxO, rfl⟩
    rcases hxO with ⟨z, hzO, rfl⟩
    obtain ⟨Φ, hzΦ, heq⟩ := hlocal ⟨z.1, z.2⟩
    let A : Set (SphereTwo × ℝ) := (Subtype.val '' O) ∩ Φ.source
    refine ⟨Φ '' A, ?_, ?_, ?_⟩
    · rintro q ⟨r, hr, rfl⟩
      exact ⟨r, hr.1, heq hr.2⟩
    · exact Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (hOambient.inter Φ.open_source) inter_subset_right
    · exact ⟨z.1, ⟨⟨z, hzO, rfl⟩, hzΦ⟩, (heq hzΦ).symm⟩

theorem isOpenEmbedding_normalFieldParametrization_restrict_of_local
    {e ν : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (hν : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ ν)
    {S : Set (SphereTwo × ℝ)} (hS : IsOpen S)
    (hinj : Set.InjOn (normalFieldParametrization e ν) S)
    (hlocal : ∀ x ∈ S, ∃ U : Set (SphereTwo × ℝ),
      IsOpen U ∧ x ∈ U ∧
        Topology.IsOpenEmbedding
          (U.domRestrict (normalFieldParametrization e ν))) :
    Topology.IsOpenEmbedding
      (fun z : S ↦ normalFieldParametrization e ν z.1) := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (contMDiff_normalFieldParametrization he hν).continuous.comp
      continuous_subtype_val
  · intro x y hxy
    exact Subtype.ext (hinj x.2 y.2 hxy)
  · intro O hO
    rw [show (fun z : S ↦ normalFieldParametrization e ν z.1) '' O =
        normalFieldParametrization e ν '' (Subtype.val '' O) by
      ext y
      simp]
    have hOambient : IsOpen (Subtype.val '' O) :=
      hS.isOpenMap_subtype_val O hO
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨x, hxO, rfl⟩
    have hxS : x ∈ S := by
      rcases hxO with ⟨z, -, rfl⟩
      exact z.2
    obtain ⟨U, hUopen, hxU, hUemb⟩ := hlocal x hxS
    let A : Set U := Subtype.val ⁻¹' (Subtype.val '' O)
    have hAopen : IsOpen A := hOambient.preimage continuous_subtype_val
    refine ⟨U.domRestrict (normalFieldParametrization e ν) '' A, ?_, ?_, ?_⟩
    · rintro q ⟨z, hzA, rfl⟩
      exact ⟨z.1, hzA, rfl⟩
    · exact hUemb.isOpenMap A hAopen
    · exact ⟨⟨x, hxU⟩, hxO, rfl⟩

theorem exists_uniform_injective_normal_strip
    {e ν : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (hν : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ ν)
    (hlocal : ∀ p : SphereTwo,
      ∃ U ∈ 𝓝 (p, (0 : ℝ)),
        Set.InjOn (normalFieldParametrization e ν) U) :
    ∃ a : ℝ, 0 < a ∧
      Set.InjOn (normalFieldParametrization e ν)
        (Set.univ ×ˢ Ioo (-a) a) := by
  have hzero_inj : Set.InjOn (normalFieldParametrization e ν)
      normalZeroSection := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hpq
    apply Prod.ext
    · exact he.isEmbedding.injective (by simpa using hpq)
    · rfl
  have hFcont : Continuous (normalFieldParametrization e ν) :=
    (contMDiff_normalFieldParametrization he hν).continuous
  obtain ⟨U, hUopen, hzeroU, hUinj⟩ :=
    hzero_inj.exists_isOpen_superset isCompact_normalZeroSection
      (fun _ _ ↦ hFcont.continuousAt) (by
        rintro _ ⟨p, rfl⟩
        exact hlocal p)
  obtain ⟨a, ha, hstripU⟩ :=
    exists_uniform_axial_interval_subset hUopen hzeroU
  exact ⟨a, ha, hUinj.mono hstripU⟩

theorem exists_uniform_injective_normal_strip_of_normalField
    {e ν : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (hν : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ ν)
    (hνnormal : ∀ p, ν p ∈ embeddedSphereNormalLine e p)
    (hνne : ∀ p, ν p ≠ 0) :
    ∃ a : ℝ, 0 < a ∧
      Set.InjOn (normalFieldParametrization e ν)
        (Set.univ ×ˢ Ioo (-a) a) := by
  apply exists_uniform_injective_normal_strip he hν
  intro p
  exact exists_nhds_injOn_of_contMDiffAt_of_bijective_mfderiv
    ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
      (modelWithCornersSelf ℝ ℝ))
    (modelWithCornersSelf ℝ EuclideanThree) (by simp)
    (contMDiff_normalFieldParametrization he hν).contMDiffAt
    (bijective_mfderiv_normalFieldParametrization_zero
      he hν hνnormal hνne p)

theorem exists_uniform_normal_bicollar_of_localDiffeomorphAt_zero
    {e ν : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (hν : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ ν)
    (hlocalzero : ∀ p : SphereTwo,
      IsLocalDiffeomorphAt
        ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
          (modelWithCornersSelf ℝ ℝ))
        (modelWithCornersSelf ℝ EuclideanThree) ∞
        (normalFieldParametrization e ν) (p, (0 : ℝ))) :
    ∃ a : ℝ, 0 < a ∧
      Topology.IsOpenEmbedding
        (fun z : (Set.univ ×ˢ Ioo (-a) a : Set (SphereTwo × ℝ)) ↦
          normalFieldParametrization e ν z.1) := by
  choose Φ hΦmem hΦeq using hlocalzero
  let V : Set (SphereTwo × ℝ) := ⋃ p : SphereTwo, (Φ p).source
  have hVopen : IsOpen V := by
    exact isOpen_iUnion fun p ↦ (Φ p).open_source
  have hzeroV : normalZeroSection ⊆ V := by
    rintro _ ⟨p, rfl⟩
    exact mem_iUnion.mpr ⟨p, hΦmem p⟩
  have hlocalV : IsLocalDiffeomorphOn
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
        (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersSelf ℝ EuclideanThree) ∞
      (normalFieldParametrization e ν) V := by
    rintro ⟨x, hxV⟩
    rcases mem_iUnion.mp hxV with ⟨p, hxp⟩
    exact ⟨Φ p, hxp, hΦeq p⟩
  have hzero_inj : Set.InjOn (normalFieldParametrization e ν)
      normalZeroSection := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hpq
    apply Prod.ext
    · exact he.isEmbedding.injective (by simpa using hpq)
    · rfl
  have hFcont : Continuous (normalFieldParametrization e ν) :=
    (contMDiff_normalFieldParametrization he hν).continuous
  have hlocalinj : ∀ x ∈ normalZeroSection,
      ∃ U ∈ 𝓝 x, Set.InjOn (normalFieldParametrization e ν) U := by
    rintro _ ⟨p, rfl⟩
    refine ⟨(Φ p).source, (Φ p).open_source.mem_nhds (hΦmem p), ?_⟩
    intro x hx y hy hxy
    apply (Φ p).toOpenPartialHomeomorph.injOn hx hy
    change (Φ p).toPartialEquiv x = (Φ p).toPartialEquiv y
    exact (hΦeq p hx).symm.trans (hxy.trans (hΦeq p hy))
  obtain ⟨U, hUopen, hzeroU, hUinj⟩ :=
    hzero_inj.exists_isOpen_superset isCompact_normalZeroSection
      (fun _ _ ↦ hFcont.continuousAt) hlocalinj
  have hzeroUV : normalZeroSection ⊆ U ∩ V :=
    fun _ hx ↦ ⟨hzeroU hx, hzeroV hx⟩
  obtain ⟨a, ha, hstrip⟩ :=
    exists_uniform_axial_interval_subset (hUopen.inter hVopen) hzeroUV
  let S : Set (SphereTwo × ℝ) := Set.univ ×ˢ Ioo (-a) a
  have hSopen : IsOpen S := isOpen_univ.prod isOpen_Ioo
  have hSU : S ⊆ U := fun x hx ↦ (hstrip hx).1
  have hSV : S ⊆ V := fun x hx ↦ (hstrip hx).2
  refine ⟨a, ha, ?_⟩
  change Topology.IsOpenEmbedding
    (fun z : S ↦ normalFieldParametrization e ν z.1)
  exact isOpenEmbedding_normalFieldParametrization_restrict he hν hSopen
    (hUinj.mono hSU) (fun x ↦ hlocalV ⟨x.1, hSV x.2⟩)

theorem exists_uniform_normal_bicollar
    {e ν : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (hν : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ ν)
    (hνnormal : ∀ p, ν p ∈ embeddedSphereNormalLine e p)
    (hνne : ∀ p, ν p ≠ 0) :
    ∃ a : ℝ, 0 < a ∧
      Topology.IsOpenEmbedding
        (fun z : (Set.univ ×ˢ Ioo (-a) a : Set (SphereTwo × ℝ)) ↦
          normalFieldParametrization e ν z.1) := by
  have hpoint : ∀ p : SphereTwo,
      ∃ U ∈ 𝓝 (p, (0 : ℝ)), IsOpen U ∧
        Topology.IsOpenEmbedding
          (U.domRestrict (normalFieldParametrization e ν)) := by
    intro p
    exact
      exists_nhds_isOpenEmbedding_domRestrict_of_contMDiffAt_of_bijective_mfderiv
        ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod
          (modelWithCornersSelf ℝ ℝ))
        (modelWithCornersSelf ℝ EuclideanThree) (by simp)
        (contMDiff_normalFieldParametrization he hν).contMDiffAt
        (bijective_mfderiv_normalFieldParametrization_zero
          he hν hνnormal hνne p)
  choose U hUnhds hUopen hUemb using hpoint
  let V : Set (SphereTwo × ℝ) := ⋃ p : SphereTwo, U p
  have hVopen : IsOpen V := isOpen_iUnion hUopen
  have hzeroV : normalZeroSection ⊆ V := by
    rintro _ ⟨p, rfl⟩
    exact mem_iUnion.mpr ⟨p, mem_of_mem_nhds (hUnhds p)⟩
  have hlocalV : ∀ x ∈ V, ∃ W : Set (SphereTwo × ℝ),
      IsOpen W ∧ x ∈ W ∧
        Topology.IsOpenEmbedding
          (W.domRestrict (normalFieldParametrization e ν)) := by
    intro x hxV
    rcases mem_iUnion.mp hxV with ⟨p, hxp⟩
    exact ⟨U p, hUopen p, hxp, hUemb p⟩
  have hzero_inj : Set.InjOn (normalFieldParametrization e ν)
      normalZeroSection := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hpq
    apply Prod.ext
    · exact he.isEmbedding.injective (by simpa using hpq)
    · rfl
  have hFcont : Continuous (normalFieldParametrization e ν) :=
    (contMDiff_normalFieldParametrization he hν).continuous
  have hlocalinj : ∀ x ∈ normalZeroSection,
      ∃ W ∈ 𝓝 x, Set.InjOn (normalFieldParametrization e ν) W := by
    rintro _ ⟨p, rfl⟩
    exact ⟨U p, hUnhds p,
      Set.injOn_iff_injective.mpr (hUemb p).injective⟩
  obtain ⟨G, hGopen, hzeroG, hGinj⟩ :=
    hzero_inj.exists_isOpen_superset isCompact_normalZeroSection
      (fun _ _ ↦ hFcont.continuousAt) hlocalinj
  have hzeroGV : normalZeroSection ⊆ G ∩ V :=
    fun _ hx ↦ ⟨hzeroG hx, hzeroV hx⟩
  obtain ⟨a, ha, hstrip⟩ :=
    exists_uniform_axial_interval_subset (hGopen.inter hVopen) hzeroGV
  let S : Set (SphereTwo × ℝ) := Set.univ ×ˢ Ioo (-a) a
  have hSopen : IsOpen S := isOpen_univ.prod isOpen_Ioo
  have hSG : S ⊆ G := fun x hx ↦ (hstrip hx).1
  have hSV : S ⊆ V := fun x hx ↦ (hstrip hx).2
  refine ⟨a, ha, ?_⟩
  change Topology.IsOpenEmbedding
    (fun z : S ↦ normalFieldParametrization e ν z.1)
  exact isOpenEmbedding_normalFieldParametrization_restrict_of_local
    he hν hSopen (hGinj.mono hSG) (fun x hx ↦ hlocalV x (hSV hx))

theorem exists_uniform_normal_bicollar_product
    {e ν : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (hν : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ ν)
    (hνnormal : ∀ p, ν p ∈ embeddedSphereNormalLine e p)
    (hνne : ∀ p, ν p ≠ 0) :
    ∃ a : ℝ, 0 < a ∧
      Topology.IsOpenEmbedding
        (fun z : SphereTwo × (Ioo (-a) a : Set ℝ) ↦
          e z.1 + z.2.1 • ν z.1) := by
  obtain ⟨a, ha, hcollar⟩ :=
    exists_uniform_normal_bicollar he hν hνnormal hνne
  let domainEquiv :
      SphereTwo × (Ioo (-a) a : Set ℝ) ≃ₜ
        (Set.univ ×ˢ Ioo (-a) a : Set (SphereTwo × ℝ)) :=
    (((Homeomorph.Set.univ SphereTwo).symm.prodCongr
      (Homeomorph.refl (Ioo (-a) a : Set ℝ))).trans
        (Homeomorph.Set.prod (Set.univ : Set SphereTwo) (Ioo (-a) a)).symm)
  refine ⟨a, ha, ?_⟩
  have hcomp := hcollar.comp domainEquiv.isOpenEmbedding
  simpa [domainEquiv, normalFieldParametrization, Function.comp_def] using hcomp

theorem exists_partialDiffeomorph_normalFieldParametrization
    {e ν : SphereTwo → EuclideanThree} (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hν : ContMDiff (𝓡 2) (𝓡 3) ∞ ν)
    (hνnormal : ∀ p, ν p ∈ embeddedSphereNormalLine e p) (hνne : ∀ p, ν p ≠ 0) :
    ∃ Φ : _root_.PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
        (SphereTwo × ℝ) EuclideanThree ∞,
      normalZeroSection ⊆ Φ.source ∧ Φ.toFun = normalFieldParametrization e ν := by
  have hF := contMDiff_normalFieldParametrization he hν
  have hlocal : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      (normalFieldParametrization e ν) normalZeroSection := by
    rintro ⟨_, p, rfl⟩
    let T : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanThree :=
      mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalFieldParametrization e ν) (p, 0)
    have hbij := bijective_mfderiv_normalFieldParametrization_zero he hν hνnormal hνne p
    let A := ContinuousLinearEquiv.ofBijective T
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    apply Manifold.isLocalDiffeomorphAt_of_hasMFDerivAt_equiv
      (normalFieldParametrization e ν) hF (p, 0) A
    convert! (hF.mdifferentiable (by simp) (p, 0)).hasMFDerivAt using 1
  have hinj : InjOn (normalFieldParametrization e ν) normalZeroSection := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hpq
    exact Prod.ext (he.isEmbedding.injective (by simpa using hpq)) rfl
  let p : SphereTwo := ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm]
    simp⟩
  exact DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hlocal isCompact_normalZeroSection ⟨(p, 0), mem_range_self _⟩ hinj

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/TubularBicollar.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/OpenThreeSpace.lean ======
section


set_option autoImplicit false

open Function Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem range_equiv_comp
    {X Y Z : Type*} (h : Y ≃ Z) (f : X → Y) :
    Set.range (h ∘ f) = h '' Set.range f := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨f x, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩

noncomputable def topologicalSphereSidesOpenThreeSpace
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    (e : SphereTwo → N)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    (hcount : HasTwoComplementComponents (ψ ∘ e))
    (happroach :
      let p := complementPairOfComponentCount
        ((isCompact_range
          (ψ.continuous.comp he.contMDiff.continuous)).isClosed.isOpen_compl)
        hcount
      Set.range (ψ ∘ e) ⊆ closure p.left ∧
        Set.range (ψ ∘ e) ⊆ closure p.right) :
    SphereSides (Set.range e) := by
  have hcompact : IsCompact (Set.range (ψ ∘ e)) :=
    isCompact_range (ψ.continuous.comp he.contMDiff.continuous)
  let p : ComplementPair (Set.range (ψ ∘ e)) :=
    complementPairOfComponentCount hcompact.isClosed.isOpen_compl hcount
  let dℝ : SphereSides (Set.range (ψ ∘ e)) :=
    sphereSidesOfComplementPair hcompact p happroach.1 happroach.2
  have hrange : Set.range (ψ ∘ e) = ψ '' Set.range e :=
    range_equiv_comp ψ.toEquiv e
  have hback : ψ.symm '' Set.range (ψ ∘ e) = Set.range e := by
    rw [hrange]
    rw [Set.image_image]
    simp only [ψ.symm_apply_apply, Set.image_id']
  rw [← hback]
  exact dℝ.imageDiffeomorph ψ.symm

noncomputable def topologicalSphereSidesOpenThreeSpaceOfLocallyTwoSided
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    [IsManifold (𝓘(ℝ, EuclideanThree)) ∞ EuclideanThree]
    (e : SphereTwo → N)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    (hcount : HasTwoComplementComponents (ψ ∘ e))
    (hlocal : LocallyTwoSided (Set.range (ψ ∘ e))) :
    SphereSides (Set.range e) := by
  have heℝ : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞
      (ψ ∘ e) :=
    he.postcomp_diffeomorph ψ
  let dℝ : SphereSides (Set.range (ψ ∘ e)) :=
    topologicalSphereSidesOfComponentCountOfLocallyTwoSided
      (ψ ∘ e) heℝ hcount hlocal
  have hrange : Set.range (ψ ∘ e) = ψ '' Set.range e :=
    range_equiv_comp ψ.toEquiv e
  have hback : ψ.symm '' Set.range (ψ ∘ e) = Set.range e := by
    rw [hrange, Set.image_image]
    simp only [ψ.symm_apply_apply, Set.image_id']
  rw [← hback]
  exact dℝ.imageDiffeomorph ψ.symm

noncomputable def topologicalSphereSidesOpenThreeSpaceOfAlexanderDualityCertificate
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    (e : SphereTwo → N)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    (hAD : HasAlexanderDualityH0Certificate (ψ ∘ e)) :
    SphereSides (Set.range e) := by
  have heℝ : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞
      (ψ ∘ e) :=
    he.postcomp_diffeomorph ψ
  let dℝ : SphereSides (Set.range (ψ ∘ e)) :=
    topologicalSphereSidesOfAlexanderDuality (ψ ∘ e) heℝ hAD
  have hrange : Set.range (ψ ∘ e) = ψ '' Set.range e :=
    range_equiv_comp ψ.toEquiv e
  have hback : ψ.symm '' Set.range (ψ ∘ e) = Set.range e := by
    rw [hrange, Set.image_image]
    simp only [ψ.symm_apply_apply, Set.image_id']
  rw [← hback]
  exact dℝ.imageDiffeomorph ψ.symm

theorem topologicalSphereSidesOpenThreeSpace_unique
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    (e : SphereTwo → N)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    (hcount : HasTwoComplementComponents (ψ ∘ e))
    (happroach :
      let p := complementPairOfComponentCount
        ((isCompact_range
          (ψ.continuous.comp he.contMDiff.continuous)).isClosed.isOpen_compl)
        hcount
      Set.range (ψ ∘ e) ⊆ closure p.left ∧
        Set.range (ψ ∘ e) ⊆ closure p.right)
    (d : SphereSides (Set.range e)) :
    d = topologicalSphereSidesOpenThreeSpace e he ψ hcount happroach :=
  SphereSides.unique _ _

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/OpenThreeSpace.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/NestingSeparation.lean ======
section


set_option autoImplicit false

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphereSeparation

theorem disjoint_spheres_nested_openThreeSpace_of_alexanderDuality
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    (e₁ e₂ : SphereTwo → N)
    (he₁ : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e₁)
    (he₂ : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e₂)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    (hAD₁ : HasAlexanderDualityH0Certificate (ψ ∘ e₁))
    (hAD₂ : HasAlexanderDualityH0Certificate (ψ ∘ e₂))
    (hdisjoint : Disjoint (Set.range e₁) (Set.range e₂))
    (hmeet :
      let d₁ := topologicalSphereSidesOpenThreeSpaceOfAlexanderDualityCertificate
        e₁ he₁ ψ hAD₁
      let d₂ := topologicalSphereSidesOpenThreeSpaceOfAlexanderDualityCertificate
        e₂ he₂ ψ hAD₂
      (d₁.compactSide ∩ d₂.compactSide).Nonempty) :
    let d₁ := topologicalSphereSidesOpenThreeSpaceOfAlexanderDualityCertificate
      e₁ he₁ ψ hAD₁
    let d₂ := topologicalSphereSidesOpenThreeSpaceOfAlexanderDualityCertificate
      e₂ he₂ ψ hAD₂
    Xor
      (closure d₁.compactSide ⊂ d₂.compactSide ∧
        d₂.compactSide = interior (closure d₂.compactSide) ∧
        closure d₁.compactSide ⊂ closure d₂.compactSide)
      (closure d₂.compactSide ⊂ d₁.compactSide ∧
        d₁.compactSide = interior (closure d₁.compactSide) ∧
        closure d₂.compactSide ⊂ closure d₁.compactSide) := by
  let d₁ := topologicalSphereSidesOpenThreeSpaceOfAlexanderDualityCertificate
    e₁ he₁ ψ hAD₁
  let d₂ := topologicalSphereSidesOpenThreeSpaceOfAlexanderDualityCertificate
    e₂ he₂ ψ hAD₂
  exact d₁.disjoint_sides_strictly_nested d₂ hdisjoint
    (isConnected_range he₁.contMDiff.continuous)
    (isConnected_range he₂.contMDiff.continuous) hmeet

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/NestingSeparation.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/SeparationAssembly.lean ======
section


set_option autoImplicit false

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphereSeparation

noncomputable def smoothSphereSidesOpenThreeSpaceOfAlexanderDualityCertificate
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    [IsManifold (modelWithCornersSelf ℝ EuclideanThree) ∞ N]
    (e : SphereTwo → N)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    (hAD : HasAlexanderDualityH0Certificate (ψ ∘ e)) :
    SmoothSphereSides (Set.range e) := by
  let d := topologicalSphereSidesOpenThreeSpaceOfAlexanderDualityCertificate
    e he ψ hAD
  exact {
    toSphereSides := d
    compactClosureSmooth := compactSmoothSideClosure he d
    endClosureSmooth := endSmoothSideClosure he d
  }

theorem smoothSphereSides_side_sets_unique
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    {S : Set N} (d₁ d₂ : SmoothSphereSides S) :
    d₁.compactSide = d₂.compactSide ∧ d₁.endSide = d₂.endSide :=
  SphereSides.side_sets_unique d₁.toSphereSides d₂.toSphereSides

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/SeparationAssembly.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/BicollarRelativeHomology.lean ======
section


set_option autoImplicit false

open CategoryTheory
open CategoryTheory.Limits
open Set

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem bicollar_finTwo_eq_zero_or_one (i : Fin 2) :
    i = 0 ∨ i = 1 := by
  refine Fin.cases (Or.inl rfl) (fun j ↦ ?_) i
  exact Fin.cases (Or.inr rfl) (fun k ↦ Fin.elim0 k) j


def centralSliceComplementLower {a : ℝ} (ha : 0 < a) :
    Set ((zeroSliceDomain ha)ᶜ : Set (SphereTwo × AxialInterval a)) :=
  {x | x.1.2 < axialZero ha}


def centralSliceComplementUpper {a : ℝ} (ha : 0 < a) :
    Set ((zeroSliceDomain ha)ᶜ : Set (SphereTwo × AxialInterval a)) :=
  {x | axialZero ha < x.1.2}

private theorem centralSliceComplementLower_isOpen {a : ℝ} (ha : 0 < a) :
    IsOpen (centralSliceComplementLower ha) := by
  exact isOpen_lt (by fun_prop) (by fun_prop)

private theorem centralSliceComplementUpper_isOpen {a : ℝ} (ha : 0 < a) :
    IsOpen (centralSliceComplementUpper ha) := by
  exact isOpen_lt (by fun_prop) (by fun_prop)

private theorem centralSliceComplementLower_compl {a : ℝ} (ha : 0 < a) :
    (centralSliceComplementLower ha)ᶜ = centralSliceComplementUpper ha := by
  ext x
  simp only [centralSliceComplementLower, centralSliceComplementUpper,
    mem_compl_iff, Set.mem_ofPred_eq]
  have hx : x.1.2 ≠ axialZero ha := by
    intro hx
    apply x.2
    exact ⟨Set.mem_univ _, hx⟩
  constructor
  · intro h
    exact lt_of_le_of_ne (le_of_not_gt h) hx.symm
  · exact fun h₁ h₂ ↦ (not_lt_of_ge (le_of_lt h₁)) h₂

private theorem centralSliceComplementUpper_compl {a : ℝ} (ha : 0 < a) :
    (centralSliceComplementUpper ha)ᶜ = centralSliceComplementLower ha := by
  rw [← centralSliceComplementLower_compl ha, compl_compl]

private theorem centralSliceComplementLower_isClopen {a : ℝ} (ha : 0 < a) :
    IsClopen (centralSliceComplementLower ha) := by
  refine ⟨?_, centralSliceComplementLower_isOpen ha⟩
  rw [← centralSliceComplementUpper_compl]
  exact (centralSliceComplementUpper_isOpen ha).isClosed_compl

private theorem centralSliceComplementUpper_isClopen {a : ℝ} (ha : 0 < a) :
    IsClopen (centralSliceComplementUpper ha) := by
  refine ⟨?_, centralSliceComplementUpper_isOpen ha⟩
  rw [← centralSliceComplementLower_compl]
  exact (centralSliceComplementLower_isOpen ha).isClosed_compl

private theorem subtypeVal_image_centralSliceComplementLower {a : ℝ}
    (ha : 0 < a) :
    Subtype.val '' centralSliceComplementLower ha =
      lowerHalfDomain (axialZero ha) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Set.mem_univ _, hy⟩
  · intro hx
    refine ⟨⟨x, ?_⟩, hx.2, rfl⟩
    intro hzero
    exact (ne_of_lt hx.2) hzero.2

private theorem subtypeVal_image_centralSliceComplementUpper {a : ℝ}
    (ha : 0 < a) :
    Subtype.val '' centralSliceComplementUpper ha =
      upperHalfDomain (axialZero ha) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Set.mem_univ _, hy⟩
  · intro hx
    refine ⟨⟨x, ?_⟩, hx.2, rfl⟩
    intro hzero
    exact (ne_of_gt hx.2) hzero.2

private theorem centralSliceComplementLower_isConnected {a : ℝ} (ha : 0 < a) :
    _root_.IsConnected (centralSliceComplementLower ha) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht⟩ := (lowerAxis_connected (axialZero ha)).nonempty
    obtain ⟨p, hp⟩ := isConnected_sphereTwo.nonempty
    exact ⟨⟨⟨p, t⟩, by
      intro hzero
      exact (ne_of_lt ht) hzero.2⟩, ht⟩
  · apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [subtypeVal_image_centralSliceComplementLower ha]
    exact (isConnected_sphereTwo.prod
      (lowerAxis_connected (axialZero ha))).isPreconnected

private theorem centralSliceComplementUpper_isConnected {a : ℝ} (ha : 0 < a) :
    _root_.IsConnected (centralSliceComplementUpper ha) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht⟩ := (upperAxis_connected (axialZero ha)).nonempty
    obtain ⟨p, hp⟩ := isConnected_sphereTwo.nonempty
    exact ⟨⟨⟨p, t⟩, by
      intro hzero
      exact (ne_of_gt ht) hzero.2⟩, ht⟩
  · apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [subtypeVal_image_centralSliceComplementUpper ha]
    exact (isConnected_sphereTwo.prod
      (upperAxis_connected (axialZero ha))).isPreconnected

noncomputable def centralSliceComplementComponentsEquivFinTwo
    {a : ℝ} (ha : 0 < a) :
    ConnectedComponents
        ((zeroSliceDomain ha)ᶜ : Set (SphereTwo × AxialInterval a)) ≃ Fin 2 := by
  let U : Fin 2 →
      Set ((zeroSliceDomain ha)ᶜ : Set (SphereTwo × AxialInterval a)) :=
    Fin.cases (centralSliceComplementLower ha)
      (fun _ ↦ centralSliceComplementUpper ha)
  apply ConnectedComponents.equivOfIsClopenOfIsConnected (U := U)
  · intro i
    rcases bicollar_finTwo_eq_zero_or_one i with rfl | rfl
    · exact centralSliceComplementLower_isClopen ha
    · exact centralSliceComplementUpper_isClopen ha
  · intro i j hij
    rcases bicollar_finTwo_eq_zero_or_one i with rfl | rfl <;>
      rcases bicollar_finTwo_eq_zero_or_one j with rfl | rfl
    · exact False.elim (hij rfl)
    · apply Set.disjoint_left.2
      intro x h₁ h₂
      change x.1.2 < axialZero ha at h₁
      change axialZero ha < x.1.2 at h₂
      exact (not_lt_of_ge (le_of_lt h₂)) h₁
    · apply Set.disjoint_left.2
      intro x h₁ h₂
      change axialZero ha < x.1.2 at h₁
      change x.1.2 < axialZero ha at h₂
      exact (not_lt_of_ge (le_of_lt h₁)) h₂
    · exact False.elim (hij rfl)
  · apply Set.eq_univ_of_forall
    intro x
    have hx : x.1.2 ≠ axialZero ha := by
      intro hx
      apply x.2
      exact ⟨Set.mem_univ _, hx⟩
    rcases lt_or_gt_of_ne hx with h | h
    · exact Set.mem_iUnion.2 ⟨0, h⟩
    · exact Set.mem_iUnion.2 ⟨1, h⟩
  · intro i
    rcases bicollar_finTwo_eq_zero_or_one i with rfl | rfl
    · exact centralSliceComplementLower_isConnected ha
    · exact centralSliceComplementUpper_isConnected ha

theorem centralSliceComplement_reducedSingularH0_iso_int
    {a : ℝ} (ha : 0 < a) :
    Nonempty
      (reducedSingularH0
          (TopCat.of
            ((zeroSliceDomain ha)ᶜ : Set (SphereTwo × AxialInterval a))) ≅
        ModuleCat.of ℤ ℤ) := by
  let _ : LocallyPathConnectedSpace SphereTwo :=
    ChartedSpace.locallyPathConnectedSpace
      (EuclideanSpace ℝ (Fin 2)) SphereTwo
  let _ : LocallyPathConnectedSpace (AxialInterval a) :=
    ChartedSpace.locallyPathConnectedSpace ℝ (AxialInterval a)
  let _ : LocallyPathConnectedSpace
      ((zeroSliceDomain ha)ᶜ : Set (SphereTwo × AxialInterval a)) := by
    apply IsOpen.locallyPathConnectedSpace
    exact (isClosed_univ.prod isClosed_singleton).isOpen_compl
  exact reducedSingularH0_iso_int_of_connectedComponents_equiv_fin_two
    (TopCat.of ((zeroSliceDomain ha)ᶜ :
      Set (SphereTwo × AxialInterval a)))
    (centralSliceComplementComponentsEquivFinTwo ha)


theorem axialInterval_contractibleSpace {a : ℝ} (ha : 0 < a) :
    ContractibleSpace (AxialInterval a) := by
  exact (convex_Ioo (-a) a).contractibleSpace
    ⟨0, neg_lt_zero.mpr ha, ha⟩

noncomputable def sphereTwoProductAxialHomotopyEquiv
    {a : ℝ} (ha : 0 < a) :
    ContinuousMap.HomotopyEquiv
      (SphereTwo × AxialInterval a) SphereTwo := by
  let _ : ContractibleSpace (AxialInterval a) :=
    axialInterval_contractibleSpace ha
  exact ((ContinuousMap.HomotopyEquiv.refl SphereTwo).prodCongr
      (Classical.choice (ContractibleSpace.hequiv_unit (AxialInterval a)))).trans
    (Homeomorph.prodUnique SphereTwo Unit).toHomotopyEquiv

theorem isZero_integerSingularHomology_sphereTwoProductAxial_one
    {a : ℝ} (ha : 0 < a)
    (hSphere : IsZero
      (integerSingularHomology (TopCat.of SphereTwo) 1)) :
    IsZero
      (integerSingularHomology
        (TopCat.of (SphereTwo × AxialInterval a)) 1) :=
  IsZero.of_iso hSphere
    ((singularChainHomotopyEquivOfHomotopyEquiv
      (sphereTwoProductAxialHomotopyEquiv ha)).toHomologyIso 1)

theorem isZero_integerSingularHomology_sphereTwo_one_of_cellularComparison
    (comparison : HomotopyEquiv
      (integerSingularChains (TopCat.of SphereTwo))
      sphereTwoCellularChainComplex) :
    IsZero (integerSingularHomology (TopCat.of SphereTwo) 1) := by
  have hzero0 : IsZero
      (((HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.down ℕ) 0).obj
        (ModuleCat.of ℤ ℤ)).X 1) :=
    HomologicalComplex.isZero_single_obj_X
      (ComplexShape.down ℕ) 0 (ModuleCat.of ℤ ℤ) 1 (by omega)
  have hzero2 : IsZero
      (((HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.down ℕ) 2).obj
        (ModuleCat.of ℤ ℤ)).X 1) :=
    HomologicalComplex.isZero_single_obj_X
      (ComplexShape.down ℕ) 2 (ModuleCat.of ℤ ℤ) 1 (by omega)
  have hX : IsZero (sphereTwoCellularChainComplex.X 1) := by
    let C₀ := (HomologicalComplex.single (ModuleCat ℤ)
      (ComplexShape.down ℕ) 0).obj (ModuleCat.of ℤ ℤ)
    let C₂ := (HomologicalComplex.single (ModuleCat ℤ)
      (ComplexShape.down ℕ) 2).obj (ModuleCat.of ℤ ℤ)
    let F := HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) 1
    have htarget : IsZero (F.obj C₀ ⊞ F.obj C₂) :=
      (biprod_isZero_iff _ _).2 ⟨hzero0, hzero2⟩
    exact IsZero.of_iso htarget (F.mapBiprod C₀ C₂)
  have hexact : sphereTwoCellularChainComplex.ExactAt 1 :=
    HomologicalComplex.ExactAt.of_isZero hX
  have hhom : IsZero (sphereTwoCellularChainComplex.homology 1) :=
    hexact.isZero_homology
  exact IsZero.of_iso hhom (comparison.toHomologyIso 1)

theorem centralSliceComplement_relativeH1_iso_int
    {a : ℝ} (ha : 0 < a)
    (hH1 : IsZero
      (integerSingularHomology
        (TopCat.of (SphereTwo × AxialInterval a)) 1)) :
    Nonempty
      (relativeSingularHomologyOfSubspace
          ((zeroSliceDomain ha)ᶜ : Set (SphereTwo × AxialInterval a)) 1 ≅
        ModuleCat.of ℤ ℤ) := by
  let _ : LocallyPathConnectedSpace SphereTwo :=
    ChartedSpace.locallyPathConnectedSpace
      (EuclideanSpace ℝ (Fin 2)) SphereTwo
  let _ : LocallyPathConnectedSpace (AxialInterval a) :=
    ChartedSpace.locallyPathConnectedSpace ℝ (AxialInterval a)
  let _ : ConnectedSpace SphereTwo :=
    connectedSpace_iff_univ.mpr isConnected_sphereTwo
  let _ : ConnectedSpace (AxialInterval a) := by
    exact Subtype.connectedSpace (isConnected_Ioo (by linarith))
  let _ : PathConnectedSpace (SphereTwo × AxialInterval a) := by
    exact pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact ⟨relativeH1IsoReducedH0
      ((zeroSliceDomain ha)ᶜ : Set (SphereTwo × AxialInterval a)) hH1 ≪≫
    Classical.choice (centralSliceComplement_reducedSingularH0_iso_int ha)⟩

theorem centralSliceComplement_relativeH1_iso_int_of_sphere
    {a : ℝ} (ha : 0 < a)
    (hSphere : IsZero
      (integerSingularHomology (TopCat.of SphereTwo) 1)) :
    Nonempty
      (relativeSingularHomologyOfSubspace
          ((zeroSliceDomain ha)ᶜ : Set (SphereTwo × AxialInterval a)) 1 ≅
        ModuleCat.of ℤ ℤ) :=
  centralSliceComplement_relativeH1_iso_int ha
    (isZero_integerSingularHomology_sphereTwoProductAxial_one ha hSphere)

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/BicollarRelativeHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/TubularExcision.lean ======
section


set_option autoImplicit false

open CategoryTheory
open CategoryTheory.Limits
open Set
open Topology

namespace DifferentialGeometry.Topology.SphereSeparation

noncomputable def openBicollarExcisionAmbientHomeomorph
    {a : ℝ} (Φ : SphereTwo × AxialInterval a → EuclideanThree)
    (hΦ : IsOpenEmbedding Φ) :
    SphereTwo × AxialInterval a ≃ₜ
      (((Set.range Φ)ᶜ)ᶜ : Set EuclideanThree) :=
  hΦ.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (by simp))

@[simp]
theorem openBicollarExcisionAmbientHomeomorph_coe
    {a : ℝ} (Φ : SphereTwo × AxialInterval a → EuclideanThree)
    (hΦ : IsOpenEmbedding Φ) (x : SphereTwo × AxialInterval a) :
    ((openBicollarExcisionAmbientHomeomorph Φ hΦ x :
      (((Set.range Φ)ᶜ)ᶜ : Set EuclideanThree)) : EuclideanThree) = Φ x :=
  by
    simp only [openBicollarExcisionAmbientHomeomorph,
      Homeomorph.trans_apply]
    exact hΦ.isEmbedding.toHomeomorph_apply_coe x

noncomputable def openBicollarExcisionSubspaceHomeomorph
    {a : ℝ} (ha : 0 < a)
    (e : SphereTwo → EuclideanThree)
    (Φ : SphereTwo × AxialInterval a → EuclideanThree)
    (hΦ : IsOpenEmbedding Φ)
    (hzero : ∀ p, Φ (p, axialZero ha) = e p) :
    ((zeroSliceDomain ha)ᶜ : Set (SphereTwo × AxialInterval a)) ≃ₜ
      subspaceOutside (Set.range e)ᶜ (Set.range Φ)ᶜ := by
  let h := openBicollarExcisionAmbientHomeomorph Φ hΦ
  apply h.subtype
  intro x
  change x ∉ zeroSliceDomain ha ↔ (h x).1 ∉ Set.range e
  rw [show (h x).1 = Φ x by
    exact openBicollarExcisionAmbientHomeomorph_coe Φ hΦ x]
  constructor
  · intro hx hxe
    rcases hxe with ⟨p, hp⟩
    have hp' : Φ x = Φ (p, axialZero ha) := by
      rw [hzero p]
      exact hp.symm
    have : x = (p, axialZero ha) := hΦ.injective hp'
    apply hx
    rw [this]
    exact ⟨Set.mem_univ _, rfl⟩
  · intro hx hxslice
    apply hx
    rcases hxslice with ⟨-, haxial⟩
    refine ⟨x.1, ?_⟩
    rw [← hzero x.1]
    congr
    exact haxial.symm


theorem range_subset_openBicollar_range
    {a : ℝ} (ha : 0 < a)
    (e : SphereTwo → EuclideanThree)
    (Φ : SphereTwo × AxialInterval a → EuclideanThree)
    (hzero : ∀ p, Φ (p, axialZero ha) = e p) :
    Set.range e ⊆ Set.range Φ := by
  rintro _ ⟨p, rfl⟩
  exact ⟨(p, axialZero ha), hzero p⟩

theorem openBicollar_excision_condition
    {a : ℝ} (ha : 0 < a)
    (e : SphereTwo → EuclideanThree)
    (Φ : SphereTwo × AxialInterval a → EuclideanThree)
    (hΦ : IsOpenEmbedding Φ)
    (hzero : ∀ p, Φ (p, axialZero ha) = e p) :
    closure (Set.range Φ)ᶜ ⊆ interior (Set.range e)ᶜ := by
  have hecont : Continuous e := by
    have hsection : Continuous
        (fun p : SphereTwo ↦ (p, axialZero ha)) := by fun_prop
    have hcomp : Continuous (fun p : SphereTwo ↦ Φ (p, axialZero ha)) :=
      hΦ.continuous.comp hsection
    simpa only [hzero] using hcomp
  have heclosed : IsClosed (Set.range e) :=
    (isCompact_range hecont).isClosed
  rw [hΦ.isOpen_range.isClosed_compl.closure_eq,
    heclosed.isOpen_compl.interior_eq]
  exact compl_subset_compl.mpr
    (range_subset_openBicollar_range ha e Φ hzero)

theorem isIso_openBicollar_relativeSingularHomologyMap
    {a : ℝ} (ha : 0 < a)
    (e : SphereTwo → EuclideanThree)
    (Φ : SphereTwo × AxialInterval a → EuclideanThree)
    (hΦ : IsOpenEmbedding Φ)
    (hzero : ∀ p, Φ (p, axialZero ha) = e p)
    (n : ℕ) :
    IsIso
      (relativeSingularHomologyMapOfSubspaces
        ⟨openBicollarExcisionAmbientHomeomorph Φ hΦ,
          (openBicollarExcisionAmbientHomeomorph Φ hΦ).continuous⟩
        ((zeroSliceDomain ha)ᶜ :
          Set (SphereTwo × AxialInterval a))
        (subspaceOutside (Set.range e)ᶜ (Set.range Φ)ᶜ)
        (fun x hx ↦
          (openBicollarExcisionSubspaceHomeomorph
            ha e Φ hΦ hzero ⟨x, hx⟩).2)
        n) := by
  apply isIso_relativeSingularHomologyMapOfSubspaces
  · exact (openBicollarExcisionAmbientHomeomorph Φ hΦ).isHomeomorph
  · let g := openBicollarExcisionSubspaceHomeomorph
      ha e Φ hΦ hzero
    convert g.isHomeomorph using 1
    funext x
    apply Subtype.ext
    rfl

theorem embeddedSphere_relativeH1_iso_int_of_openBicollar_of_sphereH1
    {a : ℝ} (ha : 0 < a)
    (e : SphereTwo → EuclideanThree)
    (Φ : SphereTwo × AxialInterval a → EuclideanThree)
    (hΦ : IsOpenEmbedding Φ)
    (hzero : ∀ p, Φ (p, axialZero ha) = e p)
    (hSphere : IsZero
      (integerSingularHomology (TopCat.of SphereTwo) 1)) :
    Nonempty
      (relativeSingularHomologyOfSubspace (Set.range e)ᶜ 1 ≅
        ModuleCat.of ℤ ℤ) := by
  let pairMap := relativeSingularHomologyMapOfSubspaces
    ⟨openBicollarExcisionAmbientHomeomorph Φ hΦ,
      (openBicollarExcisionAmbientHomeomorph Φ hΦ).continuous⟩
    ((zeroSliceDomain ha)ᶜ : Set (SphereTwo × AxialInterval a))
    (subspaceOutside (Set.range e)ᶜ (Set.range Φ)ᶜ)
    (fun x hx ↦
      (openBicollarExcisionSubspaceHomeomorph
        ha e Φ hΦ hzero ⟨x, hx⟩).2)
    1
  let _ : IsIso pairMap :=
    isIso_openBicollar_relativeSingularHomologyMap
      ha e Φ hΦ hzero 1
  let excisionMap := excisionRelativeSingularHomologyMap
    (Set.range e)ᶜ (Set.range Φ)ᶜ 1
  let _ : IsIso excisionMap :=
    singularExcisionFor (Set.range e)ᶜ (Set.range Φ)ᶜ
      (openBicollar_excision_condition ha e Φ hΦ hzero) 1
  exact ⟨(asIso excisionMap).symm ≪≫ (asIso pairMap).symm ≪≫
    Classical.choice
      (centralSliceComplement_relativeH1_iso_int_of_sphere ha hSphere)⟩

theorem embeddedSphere_relativeH1_iso_int_of_openBicollar
    {a : ℝ} (ha : 0 < a)
    (e : SphereTwo → EuclideanThree)
    (Φ : SphereTwo × AxialInterval a → EuclideanThree)
    (hΦ : IsOpenEmbedding Φ)
    (hzero : ∀ p, Φ (p, axialZero ha) = e p)
    (comparison : HomotopyEquiv
      (integerSingularChains (TopCat.of SphereTwo))
      sphereTwoCellularChainComplex) :
    Nonempty
      (relativeSingularHomologyOfSubspace (Set.range e)ᶜ 1 ≅
        ModuleCat.of ℤ ℤ) :=
  embeddedSphere_relativeH1_iso_int_of_openBicollar_of_sphereH1
    ha e Φ hΦ hzero
      (isZero_integerSingularHomology_sphereTwo_one_of_cellularComparison
        comparison)

theorem hasAlexanderDualityH0Certificate_of_openBicollar_of_sphereH1
    {a : ℝ} (ha : 0 < a)
    (e : SphereTwo → EuclideanThree)
    (Φ : SphereTwo × AxialInterval a → EuclideanThree)
    (hΦ : IsOpenEmbedding Φ)
    (hzero : ∀ p, Φ (p, axialZero ha) = e p)
    (hSphere : IsZero
      (integerSingularHomology (TopCat.of SphereTwo) 1)) :
    HasAlexanderDualityH0Certificate e :=
  hasAlexanderDualityH0Certificate_of_relativeH1 e
    (embeddedSphere_relativeH1_iso_int_of_openBicollar_of_sphereH1
      ha e Φ hΦ hzero hSphere)

theorem hasAlexanderDualityH0Certificate_of_openBicollar
    {a : ℝ} (ha : 0 < a)
    (e : SphereTwo → EuclideanThree)
    (Φ : SphereTwo × AxialInterval a → EuclideanThree)
    (hΦ : IsOpenEmbedding Φ)
    (hzero : ∀ p, Φ (p, axialZero ha) = e p)
    (comparison : HomotopyEquiv
      (integerSingularChains (TopCat.of SphereTwo))
      sphereTwoCellularChainComplex) :
    HasAlexanderDualityH0Certificate e :=
  hasAlexanderDualityH0Certificate_of_openBicollar_of_sphereH1
    ha e Φ hΦ hzero
      (isZero_integerSingularHomology_sphereTwo_one_of_cellularComparison
        comparison)

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/TubularExcision.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/BicollarCertificates.lean ======
section


set_option autoImplicit false

open Function Set Topology
open CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphereSeparation


noncomputable def axialRecenterRadius {a : ℝ} (c : AxialInterval a) : ℝ :=
  min ((c : ℝ) + a) (a - (c : ℝ)) / 2

theorem axialRecenterRadius_pos {a : ℝ} (c : AxialInterval a) :
    0 < axialRecenterRadius c := by
  apply div_pos
  · exact lt_min (by linarith [c.2.1]) (by linarith [c.2.2])
  · norm_num

private theorem axialRecenterRadius_lt_leftMargin
    {a : ℝ} (c : AxialInterval a) :
    axialRecenterRadius c < (c : ℝ) + a := by
  have hm : 0 < min ((c : ℝ) + a) (a - (c : ℝ)) :=
    lt_min (by linarith [c.2.1]) (by linarith [c.2.2])
  have hh : min ((c : ℝ) + a) (a - (c : ℝ)) / 2 <
      min ((c : ℝ) + a) (a - (c : ℝ)) := by linarith
  exact lt_of_lt_of_le hh (min_le_left _ _)

private theorem axialRecenterRadius_lt_rightMargin
    {a : ℝ} (c : AxialInterval a) :
    axialRecenterRadius c < a - (c : ℝ) := by
  have hm : 0 < min ((c : ℝ) + a) (a - (c : ℝ)) :=
    lt_min (by linarith [c.2.1]) (by linarith [c.2.2])
  have hh : min ((c : ℝ) + a) (a - (c : ℝ)) / 2 <
      min ((c : ℝ) + a) (a - (c : ℝ)) := by linarith
  exact lt_of_lt_of_le hh (min_le_right _ _)

def axialRecenter {a : ℝ} (c : AxialInterval a) :
    AxialInterval (axialRecenterRadius c) → AxialInterval a :=
  fun t ↦ ⟨(c : ℝ) + (t : ℝ),
    by
      have ht := t.2.1
      have hb := axialRecenterRadius_lt_leftMargin c
      linarith,
    by
      have ht := t.2.2
      have hb := axialRecenterRadius_lt_rightMargin c
      linarith⟩

@[simp]
theorem axialRecenter_coe {a : ℝ} (c : AxialInterval a)
    (t : AxialInterval (axialRecenterRadius c)) :
    (axialRecenter c t : ℝ) = (c : ℝ) + (t : ℝ) :=
  rfl


theorem axialRecenter_isOpenEmbedding {a : ℝ} (c : AxialInterval a) :
    IsOpenEmbedding (axialRecenter c) := by
  let g : AxialInterval (axialRecenterRadius c) → ℝ :=
    fun t ↦ (c : ℝ) + (t : ℝ)
  have hg : IsOpenEmbedding g := by
    exact (Homeomorph.addLeft (c : ℝ)).isOpenEmbedding.comp
      isOpen_Ioo.isOpenEmbedding_subtypeVal
  apply IsOpenEmbedding.of_comp (axialRecenter c)
    (AxialInterval a).2.isOpenEmbedding_subtypeVal
  convert hg using 1
  funext t
  rfl


def recenteredBicollar
    {N : Type*} {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N) (c : AxialInterval a) :
    SphereTwo × AxialInterval (axialRecenterRadius c) → N :=
  fun x ↦ Φ (x.1, axialRecenter c x.2)


theorem recenteredBicollar_isOpenEmbedding
    {N : Type*} [TopologicalSpace N] {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N) (c : AxialInterval a)
    (hΦ : IsOpenEmbedding Φ) :
    IsOpenEmbedding (recenteredBicollar Φ c) := by
  have hsource : IsOpenEmbedding
      (Prod.map (id : SphereTwo → SphereTwo) (axialRecenter c)) :=
    IsOpenEmbedding.id.prodMap (axialRecenter_isOpenEmbedding c)
  convert hΦ.comp hsource using 1
  funext x
  rfl

@[simp]
theorem recenteredBicollar_zeroSlice
    {N : Type*} {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N) (c : AxialInterval a)
    (p : SphereTwo) :
    recenteredBicollar Φ c
        (p, axialZero (axialRecenterRadius_pos c)) = Φ (p, c) := by
  apply congrArg Φ
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [axialRecenter, axialZero]

theorem hasAlexanderDualityH0Certificate_bicollarSlice_of_openEmbedding_of_sphereH1
    {a : ℝ} (Φ : SphereTwo × AxialInterval a → EuclideanThree)
    (hΦ : IsOpenEmbedding Φ) (c : AxialInterval a)
    (hSphere : IsZero
      (integerSingularHomology (TopCat.of SphereTwo) 1)) :
    HasAlexanderDualityH0Certificate (bicollarSliceMap Φ c) := by
  apply hasAlexanderDualityH0Certificate_of_openBicollar_of_sphereH1
    (axialRecenterRadius_pos c) (bicollarSliceMap Φ c)
    (recenteredBicollar Φ c)
    (recenteredBicollar_isOpenEmbedding Φ c hΦ)
  · intro p
    exact recenteredBicollar_zeroSlice Φ c p
  · exact hSphere

theorem hasAlexanderDualityH0Certificate_bicollarSlice_of_openEmbedding
    {a : ℝ} (Φ : SphereTwo × AxialInterval a → EuclideanThree)
    (hΦ : IsOpenEmbedding Φ) (c : AxialInterval a)
    (comparison : HomotopyEquiv
      (integerSingularChains (TopCat.of SphereTwo))
      sphereTwoCellularChainComplex) :
    HasAlexanderDualityH0Certificate (bicollarSliceMap Φ c) :=
  hasAlexanderDualityH0Certificate_bicollarSlice_of_openEmbedding_of_sphereH1
    Φ hΦ c
      (isZero_integerSingularHomology_sphereTwo_one_of_cellularComparison
        comparison)

theorem smoothBicollar_isOpenEmbedding
    {a : ℝ} (Φ : SphereTwo × AxialInterval a → EuclideanThree)
    (hΦ : Manifold.IsSmoothEmbedding
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ))
      (𝓘(ℝ, EuclideanThree)) ∞ Φ) :
    IsOpenEmbedding Φ := by
  refine ⟨hΦ.isEmbedding, ?_⟩
  have hrank :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
        Module.finrank ℝ EuclideanThree := by
    norm_num [Module.finrank_prod, Module.finrank_fin_fun, EuclideanThree]
  exact Manifold.isOpen_range_of_isSmoothEmbedding
    (I := ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ)))
    (J := 𝓘(ℝ, EuclideanThree)) hrank hΦ

theorem hasAlexanderDualityH0Certificate_bicollarSlice_of_smoothEmbedding_of_sphereH1
    {a : ℝ} (Φ : SphereTwo × AxialInterval a → EuclideanThree)
    (hΦ : Manifold.IsSmoothEmbedding
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ))
      (𝓘(ℝ, EuclideanThree)) ∞ Φ)
    (hSphere : IsZero
      (integerSingularHomology (TopCat.of SphereTwo) 1))
    (c : AxialInterval a) :
    HasAlexanderDualityH0Certificate (bicollarSliceMap Φ c) :=
  hasAlexanderDualityH0Certificate_bicollarSlice_of_openEmbedding_of_sphereH1
    Φ (smoothBicollar_isOpenEmbedding Φ hΦ) c hSphere

theorem hasAlexanderDualityH0Certificate_bicollarSlice_of_smoothEmbedding
    {a : ℝ} (Φ : SphereTwo × AxialInterval a → EuclideanThree)
    (hΦ : Manifold.IsSmoothEmbedding
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ))
      (𝓘(ℝ, EuclideanThree)) ∞ Φ)
    (comparison : HomotopyEquiv
      (integerSingularChains (TopCat.of SphereTwo))
      sphereTwoCellularChainComplex)
    (c : AxialInterval a) :
    HasAlexanderDualityH0Certificate (bicollarSliceMap Φ c) :=
  hasAlexanderDualityH0Certificate_bicollarSlice_of_smoothEmbedding_of_sphereH1
    Φ hΦ
      (isZero_integerSingularHomology_sphereTwo_one_of_cellularComparison
        comparison)
    c

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/BicollarCertificates.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/BicollarSeparationAssembly.lean ======
section


set_option autoImplicit false

open Function Set Topology
open CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphereSeparation

noncomputable def smoothSphereSidesOpenThreeSpaceOfOpenBicollarOfVanishingH1
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    [IsManifold (modelWithCornersSelf ℝ EuclideanThree) ∞ N]
    (e : SphereTwo → N)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    {a : ℝ} (ha : 0 < a)
    (Φ : SphereTwo × AxialInterval a → EuclideanThree)
    (hΦ : IsOpenEmbedding Φ)
    (hzero : ∀ p, Φ (p, axialZero ha) = ψ (e p))
    (hSphere : IsZero
      (integerSingularHomology (TopCat.of SphereTwo) 1)) :
    SmoothSphereSides (Set.range e) :=
  smoothSphereSidesOpenThreeSpaceOfAlexanderDualityCertificate e he ψ
    (hasAlexanderDualityH0Certificate_of_openBicollar_of_sphereH1
      ha (ψ ∘ e) Φ hΦ hzero hSphere)

noncomputable def smoothSphereSidesOpenThreeSpaceOfOpenBicollarOfCellularComparison
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    [IsManifold (modelWithCornersSelf ℝ EuclideanThree) ∞ N]
    (e : SphereTwo → N)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    {a : ℝ} (ha : 0 < a)
    (Φ : SphereTwo × AxialInterval a → EuclideanThree)
    (hΦ : IsOpenEmbedding Φ)
    (hzero : ∀ p, Φ (p, axialZero ha) = ψ (e p))
    (comparison : HomotopyEquiv
      (integerSingularChains (TopCat.of SphereTwo))
      sphereTwoCellularChainComplex) :
    SmoothSphereSides (Set.range e) :=
  smoothSphereSidesOpenThreeSpaceOfAlexanderDualityCertificate e he ψ
    (hasAlexanderDualityH0Certificate_of_openBicollar
      ha (ψ ∘ e) Φ hΦ hzero comparison)

theorem bicollar_sides_openThreeSpace_of_sphereH1
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    {a : ℝ} (ha : 0 < a)
    (Φ : SphereTwo × AxialInterval a → N)
    (hΦ : Manifold.IsSmoothEmbedding
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ))
      (𝓘(ℝ, EuclideanThree)) ∞ Φ)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    (hSphere : IsZero
      (integerSingularHomology (TopCat.of SphereTwo) 1)) :
    let hAD :=
      hasAlexanderDualityH0Certificate_bicollarSlice_of_smoothEmbedding_of_sphereH1
        (ψ ∘ Φ) (hΦ.postcomp_diffeomorph ψ) hSphere (axialZero ha)
    let d :=
      bicollarSliceSidesOpenThreeSpaceOfAlexanderDualityCertificate
        Φ hΦ ψ (axialZero ha) hAD
    Xor
      (negativeHalfImage Φ ha ⊆ d.compactSide ∧
        positiveHalfImage Φ ha ⊆ d.endSide)
      (negativeHalfImage Φ ha ⊆ d.endSide ∧
        positiveHalfImage Φ ha ⊆ d.compactSide) := by
  exact bicollar_sides_openThreeSpace_of_alexanderDuality
    ha Φ hΦ ψ
      (hasAlexanderDualityH0Certificate_bicollarSlice_of_smoothEmbedding_of_sphereH1
        (ψ ∘ Φ) (hΦ.postcomp_diffeomorph ψ) hSphere (axialZero ha))

theorem bicollar_sides_openThreeSpace_of_cellularComparison
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    {a : ℝ} (ha : 0 < a)
    (Φ : SphereTwo × AxialInterval a → N)
    (hΦ : Manifold.IsSmoothEmbedding
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ))
      (𝓘(ℝ, EuclideanThree)) ∞ Φ)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    (comparison : HomotopyEquiv
      (integerSingularChains (TopCat.of SphereTwo))
      sphereTwoCellularChainComplex) :
    let hAD :=
      hasAlexanderDualityH0Certificate_bicollarSlice_of_smoothEmbedding
        (ψ ∘ Φ) (hΦ.postcomp_diffeomorph ψ) comparison (axialZero ha)
    let d :=
      bicollarSliceSidesOpenThreeSpaceOfAlexanderDualityCertificate
        Φ hΦ ψ (axialZero ha) hAD
    Xor
      (negativeHalfImage Φ ha ⊆ d.compactSide ∧
        positiveHalfImage Φ ha ⊆ d.endSide)
      (negativeHalfImage Φ ha ⊆ d.endSide ∧
        positiveHalfImage Φ ha ⊆ d.compactSide) := by
  exact bicollar_sides_openThreeSpace_of_alexanderDuality
    ha Φ hΦ ψ
      (hasAlexanderDualityH0Certificate_bicollarSlice_of_smoothEmbedding
        (ψ ∘ Φ) (hΦ.postcomp_diffeomorph ψ) comparison (axialZero ha))

theorem bicollar_order_openThreeSpace_of_sphereH1
    {N : Type*} [TopologicalSpace N]
    [ChartedSpace EuclideanThree N] {a : ℝ} (ha : 0 < a)
    (Φ : SphereTwo × AxialInterval a → N)
    (hΦ : Manifold.IsSmoothEmbedding
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ))
      (𝓘(ℝ, EuclideanThree)) ∞ Φ)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    (hSphere : IsZero
      (integerSingularHomology (TopCat.of SphereTwo) 1))
    (o₀ :
      let hAD := fun c ↦
        hasAlexanderDualityH0Certificate_bicollarSlice_of_smoothEmbedding_of_sphereH1
          (ψ ∘ Φ) (hΦ.postcomp_diffeomorph ψ) hSphere c
      IsAxiallyOrientedAtZero ha Φ
        (bicollarSliceSidesOpenThreeSpaceOfAlexanderDualityCertificates Φ hΦ ψ hAD))
    {s t : AxialInterval a} (hst : s < t) :
    let hAD := fun c ↦
      hasAlexanderDualityH0Certificate_bicollarSlice_of_smoothEmbedding_of_sphereH1
        (ψ ∘ Φ) (hΦ.postcomp_diffeomorph ψ) hSphere c
    let d := bicollarSliceSidesOpenThreeSpaceOfAlexanderDualityCertificates Φ hΦ ψ hAD
    (closure (d s).compactSide ⊆ (d t).compactSide ∧
      (d t).compactSide = interior (closure (d t).compactSide)) ∧
    closure (d t).compactSide =
      closure (d s).compactSide ∪ closedSlabImage Φ s t ∧
    ((closedSlabImage Φ s t)ᶜ =
        (d s).compactSide ∪ (d t).endSide ∧
      Disjoint (d s).compactSide (d t).endSide) ∧
    closure (d s).compactSide ⊂ (d t).compactSide ∧
    closure (d s).compactSide ⊂ closure (d t).compactSide := by
  let _ : T2Space N := ψ.symm.toHomeomorph.t2Space
  let hAD := fun c ↦
    hasAlexanderDualityH0Certificate_bicollarSlice_of_smoothEmbedding_of_sphereH1
      (ψ ∘ Φ) (hΦ.postcomp_diffeomorph ψ) hSphere c
  exact bicollar_order_openThreeSpace_of_alexanderDuality
    ha Φ hΦ ψ hAD o₀ hst

theorem bicollar_order_openThreeSpace_of_cellularComparison
    {N : Type*} [TopologicalSpace N]
    [ChartedSpace EuclideanThree N] {a : ℝ} (ha : 0 < a)
    (Φ : SphereTwo × AxialInterval a → N)
    (hΦ : Manifold.IsSmoothEmbedding
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ))
      (𝓘(ℝ, EuclideanThree)) ∞ Φ)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    (comparison : HomotopyEquiv
      (integerSingularChains (TopCat.of SphereTwo))
      sphereTwoCellularChainComplex)
    (o₀ :
      let hAD := fun c ↦
        hasAlexanderDualityH0Certificate_bicollarSlice_of_smoothEmbedding
          (ψ ∘ Φ) (hΦ.postcomp_diffeomorph ψ) comparison c
      IsAxiallyOrientedAtZero ha Φ
        (bicollarSliceSidesOpenThreeSpaceOfAlexanderDualityCertificates Φ hΦ ψ hAD))
    {s t : AxialInterval a} (hst : s < t) :
    let hAD := fun c ↦
      hasAlexanderDualityH0Certificate_bicollarSlice_of_smoothEmbedding
        (ψ ∘ Φ) (hΦ.postcomp_diffeomorph ψ) comparison c
    let d := bicollarSliceSidesOpenThreeSpaceOfAlexanderDualityCertificates Φ hΦ ψ hAD
    (closure (d s).compactSide ⊆ (d t).compactSide ∧
      (d t).compactSide = interior (closure (d t).compactSide)) ∧
    closure (d t).compactSide =
      closure (d s).compactSide ∪ closedSlabImage Φ s t ∧
    ((closedSlabImage Φ s t)ᶜ =
        (d s).compactSide ∪ (d t).endSide ∧
      Disjoint (d s).compactSide (d t).endSide) ∧
    closure (d s).compactSide ⊂ (d t).compactSide ∧
    closure (d s).compactSide ⊂ closure (d t).compactSide := by
  let _ : T2Space N := ψ.symm.toHomeomorph.t2Space
  let hAD := fun c ↦
    hasAlexanderDualityH0Certificate_bicollarSlice_of_smoothEmbedding
      (ψ ∘ Φ) (hΦ.postcomp_diffeomorph ψ) comparison c
  exact bicollar_order_openThreeSpace_of_alexanderDuality
    ha Φ hΦ ψ hAD o₀ hst

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/BicollarSeparationAssembly.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/GlobalBicollarAssembly.lean ======
section


set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open Function Set Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphereSeparation

def axialIntervalHomeomorphIoo (a : ℝ) :
    AxialInterval a ≃ₜ (Ioo (-a) a : Set ℝ) where
  toFun t := ⟨t, t.2⟩
  invFun t := ⟨t, t.2⟩
  left_inv _t := Subtype.ext rfl
  right_inv _t := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _


noncomputable def normalFieldBicollar
    (e ν : SphereTwo → EuclideanThree) (a : ℝ) :
    SphereTwo × AxialInterval a → EuclideanThree :=
  fun z ↦ e z.1 + (z.2 : ℝ) • ν z.1

@[simp]
theorem normalFieldBicollar_zeroSlice
    (e ν : SphereTwo → EuclideanThree) {a : ℝ} (ha : 0 < a)
    (p : SphereTwo) :
    normalFieldBicollar e ν a (p, axialZero ha) = e p := by
  simp [normalFieldBicollar, axialZero]

theorem exists_openBicollar_of_smooth_normalField
    {e ν : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (hν : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ ν)
    (hνnormal : ∀ p, ν p ∈ embeddedSphereNormalLine e p)
    (hνne : ∀ p, ν p ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ IsOpenEmbedding (normalFieldBicollar e ν a) := by
  obtain ⟨a, ha, hΦ⟩ :=
    exists_uniform_normal_bicollar_product he hν hνnormal hνne
  refine ⟨a, ha, ?_⟩
  let sourceEquiv :
      SphereTwo × AxialInterval a ≃ₜ
        SphereTwo × (Ioo (-a) a : Set ℝ) :=
    (Homeomorph.refl SphereTwo).prodCongr (axialIntervalHomeomorphIoo a)
  have hcomp := hΦ.comp sourceEquiv.isOpenEmbedding
  convert hcomp using 1
  funext z
  rfl

theorem hasAlexanderDualityH0Certificate_of_smooth_normalField_of_sphereH1
    {e ν : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (hν : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ ν)
    (hνnormal : ∀ p, ν p ∈ embeddedSphereNormalLine e p)
    (hνne : ∀ p, ν p ≠ 0)
    (hSphere : IsZero
      (integerSingularHomology (TopCat.of SphereTwo) 1)) :
    HasAlexanderDualityH0Certificate e := by
  obtain ⟨a, ha, hΦ⟩ :=
    exists_openBicollar_of_smooth_normalField he hν hνnormal hνne
  exact hasAlexanderDualityH0Certificate_of_openBicollar_of_sphereH1
    ha e (normalFieldBicollar e ν a) hΦ
      (normalFieldBicollar_zeroSlice e ν ha) hSphere

noncomputable def smoothSphereSidesOpenThreeSpaceOfNormalFieldOfVanishingH1
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    [IsManifold (modelWithCornersSelf ℝ EuclideanThree) ∞ N]
    (e : SphereTwo → N)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    (ν : SphereTwo → EuclideanThree)
    (hν : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ ν)
    (hνnormal : ∀ p, ν p ∈ embeddedSphereNormalLine (ψ ∘ e) p)
    (hνne : ∀ p, ν p ≠ 0)
    (hSphere : IsZero
      (integerSingularHomology (TopCat.of SphereTwo) 1)) :
    SmoothSphereSides (Set.range e) :=
  smoothSphereSidesOpenThreeSpaceOfAlexanderDualityCertificate e he ψ
    (hasAlexanderDualityH0Certificate_of_smooth_normalField_of_sphereH1
      (he.postcomp_diffeomorph ψ) hν hνnormal hνne hSphere)

theorem disjoint_spheres_nested_openThreeSpace_of_smooth_normalFields_of_sphereH1
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    (e₁ e₂ : SphereTwo → N)
    (he₁ : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e₁)
    (he₂ : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e₂)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    (ν₁ ν₂ : SphereTwo → EuclideanThree)
    (hν₁ : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ ν₁)
    (hν₂ : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ ν₂)
    (hν₁normal : ∀ p, ν₁ p ∈ embeddedSphereNormalLine (ψ ∘ e₁) p)
    (hν₂normal : ∀ p, ν₂ p ∈ embeddedSphereNormalLine (ψ ∘ e₂) p)
    (hν₁ne : ∀ p, ν₁ p ≠ 0)
    (hν₂ne : ∀ p, ν₂ p ≠ 0)
    (hSphere : IsZero
      (integerSingularHomology (TopCat.of SphereTwo) 1))
    (hdisjoint : Disjoint (Set.range e₁) (Set.range e₂))
    (hmeet :
      let hAD₁ :=
        hasAlexanderDualityH0Certificate_of_smooth_normalField_of_sphereH1
          (he₁.postcomp_diffeomorph ψ) hν₁ hν₁normal hν₁ne hSphere
      let hAD₂ :=
        hasAlexanderDualityH0Certificate_of_smooth_normalField_of_sphereH1
          (he₂.postcomp_diffeomorph ψ) hν₂ hν₂normal hν₂ne hSphere
      let d₁ := topologicalSphereSidesOpenThreeSpaceOfAlexanderDualityCertificate
        e₁ he₁ ψ hAD₁
      let d₂ := topologicalSphereSidesOpenThreeSpaceOfAlexanderDualityCertificate
        e₂ he₂ ψ hAD₂
      (d₁.compactSide ∩ d₂.compactSide).Nonempty) :
    let hAD₁ :=
      hasAlexanderDualityH0Certificate_of_smooth_normalField_of_sphereH1
        (he₁.postcomp_diffeomorph ψ) hν₁ hν₁normal hν₁ne hSphere
    let hAD₂ :=
      hasAlexanderDualityH0Certificate_of_smooth_normalField_of_sphereH1
        (he₂.postcomp_diffeomorph ψ) hν₂ hν₂normal hν₂ne hSphere
    let d₁ := topologicalSphereSidesOpenThreeSpaceOfAlexanderDualityCertificate
      e₁ he₁ ψ hAD₁
    let d₂ := topologicalSphereSidesOpenThreeSpaceOfAlexanderDualityCertificate
      e₂ he₂ ψ hAD₂
    Xor
      (closure d₁.compactSide ⊂ d₂.compactSide ∧
        d₂.compactSide = interior (closure d₂.compactSide) ∧
        closure d₁.compactSide ⊂ closure d₂.compactSide)
      (closure d₂.compactSide ⊂ d₁.compactSide ∧
        d₁.compactSide = interior (closure d₁.compactSide) ∧
        closure d₂.compactSide ⊂ closure d₁.compactSide) := by
  let hAD₁ :=
    hasAlexanderDualityH0Certificate_of_smooth_normalField_of_sphereH1
      (he₁.postcomp_diffeomorph ψ) hν₁ hν₁normal hν₁ne hSphere
  let hAD₂ :=
    hasAlexanderDualityH0Certificate_of_smooth_normalField_of_sphereH1
      (he₂.postcomp_diffeomorph ψ) hν₂ hν₂normal hν₂ne hSphere
  exact disjoint_spheres_nested_openThreeSpace_of_alexanderDuality
    e₁ e₂ he₁ he₂ ψ hAD₁ hAD₂ hdisjoint hmeet

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/GlobalBicollarAssembly.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/SourceTheorems.lean ======
section


set_option autoImplicit false

open Function Set Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphereSeparation

theorem embeddedSphere_hasAlexanderDualityH0Certificate
    (e : SphereTwo → EuclideanThree)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e) :
    HasAlexanderDualityH0Certificate e :=
  hasAlexanderDualityH0Certificate_of_smooth_normalField_of_sphereH1
    he (contMDiff_embeddedSphereAdjugateNormal he)
    (fun p ↦ (embeddedSphereAdjugateNormal_ne_zero_mem he p).2)
    (fun p ↦ (embeddedSphereAdjugateNormal_ne_zero_mem he p).1)
    isZero_integerSingularHomology_sphereTwo_one

noncomputable def smoothSphereSidesOpenThreeSpace
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    [IsManifold (modelWithCornersSelf ℝ EuclideanThree) ∞ N]
    (e : SphereTwo → N)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞) :
    SmoothSphereSides (Set.range e) :=
  smoothSphereSidesOpenThreeSpaceOfAlexanderDualityCertificate e he ψ
    (embeddedSphere_hasAlexanderDualityH0Certificate
      (ψ ∘ e) (he.postcomp_diffeomorph ψ))


noncomputable def compactSideOpenThreeSpace
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    [IsManifold (modelWithCornersSelf ℝ EuclideanThree) ∞ N]
    (e : SphereTwo → N)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞) : Set N :=
  (smoothSphereSidesOpenThreeSpace e he ψ).compactSide


noncomputable def endSideOpenThreeSpace
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    [IsManifold (modelWithCornersSelf ℝ EuclideanThree) ∞ N]
    (e : SphereTwo → N)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞) : Set N :=
  (smoothSphereSidesOpenThreeSpace e he ψ).endSide

theorem jordanBrouwer_openThreeSpace_unique
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    [IsManifold (modelWithCornersSelf ℝ EuclideanThree) ∞ N]
    (e : SphereTwo → N)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    (B E : Set N) (hBopen : IsOpen B) (hEopen : IsOpen E)
    (hBconnected : IsConnected B) (hEconnected : IsConnected E)
    (hdisjoint : Disjoint B E)
    (hunion : B ∪ E = (Set.range e)ᶜ)
    (hBcompact : IsCompact (closure B))
    (hEnoncompact : ¬ IsCompact (closure E)) :
    B = compactSideOpenThreeSpace e he ψ ∧
      E = endSideOpenThreeSpace e he ψ := by
  exact SphereSides.side_sets_unique_of_core_properties
    (smoothSphereSidesOpenThreeSpace e he ψ).toSphereSides B E
    hBopen hEopen hBconnected hEconnected hdisjoint hunion
    hBcompact hEnoncompact

noncomputable def connectedComponentsComplEquivFinTwoOpenThreeSpace
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    [IsManifold (modelWithCornersSelf ℝ EuclideanThree) ∞ N]
    (e : SphereTwo → N)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞) :
    ConnectedComponents (((Set.range e)ᶜ : Set N)) ≃ Fin 2 :=
  connectedComponentsComplEquivFinTwo
    (smoothSphereSidesOpenThreeSpace e he ψ).toSphereSides

noncomputable def bicollarSliceSidesOpenThreeSpace
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    {a : ℝ} (Φ : SphereTwo × AxialInterval a → N)
    (hΦ : Manifold.IsSmoothEmbedding
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ))
      (𝓘(ℝ, EuclideanThree)) ∞ Φ)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    (c : AxialInterval a) : SphereSides (sliceImage Φ c) :=
  bicollarSliceSidesOpenThreeSpaceOfAlexanderDualityCertificates Φ hΦ ψ
    (fun t ↦
      hasAlexanderDualityH0Certificate_bicollarSlice_of_smoothEmbedding_of_sphereH1
        (ψ ∘ Φ) (hΦ.postcomp_diffeomorph ψ)
        isZero_integerSingularHomology_sphereTwo_one t)
    c

theorem bicollar_sides_openThreeSpace
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    {a : ℝ} (ha : 0 < a)
    (Φ : SphereTwo × AxialInterval a → N)
    (hΦ : Manifold.IsSmoothEmbedding
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ))
      (𝓘(ℝ, EuclideanThree)) ∞ Φ)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞) :
    let d := bicollarSliceSidesOpenThreeSpace Φ hΦ ψ (axialZero ha)
    Xor
      (negativeHalfImage Φ ha ⊆ d.compactSide ∧
        positiveHalfImage Φ ha ⊆ d.endSide)
      (negativeHalfImage Φ ha ⊆ d.endSide ∧
        positiveHalfImage Φ ha ⊆ d.compactSide) := by
  simpa only [bicollarSliceSidesOpenThreeSpace,
    bicollarSliceSidesOpenThreeSpaceOfAlexanderDualityCertificates] using
    bicollar_sides_openThreeSpace_of_sphereH1
      ha Φ hΦ ψ isZero_integerSingularHomology_sphereTwo_one

theorem bicollar_order_openThreeSpace
    {N : Type*} [TopologicalSpace N]
    [ChartedSpace EuclideanThree N] {a : ℝ} (ha : 0 < a)
    (Φ : SphereTwo × AxialInterval a → N)
    (hΦ : Manifold.IsSmoothEmbedding
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ))
      (𝓘(ℝ, EuclideanThree)) ∞ Φ)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    (o₀ :
      IsAxiallyOrientedAtZero ha Φ
        (bicollarSliceSidesOpenThreeSpace Φ hΦ ψ))
    {s t : AxialInterval a} (hst : s < t) :
    let d := bicollarSliceSidesOpenThreeSpace Φ hΦ ψ
    (closure (d s).compactSide ⊆ (d t).compactSide ∧
      (d t).compactSide = interior (closure (d t).compactSide)) ∧
    closure (d t).compactSide =
      closure (d s).compactSide ∪ closedSlabImage Φ s t ∧
    ((closedSlabImage Φ s t)ᶜ =
        (d s).compactSide ∪ (d t).endSide ∧
      Disjoint (d s).compactSide (d t).endSide) ∧
    closure (d s).compactSide ⊂ (d t).compactSide ∧
    closure (d s).compactSide ⊂ closure (d t).compactSide := by
  simpa only [bicollarSliceSidesOpenThreeSpace,
    bicollarSliceSidesOpenThreeSpaceOfAlexanderDualityCertificates] using
    bicollar_order_openThreeSpace_of_sphereH1
      ha Φ hΦ ψ isZero_integerSingularHomology_sphereTwo_one o₀ hst

theorem disjoint_spheres_nested_openThreeSpace
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    [IsManifold (modelWithCornersSelf ℝ EuclideanThree) ∞ N]
    (e₁ e₂ : SphereTwo → N)
    (he₁ : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e₁)
    (he₂ : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e₂)
    (ψ : Diffeomorph (𝓘(ℝ, EuclideanThree)) (𝓘(ℝ, EuclideanThree))
      N EuclideanThree ∞)
    (hdisjoint : Disjoint (Set.range e₁) (Set.range e₂))
    (hmeet :
      let d₁ := (smoothSphereSidesOpenThreeSpace e₁ he₁ ψ).toSphereSides
      let d₂ := (smoothSphereSidesOpenThreeSpace e₂ he₂ ψ).toSphereSides
      (d₁.compactSide ∩ d₂.compactSide).Nonempty) :
    let d₁ := (smoothSphereSidesOpenThreeSpace e₁ he₁ ψ).toSphereSides
    let d₂ := (smoothSphereSidesOpenThreeSpace e₂ he₂ ψ).toSphereSides
    Xor
      (closure d₁.compactSide ⊂ d₂.compactSide ∧
        d₂.compactSide = interior (closure d₂.compactSide) ∧
        closure d₁.compactSide ⊂ closure d₂.compactSide)
      (closure d₂.compactSide ⊂ d₁.compactSide ∧
        d₁.compactSide = interior (closure d₁.compactSide) ∧
        closure d₂.compactSide ⊂ closure d₁.compactSide) := by
  let d₁ := (smoothSphereSidesOpenThreeSpace e₁ he₁ ψ).toSphereSides
  let d₂ := (smoothSphereSidesOpenThreeSpace e₂ he₂ ψ).toSphereSides
  exact d₁.disjoint_sides_strictly_nested d₂ hdisjoint
    (isConnected_range he₁.contMDiff.continuous)
    (isConnected_range he₂.contMDiff.continuous) hmeet

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/SourceTheorems.lean ======
