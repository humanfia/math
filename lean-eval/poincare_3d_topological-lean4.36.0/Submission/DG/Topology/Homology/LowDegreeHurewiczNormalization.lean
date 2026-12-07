-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/PoincareDualityThreeFrontier.lean, DifferentialGeometry/Topology/Homology/NoncompactTopHomologyVanishing.lean, DifferentialGeometry/Topology/Homology/LowDegreeHurewiczNormalization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homology.NoncompactPoincareDualityFrontier
import Submission.DG.External.CanonicalTopology.Topology.Homology.SpherePuncture
import Submission.DG.External.CanonicalTopology.Topology.Homology.SphereHomologyVanishing
import Submission.DG.External.CanonicalTopology.Topology.Homology.SphereTopHomology
import Submission.DG.Topology.Homology.UniversalCoefficientsOneLinearEquiv
import Submission.DG.Topology.FundamentalGroup.Sphere
import Submission.DG.Topology.Homology.ChainSupportCompact
import Submission.DG.External.CanonicalTopology.Topology.Homology.Homotopy
import Submission.DG.Topology.Homology.HurewiczLowDegreeCriterion
import Submission.DG.Topology.Homology.HurewiczTwoMultiplication
import Submission.DG.Topology.Homology.ContractibleCoverChainEvaluation
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.LowDegreeHurewiczCubeBridge
import Submission.DG.Topology.Homology.CubeSphereDegreeUnit

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/PoincareDualityThreeFrontier.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits Metric Module Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

def poincareDualityTwoOne (X : Type u) [TopologicalSpace X] : Prop :=
  Nonempty (integralSingularHomology 2 X ≅ integralSingularCohomology 1 X)

theorem poincareDualityTwoOne_of_subsingleton
    [Subsingleton (integralSingularHomology 2 X)]
    [Subsingleton (integralSingularCohomology 1 X)] :
    poincareDualityTwoOne X := by
  refine ⟨?_⟩
  refine ⟨ModuleCat.ofHom 0, ModuleCat.ofHom 0, ?_, ?_⟩
  · apply ModuleCat.hom_ext
    ext x
    exact Subsingleton.elim _ _
  · apply ModuleCat.hom_ext
    ext x
    exact Subsingleton.elim _ _

theorem subsingleton_integralSingularHomology_two_of_poincareDualityTwoOne
    (h : poincareDualityTwoOne X) [Subsingleton (integralSingularCohomology 1 X)] :
    Subsingleton (integralSingularHomology 2 X) :=
  h.elim fun e => subsingleton_integralSingularHomology_two_of_cohomology_one e

theorem subsingleton_integralSingularHomology_two_of_poincareDualityTwoOne_of_simplyConnected
    (h : poincareDualityTwoOne X) [SimplyConnectedSpace X] :
    Subsingleton (integralSingularHomology 2 X) :=
  haveI : Subsingleton (integralSingularCohomology 1 X) :=
    integralSingularCohomology_one_subsingleton (X := X)
  subsingleton_integralSingularHomology_two_of_poincareDualityTwoOne h

theorem subsingleton_integralSingularHomology_two_of_poincareDualityTwoOne_of_subsingleton_dual
    [PathConnectedSpace X] (h : poincareDualityTwoOne X)
    (hd : Subsingleton (integralSingularHomology 1 X →ₗ[ℤ] ℤ)) :
    Subsingleton (integralSingularHomology 2 X) :=
  haveI : Subsingleton (integralSingularCohomology 1 X) :=
    @Function.Injective.subsingleton _ _
      (integralSingularCohomologyOneLinearEquiv X).toLinearMap
      (integralSingularCohomologyOneLinearEquiv X).injective hd
  subsingleton_integralSingularHomology_two_of_poincareDualityTwoOne h

theorem nonempty_linearEquiv_homologyTwo_homologyOneDual_of_poincareDualityTwoOne
    [PathConnectedSpace X] (h : poincareDualityTwoOne X) :
    Nonempty (integralSingularHomology 2 X ≃ₗ[ℤ] (integralSingularHomology 1 X →ₗ[ℤ] ℤ)) :=
  h.elim fun e =>
    ⟨(LinearEquiv.ofBijective e.hom.hom
        ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance)).trans
      (integralSingularCohomologyOneLinearEquiv X)⟩

theorem subsingleton_integralSingularHomology_two_sphereThree :
    Subsingleton (integralSingularHomology 2 SphereThree) :=
  integralSphereHomology_subsingleton 3 2 (EuclideanSpace ℝ (Fin 4)) (by simp) (by norm_num)
    (by norm_num)

theorem poincareDualityTwoOne_sphereThree : poincareDualityTwoOne SphereThree :=
  haveI : Subsingleton (integralSingularHomology 2 SphereThree) :=
    subsingleton_integralSingularHomology_two_sphereThree
  haveI : Subsingleton (integralSingularCohomology 1 SphereThree) :=
    integralSingularCohomology_one_subsingleton (X := SphereThree)
  poincareDualityTwoOne_of_subsingleton

theorem not_poincareDualityTwoOne_sphereTwo : ¬ poincareDualityTwoOne SphereTwo := by
  rintro ⟨e⟩
  let d := integralSphereTopHomologyEquiv 1 (EuclideanSpace ℝ (Fin 3)) (by simp)
  have hZ : Subsingleton ℤ :=
    haveI : Subsingleton (integralSingularCohomology 1 SphereTwo) :=
      integralSingularCohomology_one_subsingleton (X := SphereTwo)
    haveI : Subsingleton (integralSingularHomology 2 SphereTwo) :=
      subsingleton_integralSingularHomology_two_of_cohomology_one e
    @Function.Injective.subsingleton _ _ d.symm.toLinearMap d.symm.injective inferInstance
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

theorem subsingleton_integralSingularHomology_one_punctured_of_finrank_eq_three
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h : Module.finrank ℝ E = 3) :
    Subsingleton (integralSingularHomology 1 ({0}ᶜ : Set E)) :=
  @Function.Injective.subsingleton _ _
    (integralPuncturedSpaceSphereHomologyEquiv (E := E) 1).toLinearMap
    (integralPuncturedSpaceSphereHomologyEquiv (E := E) 1).injective
    (integralSphereHomology_subsingleton 2 1 E (by rw [h]) (by norm_num) (by norm_num))

theorem not_subsingleton_integralSingularHomology_two_punctured_of_finrank_eq_three
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h : Module.finrank ℝ E = 3) :
    ¬ Subsingleton (integralSingularHomology 2 ({0}ᶜ : Set E)) := by
  intro hsub
  let d := (integralPuncturedSpaceSphereHomologyEquiv (E := E) 2).trans
    (integralSphereTopHomologyEquiv 1 E (by rw [h]))
  have hZ : Subsingleton ℤ :=
    @Function.Injective.subsingleton _ _ d.symm.toLinearMap d.symm.injective hsub
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

theorem not_poincareDualityTwoOne_punctured_of_finrank_eq_three
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h : Module.finrank ℝ E = 3) :
    ¬ poincareDualityTwoOne ({0}ᶜ : Set E) :=
  haveI : Subsingleton (integralSingularHomology 1 ({0}ᶜ : Set E)) :=
    subsingleton_integralSingularHomology_one_punctured_of_finrank_eq_three E h
  haveI : PathConnectedSpace ({0}ᶜ : Set E) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_compl_singleton_of_one_lt_rank
        (by rw [← Module.finrank_eq_rank', h]; norm_num) 0)
  fun hpd =>
    not_subsingleton_integralSingularHomology_two_punctured_of_finrank_eq_three E h
      (subsingleton_integralSingularHomology_two_of_poincareDualityTwoOne_of_subsingleton_dual
        hpd inferInstance)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/PoincareDualityThreeFrontier.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/NoncompactTopHomologyVanishing.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set
open scoped Topology

universe u

namespace DifferentialGeometry.Topology

def integralCompactSupportZeroCocycles (X : Type u) [TopologicalSpace X] :
    Submodule ℤ (X → ℤ) where
  carrier := {f | IsLocallyConstant f ∧ ∃ K : Set X, IsCompact K ∧ ∀ x : X, x ∉ K → f x = 0}
  zero_mem' := ⟨IsLocallyConstant.const 0, ⟨∅, isCompact_empty, fun x _ => rfl⟩⟩
  add_mem' := by
    rintro f g ⟨hf, K, hKc, hK⟩ ⟨hg, L, hLc, hL⟩
    refine ⟨hf.add hg, K ∪ L, hKc.union hLc, fun x hx => ?_⟩
    have hxK : x ∉ K := fun h => hx (Or.inl h)
    have hxL : x ∉ L := fun h => hx (Or.inr h)
    rw [Pi.add_apply, hK x hxK, hL x hxL, add_zero]
  smul_mem' := by
    rintro c f ⟨hf, K, hKc, hK⟩
    have hsmul : (c • f : X → ℤ) = Function.const X c * f := by
      funext x
      simp [Pi.smul_apply, Pi.mul_apply]
    rw [hsmul]
    exact ⟨(IsLocallyConstant.const c).mul hf, K, hKc, fun x hx => by
      rw [Pi.mul_apply, hK x hx, mul_zero]⟩

theorem subsingleton_integralCompactSupportZeroCocycles (X : Type u) [TopologicalSpace X]
    [ConnectedSpace X] [NoncompactSpace X] :
    Subsingleton (integralCompactSupportZeroCocycles X) := by
  refine ⟨fun f g => ?_⟩
  have hmem : (f - g : X → ℤ) ∈ integralCompactSupportZeroCocycles X :=
    (integralCompactSupportZeroCocycles X).sub_mem f.2 g.2
  obtain ⟨hlc, K, hKc, hK⟩ := hmem
  have hfun : (f - g : X → ℤ) = 0 := by
    funext x
    let x₀ : X := Classical.choice (inferInstance : Nonempty X)
    have hconst : (f - g : X → ℤ) x = (f - g : X → ℤ) x₀ :=
      hlc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ x) (Set.mem_univ x₀)
    have hnotCompact : ¬ CompactSpace X := not_compactSpace_iff.mpr inferInstance
    have hKne : K ≠ Set.univ := fun hKuniv =>
      hnotCompact (isCompact_univ_iff.mp (hKuniv ▸ hKc))
    obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem K).mp hKne
    have hconst_y : (f - g : X → ℤ) y = (f - g : X → ℤ) x₀ :=
      hlc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ y) (Set.mem_univ x₀)
    calc (f - g : X → ℤ) x = (f - g : X → ℤ) x₀ := hconst
      _ = (f - g : X → ℤ) y := hconst_y.symm
      _ = 0 := hK y hy
  exact sub_eq_zero.mp (Subtype.ext hfun)

def noncompactPoincareDualityThreeZero (X : Type u) [TopologicalSpace X] : Prop :=
  Nonempty (integralSingularHomology 3 X ≃ₗ[ℤ] ↥(integralCompactSupportZeroCocycles X))

theorem subsingleton_integralSingularHomology_three_of_noncompactPoincareDualityThreeZero
    {X : Type u} [TopologicalSpace X] [ConnectedSpace X] [NoncompactSpace X]
    (h : noncompactPoincareDualityThreeZero X) :
    Subsingleton (integralSingularHomology 3 X) := by
  obtain ⟨e⟩ := h
  exact ⟨fun a b => e.injective
    (@Subsingleton.elim _ (subsingleton_integralCompactSupportZeroCocycles X) (e a) (e b))⟩

theorem noncompactPoincareDualityThreeZero_of_subsingleton (X : Type u) [TopologicalSpace X]
    [Subsingleton (integralSingularHomology 3 X)]
    [Subsingleton ↥(integralCompactSupportZeroCocycles X)] :
    noncompactPoincareDualityThreeZero X :=
  ⟨{ toFun := 0
     invFun := 0
     map_add' := fun a b => by simp
     map_smul' := fun c a => by simp
     left_inv := fun a => Subsingleton.elim _ _
     right_inv := fun a => Subsingleton.elim _ _ }⟩

theorem subsingleton_integralSingularHomology_three_euclideanThree :
    Subsingleton (integralSingularHomology 3 (EuclideanSpace ℝ (Fin 3))) :=
  integralSingularHomology_subsingleton_of_contractible 3 (by norm_num)
    (EuclideanSpace ℝ (Fin 3))

theorem noncompactPoincareDualityThreeZero_euclideanThree :
    noncompactPoincareDualityThreeZero (EuclideanSpace ℝ (Fin 3)) :=
  @noncompactPoincareDualityThreeZero_of_subsingleton (EuclideanSpace ℝ (Fin 3)) inferInstance
    (subsingleton_integralSingularHomology_three_euclideanThree)
    (subsingleton_integralCompactSupportZeroCocycles (EuclideanSpace ℝ (Fin 3)))

theorem subsingleton_integralSingularHomology_three_compl_origin_threeSpace :
    Subsingleton (integralSingularHomology 3 ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) := by
  exact ⟨fun a b => (integralPuncturedSpaceSphereHomologyEquiv
    (EuclideanSpace ℝ (Fin 3)) 3).injective
    (integralSphereHomology_subsingleton 2 3 (EuclideanSpace ℝ (Fin 3))
      (by simp) (by norm_num) (by norm_num) |>.allEq _ _)⟩

theorem not_subsingleton_integralSingularHomology_three_sphereThree :
    ¬ Subsingleton (integralSingularHomology 3 SphereThree) := by
  intro h
  let e := integralSphereTopHomologyEquiv 2 (EuclideanSpace ℝ (Fin 4)) (by simp)
  have hZ : Subsingleton ℤ :=
    ⟨fun a b => e.symm.injective (h.allEq (e.symm a) (e.symm b))⟩
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (hZ.allEq 0 1)

theorem not_noncompactPoincareDualityThreeZero_sphereTwo :
    ¬ noncompactPoincareDualityThreeZero SphereTwo := by
  rintro ⟨e⟩
  have hH3 : Subsingleton (integralSingularHomology 3 SphereTwo) :=
    integralSphereHomology_subsingleton 2 3 (EuclideanSpace ℝ (Fin 3))
      (by simp) (by norm_num) (by norm_num)
  have hsub : Subsingleton ↥(integralCompactSupportZeroCocycles SphereTwo) :=
    ⟨fun a b => e.symm.injective (hH3.allEq (e.symm a) (e.symm b))⟩
  have hmem : (1 : SphereTwo → ℤ) ∈ integralCompactSupportZeroCocycles SphereTwo :=
    ⟨IsLocallyConstant.const 1,
      ⟨Set.univ, isCompact_univ_iff.mpr inferInstance, fun x hx => absurd hx (by simp)⟩⟩
  have hone : (1 : SphereTwo → ℤ) ≠ 0 := by
    intro hzero
    have hval := congrFun hzero (Classical.choice (inferInstance : Nonempty SphereTwo))
    exact one_ne_zero hval
  have hEq := hsub.allEq (⟨(1 : SphereTwo → ℤ), hmem⟩ :
    ↥(integralCompactSupportZeroCocycles SphereTwo)) 0
  exact hone (congrArg Subtype.val hEq)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/NoncompactTopHomologyVanishing.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/LowDegreeHurewiczNormalization.lean ======
section


noncomputable section

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

theorem hurewiczTwoMultiplicative_of_squareSphereFundamentalClass
    (hgen : IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u}) :
    HurewiczTwoMultiplicative X :=
  fun x c hc a b => hurewicz_two_mul x hgen c hc a b

theorem sphereHurewiczTwoCanonical_iff_sphereCriterion_of_squareSphereFundamentalClass
    [SimplyConnectedSpace X]
    (hgen : IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u}) (x₀ : X) :
    SphereHurewiczTwoCanonical X ↔
      HurewiczTwoSphereGeneration X ∧ HurewiczTwoSphereNullhomotopic X := by
  rw [sphereHurewiczTwoCanonical_iff_sphereCriterion x₀]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩,
    fun h => ⟨hurewiczTwoMultiplicative_of_squareSphereFundamentalClass (X := X) hgen,
      h.1, h.2⟩⟩

theorem sphereHurewiczThreeCanonical_iff_sphereCriterion_of_cubeSphereFundamentalClass
    [SimplyConnectedSpace X]
    (hgen : IsSphereHomologyGenerator.{u} 2 cubeSphereFundamentalClass)
    (x₀ : X) (hπ₀ : Subsingleton (HomotopyGroup (Fin 2) X x₀)) :
    SphereHurewiczThreeCanonical X ↔
      HurewiczThreeSphereGeneration X ∧ HurewiczThreeSphereNullhomotopic X := by
  rw [sphereHurewiczThreeCanonical_iff_sphereCriterion x₀ hπ₀]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩,
    fun h => ⟨hurewiczThreeMultiplicative_of_cubeSphereFundamentalClass_isSphereHomologyGenerator
      hgen, h.1, h.2⟩⟩

theorem poincareDualityTwoOne_iff_subsingleton_integralSingularHomology_two
    [SimplyConnectedSpace X] :
    poincareDualityTwoOne X ↔ Subsingleton (integralSingularHomology 2 X) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact subsingleton_integralSingularHomology_two_of_poincareDualityTwoOne_of_simplyConnected h
  · have : Subsingleton (integralSingularHomology 2 X) := h
    have : Subsingleton (integralSingularCohomology 1 X) :=
      integralSingularCohomology_one_subsingleton (X := X)
    exact poincareDualityTwoOne_of_subsingleton

theorem subsingleton_integralRelativeHomology_of_subsingleton_absolute_of_subsingleton_subspace
    (A : Set X) (hX : Subsingleton (integralSingularHomology 2 X))
    (hA : Subsingleton (integralSingularHomology 1 A)) :
    Subsingleton (integralRelativeHomology 2 A) := by
  have hzero : integralAbsoluteToRelative 2 A = 0 := by
    ext a
    have ha : a = 0 := hX.allEq a 0
    simp [ha]
  have hinj : Function.Injective (integralRelativeConnecting 1 A) :=
    (LinearMap.injective_iff_eq_zero_of_exact (integralRelative_exact_relative 1 A)).mpr hzero
  exact hinj.subsingleton

theorem subsingleton_integralSingularHomology_two_of_subsingleton_compl_and_relative
    (x : X) (hcompl : Subsingleton (integralSingularHomology 2 ({x}ᶜ : Set X)))
    (hrel : Subsingleton (integralRelativeHomology 2 ({x}ᶜ : Set X))) :
    Subsingleton (integralSingularHomology 2 X) := by
  have hzero : integralSingularHomologyMap 2 (singularSubspaceInclusion ({x}ᶜ : Set X)) = 0 := by
    ext a
    have ha : a = 0 := hcompl.allEq a 0
    simp [ha]
  have hinj : Function.Injective (integralAbsoluteToRelative 2 ({x}ᶜ : Set X)) :=
    (LinearMap.injective_iff_eq_zero_of_exact
      (integralRelative_exact_absolute 2 ({x}ᶜ : Set X))).mpr hzero
  exact hinj.subsingleton

theorem subsingleton_integralSingularHomology_two_and_three_compl_singleton_of_noncompactPoincareDuality
    (x : X) [T2Space X] [CompactSpace X] [SimplyConnectedSpace X]
    [ConnectedSpace ↥({x}ᶜ : Set X)] [NoncompactSpace ↥({x}ᶜ : Set X)]
    (hpd2 : noncompactPoincareDualityTwoOne ({x}ᶜ : Set X))
    (hpd3 : noncompactPoincareDualityThreeZero ({x}ᶜ : Set X)) :
    Subsingleton (integralSingularHomology 2 ({x}ᶜ : Set X)) ∧
      Subsingleton (integralSingularHomology 3 ({x}ᶜ : Set X)) := by
  have : Subsingleton (integralSingularCohomology 1 X) :=
    integralSingularCohomology_one_subsingleton (X := X)
  exact ⟨subsingleton_integralSingularHomology_two_compl_singleton_of_noncompactPoincareDuality
      x hpd2,
    subsingleton_integralSingularHomology_three_of_noncompactPoincareDualityThreeZero
      (X := ↥({x}ᶜ : Set X)) hpd3⟩

theorem subsingleton_integralSingularHomology_two_iff_subsingleton_compl_and_relative
    (x : X) (h₁ : Subsingleton (integralSingularHomology 1 ({x}ᶜ : Set X)))
    (hcompl : Subsingleton (integralSingularHomology 2 ({x}ᶜ : Set X))) :
    Subsingleton (integralSingularHomology 2 X) ↔
      Subsingleton (integralRelativeHomology 2 ({x}ᶜ : Set X)) :=
  ⟨fun h =>
      subsingleton_integralRelativeHomology_of_subsingleton_absolute_of_subsingleton_subspace
        ({x}ᶜ : Set X) h h₁,
    fun h => subsingleton_integralSingularHomology_two_of_subsingleton_compl_and_relative x hcompl h⟩

theorem subsingleton_integralSingularHomology_two_of_noncompactPoincareDuality_punctured_and_relative
    [T2Space X] [CompactSpace X] [SimplyConnectedSpace X]
    (x : X) (hpd : noncompactPoincareDualityTwoOne ({x}ᶜ : Set X))
    (hrel : Subsingleton (integralRelativeHomology 2 ({x}ᶜ : Set X))) :
    Subsingleton (integralSingularHomology 2 X) := by
  have hcohom : Subsingleton (integralSingularCohomology 1 X) :=
    integralSingularCohomology_one_subsingleton (X := X)
  exact subsingleton_integralSingularHomology_two_of_subsingleton_compl_and_relative x
    (subsingleton_integralSingularHomology_two_compl_singleton_of_noncompactPoincareDuality
      x hpd) hrel

end DifferentialGeometry.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology

variable {M : Type u} [TopologicalSpace M] [SimplyConnectedSpace M]

theorem rfs_homotopy_groups_of_lowDegreeHurewiczFrontier (q : M)
    (hH₂ : Subsingleton (integralSingularHomology 2 M))
    (hgenSquare : DifferentialGeometry.Topology.IsSphereHomologyGenerator.{u} 1
      DifferentialGeometry.Topology.squareSphereFundamentalClass.{u})
    (hgenCube : DifferentialGeometry.Topology.IsSphereHomologyGenerator.{u} 2
      DifferentialGeometry.Topology.cubeSphereFundamentalClass)
    (hgenTwo : DifferentialGeometry.Topology.HurewiczTwoSphereGeneration M)
    (hnullTwo : DifferentialGeometry.Topology.HurewiczTwoSphereNullhomotopic M)
    (hgenThree : DifferentialGeometry.Topology.HurewiczThreeSphereGeneration M)
    (hnullThree : DifferentialGeometry.Topology.HurewiczThreeSphereNullhomotopic M) :
    Subsingleton (HomotopyGroup (Fin 2) M q) ∧ Function.Bijective (hurewiczThree q) := by
  obtain ⟨x₀⟩ := DifferentialGeometry.Topology.nonempty_of_hurewiczTwoSphereGeneration hgenTwo
  have hcanonTwo : DifferentialGeometry.Topology.SphereHurewiczTwoCanonical M :=
    (DifferentialGeometry.Topology.sphereHurewiczTwoCanonical_iff_sphereCriterion_of_squareSphereFundamentalClass
      hgenSquare x₀).mpr ⟨hgenTwo, hnullTwo⟩
  have hπ₀ : Subsingleton (HomotopyGroup (Fin 2) M x₀) :=
    DifferentialGeometry.Topology.homotopyTwo_subsingleton_of_sphereHurewiczTwoCanonical
      hcanonTwo hH₂ x₀
  have hcanonThree : DifferentialGeometry.Topology.SphereHurewiczThreeCanonical M :=
    (DifferentialGeometry.Topology.sphereHurewiczThreeCanonical_iff_sphereCriterion_of_cubeSphereFundamentalClass
      hgenCube x₀ hπ₀).mpr ⟨hgenThree, hnullThree⟩
  exact DifferentialGeometry.Topology.rfs_homotopy_groups_of_sphereHurewiczCanonical
    q hH₂ hgenCube hcanonTwo hcanonThree

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/LowDegreeHurewiczNormalization.lean ======
