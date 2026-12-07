-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/Reduced/Comparison.lean, DifferentialGeometry/Topology/Homology/IntegralReducedCoefficientBridge.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CubeSphereGenerator.lean, DifferentialGeometry/Topology/Homology/CubeSphereDegreeUnit.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homology.Reduced
import Submission.DG.External.CanonicalTopology.Topology.Homology.Integral
import Submission.DG.Topology.Homology.SquareBoundaryDegree
import Submission.DG.Topology.LocalDegree.SphereDegree
import Submission.DG.Topology.Homology.SphereGeneratorCriterion
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.LowDegreeHurewiczCubeBridge
import Submission.DG.Topology.Homology.LiftedSphere
import Submission.DG.Topology.Homology.SpherePuncture
import Submission.DG.Topology.Homology.TwoSetCoverSubdivision
import Submission.DG.Topology.Algebra.Module.InfiniteCyclicCriterion
import Submission.DG.Topology.Homology.HurewiczBijectionFrontier

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/Reduced/Comparison.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
noncomputable section
universe u
namespace DifferentialGeometry.Homology
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k) (X : TopCat.{u})
private def positiveMap (n : ℕ) :
    (augmentedSingularChainComplex R X).sc' (n + 3) (n + 2) (n + 1) ⟶
      ((TopCat.toSSet.obj X).chainComplex R).sc' (n + 2) (n + 1) n where
  τ₁ := 𝟙 _
  τ₂ := 𝟙 _
  τ₃ := 𝟙 _
  comm₁₂ := by
    change 𝟙 _ ≫ ((TopCat.toSSet.obj X).chainComplex R).d (n + 2) (n + 1) =
      ((TopCat.toSSet.obj X).chainComplex R).d (n + 2) (n + 1) ≫ 𝟙 _
    simp
  comm₂₃ := by
    change 𝟙 _ ≫ ((TopCat.toSSet.obj X).chainComplex R).d (n + 1) n =
      ((TopCat.toSSet.obj X).chainComplex R).d (n + 1) n ≫ 𝟙 _
    simp

@[reassoc]
theorem reducedSingularHomologySuccIso_cycle (n : ℕ) {A : ModuleCat.{u} k}
    (c : A ⟶ ((TopCat.toSSet.obj X).chainComplex R).X (n + 1))
    (hc : c ≫ ((TopCat.toSSet.obj X).chainComplex R).d (n + 1) n = 0) :
    (augmentedSingularChainComplex R X).liftCycles (i := n + 2) c (n + 1) (by simp) hc ≫
      (augmentedSingularChainComplex R X).homologyπ (n + 2) ≫
      (reducedSingularHomologySuccIso R X n).hom =
    ((TopCat.toSSet.obj X).chainComplex R).liftCycles c n (by simp) hc ≫
      ((TopCat.toSSet.obj X).chainComplex R).homologyπ (n + 1) := by
  unfold reducedSingularHomologySuccIso
  simp only [Iso.trans_hom, Iso.symm_hom, ShortComplex.homologyMapIso_hom,
    HomologicalComplex.π_homologyIsoSc'_hom_assoc, ShortComplex.homologyπ_naturality_assoc,
    HomologicalComplex.π_homologyIsoSc'_inv]
  simp only [← Category.assoc]
  congr 1
  apply (cancel_mono (((TopCat.toSSet.obj X).chainComplex R).iCycles (n + 1))).mp
  simp only [Category.assoc, HomologicalComplex.cyclesIsoSc'_inv_iCycles,
    HomologicalComplex.liftCycles_i]
  change _ ≫ _ ≫ ShortComplex.cyclesMap (positiveMap R X n) ≫ _ = c
  have h := congrArg (fun z ↦
    (augmentedSingularChainComplex R X).liftCycles (i := n + 2) c (n + 1) (by simp) hc ≫
      ((augmentedSingularChainComplex R X).cyclesIsoSc' (n + 3) (n + 2) (n + 1)
        (by simp) (by simp)).hom ≫ z) (ShortComplex.cyclesMap_i (positiveMap R X n))
  refine h.trans ?_
  have hId := congrArg (fun z ↦
    (augmentedSingularChainComplex R X).liftCycles (i := n + 2) c (n + 1) (by simp) hc ≫
      ((augmentedSingularChainComplex R X).cyclesIsoSc' (n + 3) (n + 2) (n + 1)
        (by simp) (by simp)).hom ≫ z)
    (Category.comp_id ((augmentedSingularChainComplex R X).sc' (n + 3) (n + 2) (n + 1)).iCycles)
  have hC := congrArg (fun z ↦
    (augmentedSingularChainComplex R X).liftCycles (i := n + 2) c (n + 1) (by simp) hc ≫ z)
    ((augmentedSingularChainComplex R X).cyclesIsoSc'_hom_iCycles
      (n + 3) (n + 2) (n + 1) (by simp) (by simp))
  exact hId.trans (hC.trans ((augmentedSingularChainComplex R X).liftCycles_i (i := n + 2) c (n + 1) (by simp) hc))

private theorem cycleClass_naturality
    {K L : ChainComplex (ModuleCat.{u} k) ℕ} (φ : K ⟶ L)
    {A : ModuleCat.{u} k} (i j : ℕ) (hj : (ComplexShape.down ℕ).next i = j)
    (c : A ⟶ K.X i) (hc : c ≫ K.d i j = 0) :
    K.liftCycles c j hj hc ≫ K.homologyπ i ≫ HomologicalComplex.homologyMap φ i =
      L.liftCycles (c ≫ φ.f i) j hj
        (by rw [Category.assoc, φ.comm, ← Category.assoc, hc, zero_comp]) ≫ L.homologyπ i := by
  rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap]

variable {X} {Y : TopCat.{u}}

@[reassoc]
theorem reducedSingularHomologySuccIso_naturality (f : X ⟶ Y) (n : ℕ) :
    reducedSingularHomologyMap R f (n + 1) ≫ (reducedSingularHomologySuccIso R Y n).hom =
      (reducedSingularHomologySuccIso R X n).hom ≫
        SSet.homologyMap (TopCat.toSSet.map f) R (n + 1) := by
  let c : (augmentedSingularChainComplex R X).cycles (n + 2) ⟶
      ((TopCat.toSSet.obj X).chainComplex R).X (n + 1) :=
    (augmentedSingularChainComplex R X).iCycles (n + 2)
  have hc : c ≫ ((TopCat.toSSet.obj X).chainComplex R).d (n + 1) n = 0 :=
    (augmentedSingularChainComplex R X).iCycles_d (n + 2) (n + 1)
  let l := (augmentedSingularChainComplex R X).liftCycles
    (i := n + 2) c (n + 1) (by simp) hc
  have hl : l = 𝟙 _ := by
    apply (cancel_mono ((augmentedSingularChainComplex R X).iCycles (n + 2))).mp
    exact ((augmentedSingularChainComplex R X).liftCycles_i
      (i := n + 2) c (n + 1) (by simp) hc).trans (Category.id_comp _).symm
  have : Epi l := by rw [hl]; infer_instance
  apply (cancel_epi (l ≫ (augmentedSingularChainComplex R X).homologyπ (n + 2))).mp
  let φ := SSet.chainComplexMap (TopCat.toSSet.map f) R
  have hc' : (c ≫ φ.f (n + 1)) ≫ ((TopCat.toSSet.obj Y).chainComplex R).d (n + 1) n = 0 := by
    rw [Category.assoc, φ.comm, ← Category.assoc, hc, zero_comp]
  have ha := cycleClass_naturality (augmentedSingularChainMap R f)
    (n + 2) (n + 1) (by simp) c
    (show c ≫ (augmentedSingularChainComplex R X).d (n + 2) (n + 1) = 0 from hc)
  have ho := cycleClass_naturality φ (n + 1) n (by simp) c hc
  have hx := reducedSingularHomologySuccIso_cycle R X n c hc
  have hy := reducedSingularHomologySuccIso_cycle R Y n (c ≫ φ.f (n + 1)) hc'
  have hleft := congrArg (fun z ↦ z ≫ (reducedSingularHomologySuccIso R Y n).hom) ha
  have hright := congrArg (fun z ↦ z ≫ HomologicalComplex.homologyMap φ (n + 1)) hx
  have hleft' := hleft.trans (by simpa only [Category.assoc] using! hy)
  have hright' := (by simpa only [Category.assoc] using! ho.symm.trans hright.symm)
  simpa only [Category.assoc] using! hleft'.trans hright'

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Reduced/Comparison.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/IntegralReducedCoefficientBridge.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Topology

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Homology

def integralSingularCoefficientsIso : integralSingularCoefficients ≅ ModuleCat.of ℤ ℤ :=
  (ULift.moduleEquiv (M := ℤ)).toModuleIso

def integralSingularChainsCoeffIso (X : Type) [TopologicalSpace X] :
    (TopCat.toSSet.obj (TopCat.of X)).chainComplex integralSingularCoefficients ≅
      (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ) :=
  ((SSet.chainComplexFunctor (ModuleCat ℤ)).mapIso integralSingularCoefficientsIso).app
    (TopCat.toSSet.obj (TopCat.of X))

theorem integralSingularChainsCoeffIso_naturality {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    (integralSingularChainsCoeffIso X).hom ≫
        SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) =
      SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) integralSingularCoefficients ≫
        (integralSingularChainsCoeffIso Y).hom :=
  (((SSet.chainComplexFunctor (ModuleCat ℤ)).mapIso integralSingularCoefficientsIso).hom.naturality
    (TopCat.toSSet.map (TopCat.ofHom f))).symm

def integralSingularHomologyCoeffIso (n : ℕ) (X : Type) [TopologicalSpace X] :
    integralSingularHomology n X ≅
      (TopCat.toSSet.obj (TopCat.of X)).homology (ModuleCat.of ℤ ℤ) n :=
  HomologicalComplex.homologyMapIso (integralSingularChainsCoeffIso X) n

theorem integralSingularHomologyCoeffIso_hom (n : ℕ) (X : Type) [TopologicalSpace X] :
    (integralSingularHomologyCoeffIso n X).hom =
      HomologicalComplex.homologyMap (integralSingularChainsCoeffIso X).hom n :=
  HomologicalComplex.homologyMapIso_hom _ n

theorem integralSingularHomologyMap_eq_homologyMap (n : ℕ) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (c : integralSingularHomology n X) :
    (HomologicalComplex.homologyMap (SSet.chainComplexMap
        (TopCat.toSSet.map (TopCat.ofHom f)) integralSingularCoefficients) n) c =
      integralSingularHomologyMap n f c :=
  rfl

theorem integralSingularHomologyCoeffIso_hom_naturality (n : ℕ) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    (integralSingularHomologyCoeffIso n X).hom ≫
        (HomologicalComplex.homologyMap (SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ)) n) =
      (HomologicalComplex.homologyMap (SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom f)) integralSingularCoefficients) n) ≫
        (integralSingularHomologyCoeffIso n Y).hom := by
  have h := congrArg (fun k => HomologicalComplex.homologyMap k n)
    (integralSingularChainsCoeffIso_naturality f)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h
  rw [integralSingularHomologyCoeffIso_hom, integralSingularHomologyCoeffIso_hom]
  exact h

theorem integralSingularHomologyCoeffIso_naturality (n : ℕ) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (c : integralSingularHomology n X) :
    (integralSingularHomologyCoeffIso n Y).hom (integralSingularHomologyMap n f c) =
      (HomologicalComplex.homologyMap (SSet.chainComplexMap
        (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ)) n)
        ((integralSingularHomologyCoeffIso n X).hom c) := by
  have h := congrArg (fun k => k c) (integralSingularHomologyCoeffIso_hom_naturality n f)
  simp only [ModuleCat.comp_apply] at h
  rw [integralSingularHomologyCoeffIso_hom]
  rw [← integralSingularHomologyMap_eq_homologyMap n f c]
  exact h.symm

def integralReducedSingularHomologyIso (n : ℕ) (X : Type) [TopologicalSpace X] :
    integralSingularHomology (n + 1) X ≅
      reducedSingularHomology (ModuleCat.of ℤ ℤ) (TopCat.of X) (n + 1) :=
  integralSingularHomologyCoeffIso (n + 1) X ≪≫
    (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (TopCat.of X) n).symm

def integralReducedSingularHomologyEquiv (n : ℕ) (X : Type) [TopologicalSpace X] :
    integralSingularHomology (n + 1) X ≃ₗ[ℤ]
      reducedSingularHomology (ModuleCat.of ℤ ℤ) (TopCat.of X) (n + 1) :=
  (integralReducedSingularHomologyIso n X).toLinearEquiv

theorem integralReducedSingularHomologyEquiv_naturality (n : ℕ) {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (c : integralSingularHomology (n + 1) X) :
    reducedSingularHomologyMap (ModuleCat.of ℤ ℤ) (TopCat.ofHom f) (n + 1)
        (integralReducedSingularHomologyEquiv n X c) =
      integralReducedSingularHomologyEquiv n Y (integralSingularHomologyMap (n + 1) f c) := by
  have h1 : reducedSingularHomologyMap (ModuleCat.of ℤ ℤ) (TopCat.ofHom f) (n + 1)
      ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (TopCat.of X) n).inv
        ((integralSingularHomologyCoeffIso (n + 1) X).hom c)) =
      (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (TopCat.of Y) n).inv
        ((HomologicalComplex.homologyMap (SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ)) (n + 1))
            ((integralSingularHomologyCoeffIso (n + 1) X).hom c)) := by
    have h := congrArg (fun k => k ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ)
      (TopCat.of X) n).inv ((integralSingularHomologyCoeffIso (n + 1) X).hom c)))
      (reducedSingularHomologySuccIso_naturality (ModuleCat.of ℤ ℤ) (TopCat.ofHom f) n)
    simp only [ModuleCat.comp_apply] at h
    rw [Iso.inv_hom_id_apply] at h
    have h2 := congrArg (fun z => (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ)
      (TopCat.of Y) n).inv z) h
    simpa only [Iso.hom_inv_id_apply] using h2
  have h2 : (HomologicalComplex.homologyMap (SSet.chainComplexMap
        (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ)) (n + 1))
          ((integralSingularHomologyCoeffIso (n + 1) X).hom c) =
      (integralSingularHomologyCoeffIso (n + 1) Y).hom
        (integralSingularHomologyMap (n + 1) f c) :=
    (integralSingularHomologyCoeffIso_naturality (n + 1) f c).symm
  exact h1.trans (congrArg (fun z => (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ)
    (TopCat.of Y) n).inv z) h2)

theorem exists_linearMap_eq_one_iff_exists_reducedLinearMap (n : ℕ) (X : Type) [TopologicalSpace X]
    (c : integralSingularHomology (n + 1) X) :
    (∃ φ : integralSingularHomology (n + 1) X →ₗ[ℤ] ℤ, φ c = 1) ↔
      ∃ ψ : reducedSingularHomology (ModuleCat.of ℤ ℤ) (TopCat.of X) (n + 1) →ₗ[ℤ] ℤ,
        ψ (integralReducedSingularHomologyEquiv n X c) = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨φ, hφ⟩ := h
    refine ⟨φ.comp (integralReducedSingularHomologyEquiv n X).symm.toLinearMap, ?_⟩
    exact (congrArg φ (LinearEquiv.symm_apply_apply
      (integralReducedSingularHomologyEquiv n X) c)).trans hφ
  · obtain ⟨ψ, hψ⟩ := h
    refine ⟨ψ.comp (integralReducedSingularHomologyEquiv n X).toLinearMap, ?_⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hψ]

private noncomputable def moduleCatIsoAddEquiv {A B : ModuleCat ℤ} (e : A ≅ B) : A ≃+ B where
  toFun := fun x => e.hom x
  invFun := fun y => e.inv y
  left_inv := fun x => by
    change e.inv (e.hom x) = x
    rw [Iso.hom_inv_id_apply]
  right_inv := fun y => by
    change e.hom (e.inv y) = y
    rw [Iso.inv_hom_id_apply]
  map_add' := fun x y => map_add (ConcreteCategory.hom e.hom) x y

noncomputable def liftedSphereReducedHomologyEquiv :
    reducedSingularHomology (ModuleCat.of ℤ ℤ) (TopCat.of (liftedHomotopySphere 1)) 2 ≃+ ℤ :=
  (moduleCatIsoAddEquiv (reducedSingularHomologyIso (ModuleCat.of ℤ ℤ)
      (Homeomorph.ulift.toHomotopyEquiv) 2)).trans
    (DifferentialGeometry.LocalDegree.euclideanSphereTopReducedHomologyEquiv 2)

theorem exists_reducedFunctional_integralLiftedSphereGenerator :
    ∃ ψ : reducedSingularHomology (ModuleCat.of ℤ ℤ)
        (TopCat.of (liftedHomotopySphere.{0} 1)) 2 →ₗ[ℤ] ℤ,
      ψ (integralReducedSingularHomologyEquiv 1 (liftedHomotopySphere.{0} 1)
        (integralLiftedSphereGenerator.{0} 1)) = 1 :=
  (exists_linearMap_eq_one_iff_exists_reducedLinearMap 1 (liftedHomotopySphere.{0} 1)
    (integralLiftedSphereGenerator.{0} 1)).mp
      ⟨integralLiftedSphereTopEquiv.{0} 1, integralLiftedSphereGenerator_coordinate.{0} 1⟩

theorem isSphereHomologyGenerator_squareSphereFundamentalClass_iff_exists_reducedFunctional :
    IsSphereHomologyGenerator.{0} 1 squareSphereFundamentalClass.{0} ↔
      ∃ ψ : reducedSingularHomology (ModuleCat.of ℤ ℤ)
          (TopCat.of (liftedHomotopySphere.{0} 1)) 2 →ₗ[ℤ] ℤ,
        ψ (integralReducedSingularHomologyEquiv 1 (liftedHomotopySphere.{0} 1)
          squareSphereFundamentalClass.{0}) = 1 := by
  have hgen : IsSphereHomologyGenerator.{0} 1 squareSphereFundamentalClass.{0} ↔
      ∃ φ : integralSingularHomology 2 (liftedHomotopySphere.{0} 1) →ₗ[ℤ] ℤ,
        φ squareSphereFundamentalClass.{0} = 1 :=
    isSphereHomologyGenerator_iff_exists_functional 1 squareSphereFundamentalClass.{0}
  exact hgen.trans (exists_linearMap_eq_one_iff_exists_reducedLinearMap 1
    (liftedHomotopySphere.{0} 1) squareSphereFundamentalClass.{0})

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/IntegralReducedCoefficientBridge.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CubeSphereGenerator.lean ======
section


noncomputable section

open CategoryTheory

namespace DifferentialGeometry.Topology

universe u

theorem isSphereHomologyGenerator_cubeSphereFundamentalClass_of_functional
    (φ : integralSingularHomology 3 (liftedHomotopySphere.{u} 2) →ₗ[ℤ] ℤ)
    (hφ : Function.Surjective φ) (h1 : φ cubeSphereFundamentalClass = 1) :
    IsSphereHomologyGenerator.{u} 2 cubeSphereFundamentalClass :=
  (isSphereHomologyGenerator_iff_exists_surjective_functional 2
    cubeSphereFundamentalClass).mpr ⟨φ, hφ, h1⟩

theorem isSphereHomologyGenerator_cubeSphereFundamentalClass_iff_exists_functional :
    IsSphereHomologyGenerator.{u} 2 cubeSphereFundamentalClass ↔
      ∃ φ : integralSingularHomology 3 (liftedHomotopySphere.{u} 2) →ₗ[ℤ] ℤ,
        Function.Surjective φ ∧ φ cubeSphereFundamentalClass = 1 :=
  isSphereHomologyGenerator_iff_exists_surjective_functional 2 cubeSphereFundamentalClass

theorem isSphereHomologyGenerator_cubeSphereFundamentalClass_iff_forall_exists_zsmul :
    IsSphereHomologyGenerator.{u} 2 cubeSphereFundamentalClass ↔
      ∀ x : integralSingularHomology 3 (liftedHomotopySphere.{u} 2),
        ∃ k : ℤ, x = k • cubeSphereFundamentalClass :=
  isSphereHomologyGenerator_iff_forall_exists_zsmul 2 cubeSphereFundamentalClass

attribute [local instance] spherePuncture_contractible

theorem exists_cubeSphereFundamentalClass_cover_intersection_chain
    (v : Metric.sphere (0 : liftedSphereSpace.{u} 2) 1) :
    ∃ (a : integralSingularCoefficients ⟶
        (integralSingularChains (subspaceIntersection
          ({v}ᶜ : Set (Metric.sphere (0 : liftedSphereSpace.{u} 2) 1))
          ({-v}ᶜ : Set (Metric.sphere (0 : liftedSphereSpace.{u} 2) 1)))).X 2)
      (ha : a ≫ (integralSingularChains (subspaceIntersection
        ({v}ᶜ : Set (Metric.sphere (0 : liftedSphereSpace.{u} 2) 1))
        ({-v}ᶜ : Set (Metric.sphere (0 : liftedSphereSpace.{u} 2) 1)))).d 2 1 = 0),
      integralHomologyContractibleCoverEquiv 1
          ({v}ᶜ : Set (Metric.sphere (0 : liftedSphereSpace.{u} 2) 1))
          ({-v}ᶜ : Set (Metric.sphere (0 : liftedSphereSpace.{u} 2) 1))
          isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover v)
          (DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.hurewiczCubeClass
            (DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.genLoopPostcompose
              (liftedSphereHomeomorph 2).toHomotopyEquiv.toFun (cubeSphereCollapse 2))) =
        (((integralSingularChains (subspaceIntersection
          ({v}ᶜ : Set (Metric.sphere (0 : liftedSphereSpace.{u} 2) 1))
          ({-v}ᶜ : Set (Metric.sphere (0 : liftedSphereSpace.{u} 2) 1)))).liftCycles a 1
          ((ComplexShape.down ℕ).next_eq' (by rfl)) ha ≫
          (integralSingularChains (subspaceIntersection
            ({v}ᶜ : Set (Metric.sphere (0 : liftedSphereSpace.{u} 2) 1))
            ({-v}ᶜ : Set (Metric.sphere (0 : liftedSphereSpace.{u} 2) 1)))).homologyπ 2)
          (ULift.up 1)) := by
  exact exists_integralHomologyContractibleCoverEquiv_liftCycles_eq 1
    ({v}ᶜ : Set (Metric.sphere (0 : liftedSphereSpace.{u} 2) 1))
    ({-v}ᶜ : Set (Metric.sphere (0 : liftedSphereSpace.{u} 2) 1))
    isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover v)
    (DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.hurewiczCubeChain
      (DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.genLoopPostcompose
        (liftedSphereHomeomorph 2).toHomotopyEquiv.toFun (cubeSphereCollapse 2)))
    (DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.hurewiczCubeChain_boundary
      (DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.genLoopPostcompose
        (liftedSphereHomeomorph 2).toHomotopyEquiv.toFun (cubeSphereCollapse 2)))

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CubeSphereGenerator.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CubeSphereDegreeUnit.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module
open scoped Topology
open DifferentialGeometry.Homology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace DifferentialGeometry.Topology

def liftedSphereMap (n : ℕ) :
    C(liftedHomotopySphere.{u} n, Metric.sphere (0 : liftedSphereSpace.{u} n) 1) :=
  ⟨liftedSphereHomeomorph n, (liftedSphereHomeomorph n).continuous⟩

def euclideanToLiftedSphereMap :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Metric.sphere (0 : liftedSphereSpace.{u} 2) 1) :=
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : liftedSphereSpace.{u} 2) 1 :=
    Homeomorph.ulift.symm.trans (liftedSphereHomeomorph 2)
  ⟨e, e.continuous⟩

theorem euclideanToLiftedSphereMap_apply
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    euclideanToLiftedSphereMap.{u} z = liftedSphereHomeomorph 2 (ULift.up z) :=
  rfl

def cubeSphereUnliftedLoop :
    GenLoop (Fin 3) (Metric.sphere (0 : liftedSphereSpace.{u} 2) 1)
      (liftedSphereMap.{u} 2 (ULift.up (cubeSphereBasepoint 2))) :=
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.genLoopPostcompose (liftedSphereMap.{u} 2)
    (cubeSphereCollapse.{u} 2)

theorem cubeSphereUnliftedLoop_apply (t : Fin 3 → unitInterval) :
    cubeSphereUnliftedLoop.{u} t = euclideanToLiftedSphereMap.{u} (cubeSphereProjection 2 t) :=
  rfl

theorem hurewiczCubeClass_cubeSphereUnliftedLoop :
    hurewiczCubeClass cubeSphereUnliftedLoop.{u} =
      integralHomologyMap 3 (liftedSphereMap.{u} 2) cubeSphereFundamentalClass.{u} :=
  hurewiczCubeClass_natural (liftedSphereMap.{u} 2) (cubeSphereCollapse.{u} 2)

theorem integralLiftedSphereTopEquiv_cubeSphereFundamentalClass :
    integralLiftedSphereTopEquiv.{u} 2 cubeSphereFundamentalClass.{u} =
      integralSphereTopHomologyEquiv 2 (liftedSphereSpace.{u} 2)
        (liftedSphereSpace_finrank 2) (hurewiczCubeClass cubeSphereUnliftedLoop.{u}) := by
  rw [integralLiftedSphereTopEquiv, LinearEquiv.trans_apply]
  refine congrArg (integralSphereTopHomologyEquiv 2 (liftedSphereSpace.{u} 2)
    (liftedSphereSpace_finrank 2)) ?_
  exact (hurewiczCubeClass_cubeSphereUnliftedLoop.{u}).symm

theorem genLoopSphereHomeomorph_cubeSphereUnliftedLoop_val :
    (genLoopSphereHomeomorph 2 (liftedSphereMap.{u} 2 (ULift.up (cubeSphereBasepoint 2)))
      cubeSphereUnliftedLoop.{u}).val = euclideanToLiftedSphereMap.{u} := by
  refine ContinuousMap.ext fun z => ?_
  obtain ⟨t, rfl⟩ := cubeSphereProjection_surjective 2 z
  rw [genLoopSphereHomeomorph_projection]
  exact cubeSphereUnliftedLoop_apply.{u} t

theorem isSphereHomologyGenerator_cubeSphereFundamentalClass_iff_isUnit :
    IsSphereHomologyGenerator.{u} 2 cubeSphereFundamentalClass.{u} ↔
      IsUnit (integralLiftedSphereTopEquiv.{u} 2 cubeSphereFundamentalClass.{u}) := by
  rw [isSphereHomologyGenerator_cubeSphereFundamentalClass_iff_coordinate]
  constructor
  · rintro (h | h)
    · rw [h]
      exact isUnit_one
    · rw [h]
      exact Int.isUnit_iff.mpr (Or.inr rfl)
  · intro h
    rcases Int.isUnit_iff.mp h with h | h
    · exact Or.inl h
    · exact Or.inr h

def liftedSphereReducedHomologyEquivThree :
    reducedSingularHomology (ModuleCat.of ℤ ℤ)
        (TopCat.of (liftedHomotopySphere.{0} 2)) 3 ≃ₗ[ℤ] ℤ :=
  (reducedSingularHomologyIso (ModuleCat.of ℤ ℤ)
      (Homeomorph.ulift.toHomotopyEquiv) 3).toLinearEquiv.trans
    (AddEquiv.toIntLinearEquiv
      (DifferentialGeometry.LocalDegree.euclideanSphereTopReducedHomologyEquiv 3))

def cubeSphereReducedDegreeCoordinate :
    integralSingularHomology 3 (liftedHomotopySphere.{0} 2) ≃ₗ[ℤ] ℤ :=
  (integralReducedSingularHomologyEquiv 2 (liftedHomotopySphere.{0} 2)).trans
    liftedSphereReducedHomologyEquivThree

theorem isSphereHomologyGenerator_cubeSphereFundamentalClass_iff_reducedDegreeCoordinate_isUnit :
    IsSphereHomologyGenerator.{0} 2 cubeSphereFundamentalClass.{0} ↔
      IsUnit (cubeSphereReducedDegreeCoordinate cubeSphereFundamentalClass.{0}) := by
  rw [isSphereHomologyGenerator_cubeSphereFundamentalClass_iff_isUnit]
  exact (isUnit_apply_iff_isUnit_apply_of_linearEquiv cubeSphereReducedDegreeCoordinate
    (integralLiftedSphereTopEquiv.{0} 2) cubeSphereFundamentalClass.{0}).symm

theorem isSphereHomologyGenerator_cubeSphereFundamentalClass_iff_unliftedCoordinate_isUnit :
    IsSphereHomologyGenerator.{u} 2 cubeSphereFundamentalClass.{u} ↔
      IsUnit (integralSphereTopHomologyEquiv 2 (liftedSphereSpace.{u} 2)
        (liftedSphereSpace_finrank 2) (hurewiczCubeClass cubeSphereUnliftedLoop.{u})) := by
  rw [isSphereHomologyGenerator_cubeSphereFundamentalClass_iff_isUnit,
    integralLiftedSphereTopEquiv_cubeSphereFundamentalClass]

theorem cubeSphereFundamentalClass_ne_zero_of_reducedDegreeCoordinate_isUnit
    (h : IsUnit (cubeSphereReducedDegreeCoordinate cubeSphereFundamentalClass.{0})) :
    cubeSphereFundamentalClass.{0} ≠ 0 := by
  intro hzero
  rw [hzero, map_zero] at h
  exact not_isUnit_zero h

theorem not_exists_linearMap_eq_one_integralRelativeHomology_three_singleton_cube
    (b : Fin 3 → unitInterval)
    (z : integralRelativeHomology 3 ({b} : Set (Fin 3 → unitInterval))) :
    ¬ ∃ φ : integralRelativeHomology 3 ({b} : Set (Fin 3 → unitInterval)) →ₗ[ℤ] ℤ, φ z = 1 :=
  not_exists_linearMap_eq_one_of_subsingleton
    (subsingleton_integralRelativeHomology_three_singleton_cube b) z

theorem exists_relative_functional_liftedSphereGenerator_two :
    ∃ ψ : integralRelativeHomology 3
        ({ULift.up (cubeSphereBasepoint 2)} : Set (liftedHomotopySphere.{0} 2)) →ₗ[ℤ] ℤ,
      ψ (integralAbsoluteToRelative 3
        ({ULift.up (cubeSphereBasepoint 2)} : Set (liftedHomotopySphere.{0} 2))
        (integralLiftedSphereGenerator.{0} 2)) = 1 :=
  exists_relative_functional_integralLiftedSphereGenerator 2 (by norm_num)
    (ULift.up (cubeSphereBasepoint 2))

variable {X : Type u} [TopologicalSpace X]

theorem hurewiczThreeMultiplicative_of_cubeSphereFundamentalClass_isSphereHomologyGenerator
    (hg : IsSphereHomologyGenerator.{u} 2 cubeSphereFundamentalClass.{u}) :
    HurewiczThreeMultiplicative X :=
  fun x _ c hc a b =>
    sphereHurewicz_mul_of_cubeSphereFundamentalClass_isSphereHomologyGenerator hg x c hc a b

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/CubeSphereDegreeUnit.lean ======
