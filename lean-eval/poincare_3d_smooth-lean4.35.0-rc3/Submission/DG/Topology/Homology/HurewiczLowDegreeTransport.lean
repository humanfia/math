-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/HurewiczLowDegreeFrontierInstances.lean, DifferentialGeometry/Topology/Homology/CubeSphereMayerVietorisAlignment.lean, DifferentialGeometry/Topology/Homology/HurewiczLowDegreeTransport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homology.HurewiczLowDegreeCriterion
import Submission.DG.Topology.Homology.HurewiczTwoMultiplication
import Submission.DG.Topology.Algebra.Module.InfiniteCyclicCriterion
import Submission.DG.Topology.Homology.CubeSphereDegreeUnit
import Submission.DG.Topology.Homology.HurewiczBijectionFrontier
import Submission.DG.Topology.Homology.HurewiczNullhomotopyCriterion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/HurewiczLowDegreeFrontierInstances.lean ======
section


noncomputable section

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

theorem hurewiczTwoSphereGeneration_of_subsingleton (x : X)
    [Subsingleton (integralSingularHomology 2 X)] : HurewiczTwoSphereGeneration X :=
  fun _ => ⟨ContinuousMap.const _ x, Subsingleton.elim _ _⟩

theorem hurewiczThreeSphereGeneration_of_subsingleton (x : X)
    [Subsingleton (integralSingularHomology 3 X)] : HurewiczThreeSphereGeneration X :=
  fun _ => ⟨ContinuousMap.const _ x, Subsingleton.elim _ _⟩

theorem hurewiczTwoSphereNullhomotopic_of_subsingleton_homotopyGroup [PathConnectedSpace X]
    (x : X) [Subsingleton (HomotopyGroup (Fin 2) X x)] : HurewiczTwoSphereNullhomotopic X := by
  intro f _
  obtain ⟨a, ha⟩ := homotopyGroupToFreeSphere_surjective 1 x (ZerothHomotopy.mk f)
  refine (zerothHomotopy_mk_eq_const_iff_nullhomotopic 1 x f).mp ?_
  rw [← ha, Subsingleton.elim a 1, homotopyGroupToFreeSphere_one]

theorem hurewiczThreeSphereNullhomotopic_of_subsingleton_homotopyGroup [PathConnectedSpace X]
    (x : X) [Subsingleton (HomotopyGroup (Fin 3) X x)] : HurewiczThreeSphereNullhomotopic X := by
  intro f _
  obtain ⟨a, ha⟩ := homotopyGroupToFreeSphere_surjective 2 x (ZerothHomotopy.mk f)
  refine (zerothHomotopy_mk_eq_const_iff_nullhomotopic 2 x f).mp ?_
  rw [← ha, Subsingleton.elim a 1, homotopyGroupToFreeSphere_one]

theorem hurewiczTwoMultiplicative_of_squareSphereFundamentalClass_isGenerator
    (h : IsSphereHomologyGenerator 1 squareSphereFundamentalClass.{u}) :
    HurewiczTwoMultiplicative X :=
  fun x c hc a b => hurewicz_two_mul x h c hc a b

theorem hurewicz_two_isomorphism_of_squareSphereFundamentalClass_sphereCriterion
    [SimplyConnectedSpace X] (x₀ : X)
    (hsq : IsSphereHomologyGenerator 1 squareSphereFundamentalClass.{u})
    (hgen : HurewiczTwoSphereGeneration X) (hnull : HurewiczTwoSphereNullhomotopic X)
    (x : X) (c : integralSingularHomology 2 (liftedHomotopySphere.{u} 1))
    (hc : IsSphereHomologyGenerator 1 c) :
    Function.Bijective (sphereHurewicz 1 x c) ∧
      ∀ a b : HomotopyGroup (Fin 2) X x,
        sphereHurewicz 1 x c (a * b) = sphereHurewicz 1 x c a + sphereHurewicz 1 x c b :=
  hurewicz_two_isomorphism_of_sphereCriterion x₀
    (hurewiczTwoMultiplicative_of_squareSphereFundamentalClass_isGenerator hsq) hgen hnull x c hc

theorem hurewicz_two_isomorphism_of_subsingleton_homotopyGroup_of_sphereGeneration
    [SimplyConnectedSpace X] (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin 2) X x))
    (hgen : HurewiczTwoSphereGeneration X)
    (x : X) (c : integralSingularHomology 2 (liftedHomotopySphere.{u} 1)) :
    Function.Bijective (sphereHurewicz 1 x c) ∧
      ∀ a b : HomotopyGroup (Fin 2) X x,
        sphereHurewicz 1 x c (a * b) = sphereHurewicz 1 x c a + sphereHurewicz 1 x c b := by
  have hzero : ∀ y : integralSingularHomology 2 X, y = 0 := by
    intro y
    obtain ⟨f, hf⟩ := hgen y
    obtain ⟨a, ha⟩ := homotopyGroupToFreeSphere_surjective 1 x (ZerothHomotopy.mk f)
    rw [← hf, ← ha]
    exact (congrArg (sphereHurewicz 1 x (integralLiftedSphereGenerator.{u} 1))
      (Subsingleton.elim a 1)).trans (sphereHurewicz_one 1 x _)
  refine ⟨⟨fun a b _ => @Subsingleton.elim _ (hπ x) a b,
    fun y => ⟨1, (sphereHurewicz_one 1 x c).trans (hzero y).symm⟩⟩,
    fun a b => (hzero _).trans (hzero _).symm⟩

theorem hurewicz_three_isomorphism_of_subsingleton_homotopyGroup_of_sphereGeneration
    [SimplyConnectedSpace X] (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin 3) X x))
    (hgen : HurewiczThreeSphereGeneration X)
    (x : X) (c : integralSingularHomology 3 (liftedHomotopySphere.{u} 2)) :
    Function.Bijective (sphereHurewicz 2 x c) ∧
      ∀ a b : HomotopyGroup (Fin 3) X x,
        sphereHurewicz 2 x c (a * b) = sphereHurewicz 2 x c a + sphereHurewicz 2 x c b := by
  have hzero : ∀ y : integralSingularHomology 3 X, y = 0 := by
    intro y
    obtain ⟨f, hf⟩ := hgen y
    obtain ⟨a, ha⟩ := homotopyGroupToFreeSphere_surjective 2 x (ZerothHomotopy.mk f)
    rw [← hf, ← ha]
    exact (congrArg (sphereHurewicz 2 x (integralLiftedSphereGenerator.{u} 2))
      (Subsingleton.elim a 1)).trans (sphereHurewicz_one 2 x _)
  refine ⟨⟨fun a b _ => @Subsingleton.elim _ (hπ x) a b,
    fun y => ⟨1, (sphereHurewicz_one 2 x c).trans (hzero y).symm⟩⟩,
    fun a b => (hzero _).trans (hzero _).symm⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/HurewiczLowDegreeFrontierInstances.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CubeSphereMayerVietorisAlignment.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Metric Module
open scoped Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Topology

universe u

theorem integralSphereTopHomologyEquiv_succ_apply {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (hd : finrank ℝ E = n + 3)
    (c : integralSingularHomology (n + 2) (sphere (0 : E) 1)) :
    integralSphereTopHomologyEquiv (n + 1) E hd c =
      integralSphereTopHomologyEquiv n
        (ℝ ∙ ((-(unitSpherePointOfFinrankPos (E := E) (by omega)) :
          sphere (0 : E) 1) : E))ᗮ
        (unitSpherePoleHyperplane_finrank (n + 2) (by omega)
          (-(unitSpherePointOfFinrankPos (E := E) (by omega))))
        (integralSphereHomologyShiftEquiv n
          (unitSpherePointOfFinrankPos (E := E) (by omega)) c) := by
  rw [integralSphereTopHomologyEquiv, Nat.recAux_succ, LinearEquiv.trans_apply]
  rfl

abbrev CubeSphereMayerVietorisSource :=
  integralSingularHomology 3 (sphere (0 : liftedSphereSpace.{u} 2) 1)

def cubeSquareHomologyAlignment
    {B : Type u} [AddCommGroup B] [Module ℤ B]
    (f : CubeSphereMayerVietorisSource.{u} ≃ₗ[ℤ] B)
    (τ : B ≃ₗ[ℤ] integralSingularHomology 2 (liftedHomotopySphere.{u} 1)) : Prop :=
  τ (f (hurewiczCubeClass cubeSphereUnliftedLoop.{u})) = squareSphereFundamentalClass.{u} ∨
    τ (f (hurewiczCubeClass cubeSphereUnliftedLoop.{u})) = -squareSphereFundamentalClass.{u}

theorem isSphereHomologyGenerator_cubeSphereFundamentalClass_iff_isUnit_apply_trans
    {B : Type u} [AddCommGroup B] [Module ℤ B]
    (f : CubeSphereMayerVietorisSource.{u} ≃ₗ[ℤ] B) (g : B ≃ₗ[ℤ] ℤ) :
    IsSphereHomologyGenerator.{u} 2 cubeSphereFundamentalClass.{u} ↔
      IsUnit (g (f (hurewiczCubeClass cubeSphereUnliftedLoop.{u}))) := by
  rw [isSphereHomologyGenerator_cubeSphereFundamentalClass_iff_unliftedCoordinate_isUnit]
  exact (isUnit_apply_iff_isUnit_apply_of_linearEquiv_trans f g
    (integralSphereTopHomologyEquiv 2 (liftedSphereSpace.{u} 2) (liftedSphereSpace_finrank 2))
    (hurewiczCubeClass cubeSphereUnliftedLoop.{u})).symm

theorem isSphereHomologyGenerator_cubeSphereFundamentalClass_of_isUnit_apply_trans
    {B : Type u} [AddCommGroup B] [Module ℤ B]
    (f : CubeSphereMayerVietorisSource.{u} ≃ₗ[ℤ] B) (g : B ≃ₗ[ℤ] ℤ)
    (h : IsUnit (g (f (hurewiczCubeClass cubeSphereUnliftedLoop.{u})))) :
    IsSphereHomologyGenerator.{u} 2 cubeSphereFundamentalClass.{u} :=
  (isSphereHomologyGenerator_cubeSphereFundamentalClass_iff_isUnit_apply_trans f g).mpr h

theorem cubeSphereFundamentalClass_ne_zero_of_isUnit_apply_trans
    {B : Type u} [AddCommGroup B] [Module ℤ B]
    (f : CubeSphereMayerVietorisSource.{u} ≃ₗ[ℤ] B) (g : B ≃ₗ[ℤ] ℤ)
    (h : IsUnit (g (f (hurewiczCubeClass cubeSphereUnliftedLoop.{u})))) :
    cubeSphereFundamentalClass.{u} ≠ 0 :=
  IsSphereHomologyGenerator.ne_zero 2
    (isSphereHomologyGenerator_cubeSphereFundamentalClass_of_isUnit_apply_trans f g h)

theorem isSphereHomologyGenerator_cubeSphereFundamentalClass_iff_squareSphereFundamentalClass
    {B : Type u} [AddCommGroup B] [Module ℤ B]
    (f : CubeSphereMayerVietorisSource.{u} ≃ₗ[ℤ] B) (g : B ≃ₗ[ℤ] ℤ)
    (τ : B ≃ₗ[ℤ] integralSingularHomology 2 (liftedHomotopySphere.{u} 1))
    (halign : cubeSquareHomologyAlignment f τ) :
    IsSphereHomologyGenerator.{u} 2 cubeSphereFundamentalClass.{u} ↔
      IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u} := by
  rw [isSphereHomologyGenerator_cubeSphereFundamentalClass_iff_isUnit_apply_trans f g,
    isSphereHomologyGenerator_squareSphereFundamentalClass_iff_coordinate, ← Int.isUnit_iff]
  rcases halign with h | h
  · have himg : f (hurewiczCubeClass cubeSphereUnliftedLoop.{u}) =
        τ.symm squareSphereFundamentalClass.{u} := by
      rw [← h, LinearEquiv.symm_apply_apply]
    rw [himg]
    exact isUnit_apply_iff_isUnit_apply_of_linearEquiv_trans τ.symm g
      (integralLiftedSphereTopEquiv.{u} 1) squareSphereFundamentalClass.{u}
  · have himg : f (hurewiczCubeClass cubeSphereUnliftedLoop.{u}) =
        -(τ.symm squareSphereFundamentalClass.{u}) := by
      rw [← map_neg τ.symm squareSphereFundamentalClass.{u}, ← h,
        LinearEquiv.symm_apply_apply]
    rw [himg, map_neg, IsUnit.neg_iff]
    exact isUnit_apply_iff_isUnit_apply_of_linearEquiv_trans τ.symm g
      (integralLiftedSphereTopEquiv.{u} 1) squareSphereFundamentalClass.{u}

theorem isSphereHomologyGenerator_cubeSphereFundamentalClass_of_squareSphereFundamentalClass
    {B : Type u} [AddCommGroup B] [Module ℤ B]
    (f : CubeSphereMayerVietorisSource.{u} ≃ₗ[ℤ] B) (g : B ≃ₗ[ℤ] ℤ)
    (τ : B ≃ₗ[ℤ] integralSingularHomology 2 (liftedHomotopySphere.{u} 1))
    (halign : cubeSquareHomologyAlignment f τ)
    (hsq : IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u}) :
    IsSphereHomologyGenerator.{u} 2 cubeSphereFundamentalClass.{u} :=
  (isSphereHomologyGenerator_cubeSphereFundamentalClass_iff_squareSphereFundamentalClass
    f g τ halign).mpr hsq

theorem isSphereHomologyGenerator_cubeSphereFundamentalClass_of_squareRelativeFunctional
    {B : Type u} [AddCommGroup B] [Module ℤ B]
    (f : CubeSphereMayerVietorisSource.{u} ≃ₗ[ℤ] B) (g : B ≃ₗ[ℤ] ℤ)
    (τ : B ≃ₗ[ℤ] integralSingularHomology 2 (liftedHomotopySphere.{u} 1))
    (halign : cubeSquareHomologyAlignment f τ)
    (hrel : ∃ ψ : integralRelativeHomology 2 (liftedSphereBasepoint.{u}) →ₗ[ℤ] ℤ,
      ψ (integralAbsoluteToRelative 2 (liftedSphereBasepoint.{u})
        squareSphereFundamentalClass.{u}) = 1) :
    IsSphereHomologyGenerator.{u} 2 cubeSphereFundamentalClass.{u} :=
  isSphereHomologyGenerator_cubeSphereFundamentalClass_of_squareSphereFundamentalClass
    f g τ halign
    (squareSphereFundamentalClass_isSphereHomologyGenerator_iff_exists_relative_functional.mpr hrel)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/CubeSphereMayerVietorisAlignment.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/HurewiczLowDegreeTransport.lean ======
section


noncomputable section

open ContinuousMap

open scoped ContinuousMap

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]
variable {Y : Type u} [TopologicalSpace Y]

theorem hurewiczSphereGeneration_of_homotopyEquiv (n : ℕ) (e : X ≃ₕ Y)
    (h : ∀ y : integralSingularHomology (n + 1) X,
      ∃ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X),
        freeSphereHomologyImage n (integralLiftedSphereGenerator.{u} n)
          (ZerothHomotopy.mk f) = y) :
    ∀ y : integralSingularHomology (n + 1) Y,
      ∃ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, Y),
        freeSphereHomologyImage n (integralLiftedSphereGenerator.{u} n)
          (ZerothHomotopy.mk f) = y := by
  intro y
  obtain ⟨f, hf⟩ := h ((integralSingularHomologyHomotopyEquiv (n + 1) e).symm y)
  refine ⟨e.toFun.comp f, ?_⟩
  have hn := freeSphereHomologyImage_natural n (integralLiftedSphereGenerator.{u} n)
    e.toFun (ZerothHomotopy.mk f)
  rw [freeSpherePostcompose_mk, hf] at hn
  rw [hn]
  exact LinearEquiv.apply_symm_apply (integralSingularHomologyHomotopyEquiv (n + 1) e) y

theorem hurewiczSphereNullhomotopic_of_homotopyEquiv (n : ℕ) (e : X ≃ₕ Y)
    (h : ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X),
      freeSphereHomologyImage n (integralLiftedSphereGenerator.{u} n)
        (ZerothHomotopy.mk f) = 0 → f.Nullhomotopic) :
    ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, Y),
      freeSphereHomologyImage n (integralLiftedSphereGenerator.{u} n)
        (ZerothHomotopy.mk f) = 0 → f.Nullhomotopic := by
  intro f hf
  have hgf : (e.toFun.comp (e.invFun.comp f)).Homotopic f := by
    have h1 : ((e.toFun.comp e.invFun).comp f).Homotopic ((ContinuousMap.id Y).comp f) :=
      e.right_inv.comp (Homotopic.refl f)
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using h1
  have himg : freeSphereHomologyImage n (integralLiftedSphereGenerator.{u} n)
      (ZerothHomotopy.mk (e.invFun.comp f)) = 0 := by
    have hpath : ZerothHomotopy.mk (e.toFun.comp (e.invFun.comp f)) = ZerothHomotopy.mk f :=
      ZerothHomotopy.sound (Joined.somePath ((homotopic_iff_joined _ _).mp hgf))
    have hn := freeSphereHomologyImage_natural n (integralLiftedSphereGenerator.{u} n)
      e.toFun (ZerothHomotopy.mk (e.invFun.comp f))
    rw [freeSpherePostcompose_mk, hpath, hf] at hn
    refine (integralSingularHomologyHomotopyEquiv (n + 1) e).injective ?_
    rw [map_zero]
    exact hn.symm
  obtain ⟨z, hz⟩ := (h (e.invFun.comp f) himg).comp_right e.toFun
  exact ⟨z, hgf.symm.trans hz⟩

theorem hurewiczTwoSphereGeneration_iff_of_homotopyEquiv (e : X ≃ₕ Y) :
    HurewiczTwoSphereGeneration X ↔ HurewiczTwoSphereGeneration Y :=
  ⟨hurewiczSphereGeneration_of_homotopyEquiv 1 e,
    hurewiczSphereGeneration_of_homotopyEquiv 1 e.symm⟩

theorem hurewiczThreeSphereGeneration_iff_of_homotopyEquiv (e : X ≃ₕ Y) :
    HurewiczThreeSphereGeneration X ↔ HurewiczThreeSphereGeneration Y :=
  ⟨hurewiczSphereGeneration_of_homotopyEquiv 2 e,
    hurewiczSphereGeneration_of_homotopyEquiv 2 e.symm⟩

theorem hurewiczTwoSphereNullhomotopic_iff_of_homotopyEquiv (e : X ≃ₕ Y) :
    HurewiczTwoSphereNullhomotopic X ↔ HurewiczTwoSphereNullhomotopic Y :=
  ⟨hurewiczSphereNullhomotopic_of_homotopyEquiv 1 e,
    hurewiczSphereNullhomotopic_of_homotopyEquiv 1 e.symm⟩

theorem hurewiczThreeSphereNullhomotopic_iff_of_homotopyEquiv (e : X ≃ₕ Y) :
    HurewiczThreeSphereNullhomotopic X ↔ HurewiczThreeSphereNullhomotopic Y :=
  ⟨hurewiczSphereNullhomotopic_of_homotopyEquiv 2 e,
    hurewiczSphereNullhomotopic_of_homotopyEquiv 2 e.symm⟩

theorem forall_sphereHurewicz_eq_zero_of_freeSphereNullhomotopic [SimplyConnectedSpace X]
    (n : ℕ) (x : X)
    (c : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n))
    (h : ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X),
      freeSphereHomologyImage n c (ZerothHomotopy.mk f) = 0 → f.Nullhomotopic) :
    ∀ a : HomotopyGroup (Fin (n + 1)) X x, sphereHurewicz n x c a = 0 → a = 1 :=
  (forall_sphereHurewicz_eq_zero_iff_forall_freeSphereHomologyImage_eq_zero n x c).mpr
    (fun f hf => (zerothHomotopy_mk_eq_const_iff_nullhomotopic n x f).mpr (h f hf))

theorem forall_sphereHurewicz_eq_zero_of_sphereNullhomotopic [SimplyConnectedSpace X]
    (n : ℕ) (x : X)
    (h : ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X),
      freeSphereHomologyImage n (integralLiftedSphereGenerator.{u} n)
        (ZerothHomotopy.mk f) = 0 → f.Nullhomotopic) :
    ∀ a : HomotopyGroup (Fin (n + 1)) X x,
      sphereHurewicz n x (integralLiftedSphereGenerator.{u} n) a = 0 → a = 1 :=
  forall_sphereHurewicz_eq_zero_of_freeSphereNullhomotopic n x
    (integralLiftedSphereGenerator.{u} n) h

theorem subsingleton_homotopyGroup_of_subsingleton_homology_of_sphereNullhomotopic
    [SimplyConnectedSpace X] (n : ℕ) (x : X)
    (h : ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X),
      freeSphereHomologyImage n (integralLiftedSphereGenerator.{u} n)
        (ZerothHomotopy.mk f) = 0 → f.Nullhomotopic)
    [Subsingleton (integralSingularHomology (n + 1) X)] :
    Subsingleton (HomotopyGroup (Fin (n + 1)) X x) := by
  refine ⟨fun a b => ?_⟩
  have hker := forall_sphereHurewicz_eq_zero_of_sphereNullhomotopic n x h
  have h1 : a * b⁻¹ = 1 := hker (a * b⁻¹) (Subsingleton.elim _ _)
  exact mul_inv_eq_one.mp h1

theorem homotopyTwo_subsingleton_of_homologyTwo_of_sphereNullhomotopic
    [SimplyConnectedSpace X] (h : HurewiczTwoSphereNullhomotopic X)
    [Subsingleton (integralSingularHomology 2 X)] (x : X) :
    Subsingleton (HomotopyGroup (Fin 2) X x) :=
  subsingleton_homotopyGroup_of_subsingleton_homology_of_sphereNullhomotopic 1 x h

theorem homotopyThree_subsingleton_of_homologyThree_of_sphereNullhomotopic
    [SimplyConnectedSpace X] (h : HurewiczThreeSphereNullhomotopic X)
    [Subsingleton (integralSingularHomology 3 X)] (x : X) :
    Subsingleton (HomotopyGroup (Fin 3) X x) :=
  subsingleton_homotopyGroup_of_subsingleton_homology_of_sphereNullhomotopic 2 x h

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology in
theorem injective_hurewiczThree_of_freeSphereNullhomotopic [SimplyConnectedSpace X] (x : X)
    (h : ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X),
      freeSphereHomologyImage 2 cubeSphereFundamentalClass (ZerothHomotopy.mk f) = 0 →
        f.Nullhomotopic) :
    Function.Injective (hurewiczThree x) := by
  have hker : ∀ a : HomotopyGroup (Fin 3) X x, hurewiczThree x a = 0 → a = 1 :=
    fun a ha => forall_sphereHurewicz_eq_zero_of_freeSphereNullhomotopic 2 x
      cubeSphereFundamentalClass h a
      ((congrFun (sphereHurewicz_cubeSphereFundamentalClass x) a).trans ha)
  intro a b hab
  have hb : hurewiczThree x b⁻¹ = -hurewiczThree x b := by
    simpa using hurewiczThree_zpow b (-1)
  have h0 : hurewiczThree x (a * b⁻¹) = 0 := by
    rw [hurewiczThree_mul, hab, hb, add_neg_cancel]
  exact mul_inv_eq_one.mp (hker (a * b⁻¹) h0)

theorem sphereHurewiczTwoCanonical_iff_hurewiczTwoBijective_of_multiplicative
    (hmul : HurewiczTwoMultiplicative X) :
    SphereHurewiczTwoCanonical X ↔ HurewiczTwoBijective X :=
  ⟨hurewiczTwoBijective_of_sphereHurewiczTwoCanonical,
    fun h x => ⟨h x, hmul x (integralLiftedSphereGenerator.{u} 1)
      (integralLiftedSphereGenerator_isGenerator 1)⟩⟩

theorem sphereHurewiczThreeCanonical_iff_hurewiczThreeBijective_of_multiplicative
    (hmul : HurewiczThreeMultiplicative X) :
    SphereHurewiczThreeCanonical X ↔ HurewiczThreeBijective X :=
  ⟨hurewiczThreeBijective_of_sphereHurewiczThreeCanonical,
    fun h x hπ => ⟨h x hπ, hmul x hπ (integralLiftedSphereGenerator.{u} 2)
      (integralLiftedSphereGenerator_isGenerator 2)⟩⟩

theorem hurewiczTwoBijective_iff_of_homotopyEquiv (e : X ≃ₕ Y) [SimplyConnectedSpace X]
    [SimplyConnectedSpace Y] (x : X) (y : Y)
    (hsq : IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u}) :
    HurewiczTwoBijective X ↔ HurewiczTwoBijective Y := by
  rw [hurewiczTwoBijective_iff_sphereCriterion_of_multiplicative
      (hurewiczTwoMultiplicative_of_squareSphereFundamentalClass_isGenerator (X := X) hsq) x,
    hurewiczTwoBijective_iff_sphereCriterion_of_multiplicative
      (hurewiczTwoMultiplicative_of_squareSphereFundamentalClass_isGenerator (X := Y) hsq) y,
    hurewiczTwoSphereGeneration_iff_of_homotopyEquiv e,
    hurewiczTwoSphereNullhomotopic_iff_of_homotopyEquiv e]

theorem sphereHurewiczTwoCanonical_iff_of_homotopyEquiv (e : X ≃ₕ Y) [SimplyConnectedSpace X]
    [SimplyConnectedSpace Y] (x : X) (y : Y)
    (hsq : IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u}) :
    SphereHurewiczTwoCanonical X ↔ SphereHurewiczTwoCanonical Y := by
  rw [sphereHurewiczTwoCanonical_iff_hurewiczTwoBijective_of_multiplicative
      (hurewiczTwoMultiplicative_of_squareSphereFundamentalClass_isGenerator (X := X) hsq),
    hurewiczTwoBijective_iff_of_homotopyEquiv e x y hsq,
    ← sphereHurewiczTwoCanonical_iff_hurewiczTwoBijective_of_multiplicative
      (hurewiczTwoMultiplicative_of_squareSphereFundamentalClass_isGenerator (X := Y) hsq)]

theorem hurewiczThreeBijective_iff_of_homotopyEquiv (e : X ≃ₕ Y) [SimplyConnectedSpace X]
    [SimplyConnectedSpace Y] (x : X) (y : Y)
    (hπx : Subsingleton (HomotopyGroup (Fin 2) X x))
    (hπy : Subsingleton (HomotopyGroup (Fin 2) Y y))
    (hc : IsSphereHomologyGenerator.{u} 2 cubeSphereFundamentalClass.{u}) :
    HurewiczThreeBijective X ↔ HurewiczThreeBijective Y := by
  rw [hurewiczThreeBijective_iff_sphereCriterion_of_multiplicative
      (hurewiczThreeMultiplicative_of_cubeSphereFundamentalClass_isSphereHomologyGenerator
        (X := X) hc) x hπx,
    hurewiczThreeBijective_iff_sphereCriterion_of_multiplicative
      (hurewiczThreeMultiplicative_of_cubeSphereFundamentalClass_isSphereHomologyGenerator
        (X := Y) hc) y hπy,
    hurewiczThreeSphereGeneration_iff_of_homotopyEquiv e,
    hurewiczThreeSphereNullhomotopic_iff_of_homotopyEquiv e]

theorem sphereHurewiczThreeCanonical_iff_of_homotopyEquiv (e : X ≃ₕ Y) [SimplyConnectedSpace X]
    [SimplyConnectedSpace Y] (x : X) (y : Y)
    (hπx : Subsingleton (HomotopyGroup (Fin 2) X x))
    (hπy : Subsingleton (HomotopyGroup (Fin 2) Y y))
    (hc : IsSphereHomologyGenerator.{u} 2 cubeSphereFundamentalClass.{u}) :
    SphereHurewiczThreeCanonical X ↔ SphereHurewiczThreeCanonical Y := by
  rw [sphereHurewiczThreeCanonical_iff_hurewiczThreeBijective_of_multiplicative
      (hurewiczThreeMultiplicative_of_cubeSphereFundamentalClass_isSphereHomologyGenerator
        (X := X) hc),
    hurewiczThreeBijective_iff_of_homotopyEquiv e x y hπx hπy hc,
    ← sphereHurewiczThreeCanonical_iff_hurewiczThreeBijective_of_multiplicative
      (hurewiczThreeMultiplicative_of_cubeSphereFundamentalClass_isSphereHomologyGenerator
        (X := Y) hc)]

theorem isSphereHomologyGenerator_squareSphereFundamentalClass_of_cubeSphereFundamentalClass
    {B : Type u} [AddCommGroup B] [Module ℤ B]
    (f : CubeSphereMayerVietorisSource.{u} ≃ₗ[ℤ] B) (g : B ≃ₗ[ℤ] ℤ)
    (τ : B ≃ₗ[ℤ] integralSingularHomology 2 (liftedHomotopySphere.{u} 1))
    (halign : cubeSquareHomologyAlignment f τ)
    (hc : IsSphereHomologyGenerator.{u} 2 cubeSphereFundamentalClass.{u}) :
    IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u} :=
  (isSphereHomologyGenerator_cubeSphereFundamentalClass_iff_squareSphereFundamentalClass
    f g τ halign).mp hc

theorem hurewiczTwoMultiplicative_of_cubeSphereFundamentalClass_isSphereHomologyGenerator
    {B : Type u} [AddCommGroup B] [Module ℤ B]
    (f : CubeSphereMayerVietorisSource.{u} ≃ₗ[ℤ] B) (g : B ≃ₗ[ℤ] ℤ)
    (τ : B ≃ₗ[ℤ] integralSingularHomology 2 (liftedHomotopySphere.{u} 1))
    (halign : cubeSquareHomologyAlignment f τ)
    (hc : IsSphereHomologyGenerator.{u} 2 cubeSphereFundamentalClass.{u}) :
    HurewiczTwoMultiplicative X :=
  hurewiczTwoMultiplicative_of_squareSphereFundamentalClass_isGenerator (X := X)
    (isSphereHomologyGenerator_squareSphereFundamentalClass_of_cubeSphereFundamentalClass
      f g τ halign hc)

theorem hurewiczThreeMultiplicative_of_squareSphereFundamentalClass_isSphereHomologyGenerator
    {B : Type u} [AddCommGroup B] [Module ℤ B]
    (f : CubeSphereMayerVietorisSource.{u} ≃ₗ[ℤ] B) (g : B ≃ₗ[ℤ] ℤ)
    (τ : B ≃ₗ[ℤ] integralSingularHomology 2 (liftedHomotopySphere.{u} 1))
    (halign : cubeSquareHomologyAlignment f τ)
    (hc : IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u}) :
    HurewiczThreeMultiplicative X :=
  hurewiczThreeMultiplicative_of_cubeSphereFundamentalClass_isSphereHomologyGenerator (X := X)
    ((isSphereHomologyGenerator_cubeSphereFundamentalClass_iff_squareSphereFundamentalClass
      f g τ halign).mpr hc)

theorem hurewiczTwoMultiplicative_and_hurewiczThreeMultiplicative_of_squareSphereFundamentalClass
    {B : Type u} [AddCommGroup B] [Module ℤ B]
    (f : CubeSphereMayerVietorisSource.{u} ≃ₗ[ℤ] B) (g : B ≃ₗ[ℤ] ℤ)
    (τ : B ≃ₗ[ℤ] integralSingularHomology 2 (liftedHomotopySphere.{u} 1))
    (halign : cubeSquareHomologyAlignment f τ)
    (hc : IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u}) :
    HurewiczTwoMultiplicative X ∧ HurewiczThreeMultiplicative X :=
  ⟨hurewiczTwoMultiplicative_of_squareSphereFundamentalClass_isGenerator (X := X) hc,
    hurewiczThreeMultiplicative_of_squareSphereFundamentalClass_isSphereHomologyGenerator
      f g τ halign hc⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/HurewiczLowDegreeTransport.lean ======
