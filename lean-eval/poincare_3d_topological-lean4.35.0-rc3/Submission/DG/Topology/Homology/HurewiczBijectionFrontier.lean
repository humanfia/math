-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/LowDegreeHurewiczNonvacuity.lean, DifferentialGeometry/Topology/Homology/LiftedSphereRelativeBridge.lean, DifferentialGeometry/Topology/Homology/HurewiczBijectionFrontier.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homology.SphereGeneratorCriterion
import Submission.DG.External.CanonicalTopology.Topology.Homology.SphereHomologyVanishing
import Submission.DG.External.CanonicalTopology.Topology.Homology.Homotopy
import Submission.DG.Topology.Homology.ContractibleCoverChainEvaluation
import Submission.DG.Topology.Homology.LiftedSquareBoundaryDegree
import Submission.DG.Topology.Homology.HurewiczFrontier
import Submission.DG.Topology.Homology.HurewiczNullhomotopyCriterion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/LowDegreeHurewiczNonvacuity.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits Metric Module

universe u

namespace DifferentialGeometry.Topology

theorem not_isSphereHomologyGenerator_zero (n : ℕ) :
    ¬ IsSphereHomologyGenerator n
      (0 : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n)) := by
  intro h
  obtain ⟨φ, hφ⟩ := (isSphereHomologyGenerator_iff_exists_functional n 0).mp h
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (by rw [map_zero] at hφ; exact hφ)

theorem exists_functional_integralLiftedSphereGenerator_eq_one (n : ℕ) :
    ∃ φ : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n) →ₗ[ℤ] ℤ,
      φ (integralLiftedSphereGenerator.{u} n) = 1 :=
  ⟨(integralLiftedSphereTopEquiv n).toLinearMap, integralLiftedSphereGenerator_coordinate n⟩

theorem bijective_zsmul_integralLiftedSphereGenerator (n : ℕ) :
    Function.Bijective (fun z : ℤ => z • integralLiftedSphereGenerator.{u} n) :=
  (isSphereHomologyGenerator_iff_bijective_zsmul n _).mp
    (integralLiftedSphereGenerator_isGenerator n)

theorem not_bijective_zsmul_zero_sphereGenerator (n : ℕ) :
    ¬ Function.Bijective
      (fun z : ℤ => z •
        (0 : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n))) :=
  fun h => not_isSphereHomologyGenerator_zero n
    ((isSphereHomologyGenerator_iff_bijective_zsmul n 0).mpr h)

theorem subsingleton_integralSingularHomology_two_threeSphere :
    Subsingleton (integralSingularHomology 2
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  integralSphereHomology_subsingleton 3 2 (EuclideanSpace ℝ (Fin 4))
    (by simp) (by norm_num) (by norm_num)

theorem subsingleton_integralSingularHomology_two_liftedHomotopySphere_two :
    Subsingleton (integralSingularHomology 2 (liftedHomotopySphere.{u} 2)) := by
  have h : Subsingleton (integralSingularHomology 2
      (sphere (0 : liftedSphereSpace.{u} 2) 1)) :=
    integralSphereHomology_subsingleton 3 2 (liftedSphereSpace.{u} 2)
      (liftedSphereSpace_finrank 2) (by norm_num) (by norm_num)
  exact ⟨fun a b => (integralSingularHomologyHomotopyEquiv 2
    (liftedSphereHomeomorph.{u} 2).toHomotopyEquiv).injective
      (h.allEq _ _)⟩

theorem not_subsingleton_integralSingularHomology_two_twoSphere :
    ¬ Subsingleton (integralSingularHomology 2
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  intro h
  let e := integralSphereTopHomologyEquiv 1 (EuclideanSpace ℝ (Fin 3)) (by simp)
  have : Subsingleton ℤ :=
    ⟨fun a b => e.symm.injective (h.allEq (e.symm a) (e.symm b))⟩
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (this.allEq 0 1)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/LowDegreeHurewiczNonvacuity.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/LiftedSphereRelativeBridge.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module
open scoped Topology

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

theorem integralAbsoluteToRelative_singleton_injective (b : X) (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (integralAbsoluteToRelative n ({b} : Set X)) :=
  integralAbsoluteToRelative_injective_of_subsingleton n {b}
    (integralSingularHomology_subsingleton_of_contractible n hn ({b} : Set X))

theorem integralAbsoluteToRelative_singleton_surjective (b : X) {n : ℕ} (hn : 1 < n) :
    Function.Surjective (integralAbsoluteToRelative n ({b} : Set X)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hspec : LinearMap.range (integralAbsoluteToRelative (m + 1) ({b} : Set X)) =
      LinearMap.ker (integralRelativeConnecting m ({b} : Set X)) :=
    (LinearMap.exact_iff.mp (integralRelative_exact_relative m ({b} : Set X))).symm
  have hzero : integralRelativeConnecting m ({b} : Set X) = 0 := by
    refine LinearMap.ext fun y => ?_
    let hsub : Subsingleton (integralSingularHomology m ({b} : Set X)) :=
      integralSingularHomology_subsingleton_of_contractible m (by omega) ({b} : Set X)
    exact @Subsingleton.elim _ hsub _ _
  exact LinearMap.range_eq_top.mp (by rw [hspec, hzero, LinearMap.ker_zero])

theorem integralAbsoluteToRelative_singleton_bijective (b : X) {n : ℕ} (hn : 1 < n) :
    Function.Bijective (integralAbsoluteToRelative n ({b} : Set X)) :=
  ⟨integralAbsoluteToRelative_singleton_injective b n (by omega),
    integralAbsoluteToRelative_singleton_surjective b hn⟩

theorem linearEquiv_symm_toLinearMap_apply {M N : Type u} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (e : M ≃ₗ[ℤ] N) (y : M) :
    e.symm.toLinearMap (e y) = y :=
  LinearEquiv.symm_apply_apply e y

theorem linearEquiv_toLinearMap_apply {M N : Type u} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (e : M ≃ₗ[ℤ] N) (y : M) :
    e.toLinearMap y = e y := rfl

theorem exists_linearMap_eq_one_iff_of_linearEquiv {M N : Type u} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (e : M ≃ₗ[ℤ] N) (x : M) :
    (∃ φ : M →ₗ[ℤ] ℤ, φ x = 1) ↔ ∃ ψ : N →ₗ[ℤ] ℤ, ψ (e x) = 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.comp e.symm.toLinearMap, ?_⟩
    rw [LinearMap.comp_apply, linearEquiv_symm_toLinearMap_apply, hφ]
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ.comp e.toLinearMap, ?_⟩
    rw [LinearMap.comp_apply, linearEquiv_toLinearMap_apply, hψ]

theorem isSphereHomologyGenerator_iff_exists_relative_functional (n : ℕ) (hn : 0 < n)
    (b : liftedHomotopySphere.{u} n)
    (c : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n)) :
    IsSphereHomologyGenerator n c ↔
      ∃ ψ : integralRelativeHomology (n + 1)
          ({b} : Set (liftedHomotopySphere.{u} n)) →ₗ[ℤ] ℤ,
        ψ (integralAbsoluteToRelative (n + 1)
          ({b} : Set (liftedHomotopySphere.{u} n)) c) = 1 := by
  rw [isSphereHomologyGenerator_iff_exists_functional n c]
  exact exists_linearMap_eq_one_iff_of_linearEquiv
    (LinearEquiv.ofBijective
      (integralAbsoluteToRelative (n + 1) ({b} : Set (liftedHomotopySphere.{u} n)))
      (integralAbsoluteToRelative_singleton_bijective b (X := liftedHomotopySphere.{u} n)
        (by omega))) c

theorem exists_relative_functional_integralLiftedSphereGenerator (n : ℕ) (hn : 0 < n)
    (b : liftedHomotopySphere.{u} n) :
    ∃ ψ : integralRelativeHomology (n + 1)
        ({b} : Set (liftedHomotopySphere.{u} n)) →ₗ[ℤ] ℤ,
      ψ (integralAbsoluteToRelative (n + 1)
        ({b} : Set (liftedHomotopySphere.{u} n))
        (integralLiftedSphereGenerator.{u} n)) = 1 :=
  (isSphereHomologyGenerator_iff_exists_relative_functional n hn b
    (integralLiftedSphereGenerator.{u} n)).mp (integralLiftedSphereGenerator_isGenerator n)

theorem squareSphereFundamentalClass_isSphereHomologyGenerator_iff_exists_relative_functional :
    IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u} ↔
      ∃ ψ : integralRelativeHomology 2 (liftedSphereBasepoint.{u}) →ₗ[ℤ] ℤ,
        ψ (integralAbsoluteToRelative 2 (liftedSphereBasepoint.{u})
          squareSphereFundamentalClass) = 1 :=
  isSphereHomologyGenerator_iff_exists_relative_functional 1 (by norm_num)
    (ULift.up (cubeSphereBasepoint 1)) squareSphereFundamentalClass

theorem squareSphereFundamentalClass_isSphereHomologyGenerator_iff_exists_collapse_functional :
    IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u} ↔
      ∃ ψ : integralRelativeHomology 2 (liftedSphereBasepoint.{u}) →ₗ[ℤ] ℤ,
        ψ (integralRelativeHomologyMap 2 liftedSquareCollapse.{u} liftedSquareCollapse_mapsTo
          liftedSquareRelativeFundamentalClass.{u}) = 1 := by
  rw [squareSphereFundamentalClass_isSphereHomologyGenerator_iff_exists_relative_functional,
    ← integralRelativeHomologyMap_liftedSquareCollapse_liftedSquareRelativeFundamentalClass]

theorem squareSphereFundamentalClass_isSphereHomologyGenerator_of_collapse_bijective
    (hT : Function.Bijective (integralRelativeHomologyMap 2 liftedSquareCollapse.{u}
      liftedSquareCollapse_mapsTo))
    (hrel : ∃ φ : integralRelativeHomology 2 (liftedSquareBoundary.{u}) →ₗ[ℤ] ℤ,
      φ liftedSquareRelativeFundamentalClass.{u} = 1) :
    IsSphereHomologyGenerator.{u} 1 squareSphereFundamentalClass.{u} := by
  obtain ⟨φ, hφ⟩ := hrel
  let e := LinearEquiv.ofBijective (integralRelativeHomologyMap 2 liftedSquareCollapse.{u}
    liftedSquareCollapse_mapsTo) hT
  refine (squareSphereFundamentalClass_isSphereHomologyGenerator_iff_exists_collapse_functional).mpr
    ⟨φ.comp e.symm.toLinearMap, ?_⟩
  have hx : e liftedSquareRelativeFundamentalClass.{u} =
      integralRelativeHomologyMap 2 liftedSquareCollapse.{u} liftedSquareCollapse_mapsTo
        liftedSquareRelativeFundamentalClass.{u} := rfl
  rw [← hx, LinearMap.comp_apply, linearEquiv_symm_toLinearMap_apply, hφ]

theorem hurewicz_two_mul_of_liftedSquareCollapse_bijective
    (hT : Function.Bijective (integralRelativeHomologyMap 2 liftedSquareCollapse.{u}
      liftedSquareCollapse_mapsTo))
    (hrel : ∃ φ : integralRelativeHomology 2 (liftedSquareBoundary.{u}) →ₗ[ℤ] ℤ,
      φ liftedSquareRelativeFundamentalClass.{u} = 1)
    (x : X) (c : integralSingularHomology 2 (liftedHomotopySphere.{u} 1))
    (hc : IsSphereHomologyGenerator 1 c) :
    ∀ a b : HomotopyGroup (Fin 2) X x,
      sphereHurewicz 1 x c (a * b) = sphereHurewicz 1 x c a + sphereHurewicz 1 x c b :=
  hurewicz_two_mul x
    (squareSphereFundamentalClass_isSphereHomologyGenerator_of_collapse_bijective hT hrel) c hc

theorem not_exists_linearMap_eq_one_of_subsingleton {M : Type u} [AddCommGroup M] [Module ℤ M]
    (hsub : Subsingleton M) (x : M) : ¬ ∃ φ : M →ₗ[ℤ] ℤ, φ x = 1 := by
  rintro ⟨φ, hφ⟩
  rw [@Subsingleton.elim _ hsub x 0, map_zero] at hφ
  exact zero_ne_one hφ

theorem subsingleton_integralRelativeHomology_singleton_of_subsingleton_homology (b : X)
    {n : ℕ} (hn : 1 < n) (h : Subsingleton (integralSingularHomology n X)) :
    Subsingleton (integralRelativeHomology n ({b} : Set X)) := by
  have hbij := integralAbsoluteToRelative_singleton_bijective b hn
  refine ⟨fun y₁ y₂ => ?_⟩
  obtain ⟨z₁, rfl⟩ := hbij.2 y₁
  obtain ⟨z₂, rfl⟩ := hbij.2 y₂
  rw [@Subsingleton.elim _ h z₁ z₂]

theorem pi_unitInterval_nullhomotopic (n : ℕ) :
    (ContinuousMap.id (Fin n → unitInterval)).Nullhomotopic := by
  refine ⟨fun _ => (0 : unitInterval), ⟨ContinuousMap.Homotopy.mk
    ⟨fun p => fun i => ⟨(1 - (p.1 : ℝ)) * (p.2 i : ℝ), ?_, ?_⟩, ?_⟩
    ?_ ?_⟩⟩
  · exact mul_nonneg (by linarith [(p.1).property.1, (p.1).property.2]) (p.2 i).property.1
  · nlinarith [(p.1).property.1, (p.1).property.2, (p.2 i).property.1, (p.2 i).property.2]
  · apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    have h1 : Continuous fun p : unitInterval × (Fin n → unitInterval) =>
        (1 - (p.1 : ℝ)) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous fun p : unitInterval × (Fin n → unitInterval) =>
        ((p.2 i : unitInterval) : ℝ) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
    exact h1.mul h2
  · intro v
    funext i
    apply Subtype.ext
    simp
  · intro v
    funext i
    apply Subtype.ext
    simp

theorem pi_unitInterval_contractible (n : ℕ) : ContractibleSpace (Fin n → unitInterval) :=
  (contractible_iff_id_nullhomotopic (Fin n → unitInterval)).mpr
    (pi_unitInterval_nullhomotopic n)

theorem integralRelativeConnecting_cubeBoundary_bijective :
    Function.Bijective (integralRelativeConnecting 2 (Cube.boundary (Fin 3))) := by
  have h3 : Subsingleton (integralSingularHomology 3 (Fin 3 → unitInterval)) :=
    @integralSingularHomology_subsingleton_of_contractible 3 (by omega) _
      _ (pi_unitInterval_contractible 3)
  have h2 : Subsingleton (integralSingularHomology 2 (Fin 3 → unitInterval)) :=
    @integralSingularHomology_subsingleton_of_contractible 2 (by omega) _
      _ (pi_unitInterval_contractible 3)
  exact ⟨integralRelativeConnecting_injective_of_subsingleton 2 (Cube.boundary (Fin 3)) h3,
    integralRelativeConnecting_surjective_of_subsingleton 2 (Cube.boundary (Fin 3)) h2⟩

noncomputable def cubeBoundaryConnectingEquiv :
    integralRelativeHomology 3 (Cube.boundary (Fin 3)) ≃ₗ[ℤ]
      integralSingularHomology 2 (Cube.boundary (Fin 3)) :=
  letI := pi_unitInterval_contractible 3
  integralRelativeConnectingEquivOfContractible 2 (by omega) (Cube.boundary (Fin 3))

theorem subsingleton_integralRelativeHomology_two_singleton_square (b : Square) :
    Subsingleton (integralRelativeHomology 2 ({b} : Set Square)) :=
  subsingleton_integralRelativeHomology_singleton_of_subsingleton_homology (X := Square) b
    (n := 2) (by norm_num)
    (@integralSingularHomology_subsingleton_of_contractible 2 (by omega) Square _
      square_contractible)

theorem subsingleton_integralRelativeHomology_three_singleton_cube (b : Fin 3 → unitInterval) :
    Subsingleton (integralRelativeHomology 3 ({b} : Set (Fin 3 → unitInterval))) :=
  subsingleton_integralRelativeHomology_singleton_of_subsingleton_homology b (n := 3)
    (by norm_num)
    (@integralSingularHomology_subsingleton_of_contractible 3 (by omega) _ _
      (pi_unitInterval_contractible 3))

theorem not_exists_linearMap_eq_one_integralRelativeHomology_two_singleton_square (b : Square)
    (z : integralRelativeHomology 2 ({b} : Set Square)) :
    ¬ ∃ φ : integralRelativeHomology 2 ({b} : Set Square) →ₗ[ℤ] ℤ, φ z = 1 :=
  not_exists_linearMap_eq_one_of_subsingleton
    (subsingleton_integralRelativeHomology_two_singleton_square b) z

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/LiftedSphereRelativeBridge.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/HurewiczBijectionFrontier.lean ======
section


noncomputable section

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

theorem bijective_sphereHurewicz_iff_of_path (n : ℕ) {x y : X} (p : Path x y)
    (c : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n)) :
    Function.Bijective (sphereHurewicz n x c) ↔
      Function.Bijective (sphereHurewicz n y c) := by
  have hfun : sphereHurewicz n y c =
      (sphereHurewicz n x c) ∘ (homotopyGroupBasepointEquiv n p).symm := by
    funext a
    rw [Function.comp_apply]
    calc sphereHurewicz n y c a
        = sphereHurewicz n y c
            ((homotopyGroupBasepointEquiv n p) ((homotopyGroupBasepointEquiv n p).symm a)) := by
          rw [Equiv.apply_symm_apply]
      _ = sphereHurewicz n x c ((homotopyGroupBasepointEquiv n p).symm a) :=
          sphereHurewicz_transport n p c ((homotopyGroupBasepointEquiv n p).symm a)
  rw [hfun]
  exact (Equiv.bijective_comp (homotopyGroupBasepointEquiv n p).symm (sphereHurewicz n x c)).symm

theorem surjective_sphereHurewicz_iff_surjective_freeSphereHomologyImage
    [PathConnectedSpace X] (n : ℕ) (x : X)
    (c : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n)) :
    Function.Surjective (sphereHurewicz n x c) ↔
      Function.Surjective (freeSphereHomologyImage (X := X) n c) := by
  constructor
  · intro h y
    obtain ⟨a, ha⟩ := h y
    refine ⟨homotopyGroupToFreeSphere n x a, ?_⟩
    change sphereHurewicz n x c a = y
    exact ha
  · intro h y
    obtain ⟨b, hb⟩ := h y
    obtain ⟨a, ha⟩ := homotopyGroupToFreeSphere_surjective n x b
    refine ⟨a, ?_⟩
    change freeSphereHomologyImage (X := X) n c (homotopyGroupToFreeSphere n x a) = y
    rw [ha, hb]

def HurewiczTwoBijective (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, Function.Bijective (sphereHurewicz 1 x (integralLiftedSphereGenerator.{u} 1))

def HurewiczThreeBijective (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, Subsingleton (HomotopyGroup (Fin 2) X x) →
    Function.Bijective (sphereHurewicz 2 x (integralLiftedSphereGenerator.{u} 2))

def HurewiczTwoMultiplicative (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (c : integralSingularHomology 2 (liftedHomotopySphere.{u} 1))
    (_ : IsSphereHomologyGenerator 1 c) (a b : HomotopyGroup (Fin 2) X x),
    sphereHurewicz 1 x c (a * b) = sphereHurewicz 1 x c a + sphereHurewicz 1 x c b

def HurewiczThreeMultiplicative (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (_ : Subsingleton (HomotopyGroup (Fin 2) X x))
    (c : integralSingularHomology 3 (liftedHomotopySphere.{u} 2))
    (_ : IsSphereHomologyGenerator 2 c) (a b : HomotopyGroup (Fin 3) X x),
    sphereHurewicz 2 x c (a * b) = sphereHurewicz 2 x c a + sphereHurewicz 2 x c b

def HurewiczTwoSphereGeneration (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ y : integralSingularHomology 2 X,
    ∃ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X),
      freeSphereHomologyImage 1 (integralLiftedSphereGenerator.{u} 1) (ZerothHomotopy.mk f) = y

def HurewiczTwoSphereNullhomotopic (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X),
    freeSphereHomologyImage 1 (integralLiftedSphereGenerator.{u} 1) (ZerothHomotopy.mk f) = 0 →
      f.Nullhomotopic

def HurewiczThreeSphereGeneration (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ y : integralSingularHomology 3 X,
    ∃ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X),
      freeSphereHomologyImage 2 (integralLiftedSphereGenerator.{u} 2) (ZerothHomotopy.mk f) = y

def HurewiczThreeSphereNullhomotopic (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X),
    freeSphereHomologyImage 2 (integralLiftedSphereGenerator.{u} 2) (ZerothHomotopy.mk f) = 0 →
      f.Nullhomotopic

theorem hurewiczTwoBijective_of_sphereHurewiczTwoCanonical
    (h : SphereHurewiczTwoCanonical X) : HurewiczTwoBijective X :=
  fun x => (h x).1

theorem hurewiczThreeBijective_of_sphereHurewiczThreeCanonical
    (h : SphereHurewiczThreeCanonical X) : HurewiczThreeBijective X :=
  fun x hπ => (h x hπ).1

theorem sphereHurewiczTwoCanonical_of_hurewiczTwoFrontier
    (h : HurewiczTwoBijective X ∧ HurewiczTwoMultiplicative X) :
    SphereHurewiczTwoCanonical X :=
  fun x => ⟨h.1 x, h.2 x (integralLiftedSphereGenerator.{u} 1)
    (integralLiftedSphereGenerator_isGenerator 1)⟩

theorem sphereHurewiczThreeCanonical_of_hurewiczThreeFrontier
    (h : HurewiczThreeBijective X ∧ HurewiczThreeMultiplicative X) :
    SphereHurewiczThreeCanonical X :=
  fun x hπ => ⟨h.1 x hπ, h.2 x hπ (integralLiftedSphereGenerator.{u} 2)
    (integralLiftedSphereGenerator_isGenerator 2)⟩

theorem hurewiczTwoFrontier_iff_sphereHurewiczTwoCanonical :
    (HurewiczTwoBijective X ∧ HurewiczTwoMultiplicative X) ↔
      SphereHurewiczTwoCanonical X :=
  ⟨sphereHurewiczTwoCanonical_of_hurewiczTwoFrontier,
    fun h => ⟨hurewiczTwoBijective_of_sphereHurewiczTwoCanonical h,
      fun x c hc => (IsSphereHurewiczIsomorphism.of_isSphereHomologyGenerator 1 (c := c) x hc
        (h x)).2⟩⟩

theorem hurewiczThreeFrontier_iff_sphereHurewiczThreeCanonical :
    (HurewiczThreeBijective X ∧ HurewiczThreeMultiplicative X) ↔
      SphereHurewiczThreeCanonical X :=
  ⟨sphereHurewiczThreeCanonical_of_hurewiczThreeFrontier,
    fun h => ⟨hurewiczThreeBijective_of_sphereHurewiczThreeCanonical h,
      fun x hπ c hc => (IsSphereHurewiczIsomorphism.of_isSphereHomologyGenerator 2 (c := c) x hc
        (h x hπ)).2⟩⟩

theorem hurewicz_two_isomorphism_of_frontier
    (h : HurewiczTwoBijective X ∧ HurewiczTwoMultiplicative X)
    (x : X) (c : integralSingularHomology 2 (liftedHomotopySphere.{u} 1))
    (hc : IsSphereHomologyGenerator 1 c) :
    Function.Bijective (sphereHurewicz 1 x c) ∧
      ∀ a b : HomotopyGroup (Fin 2) X x,
        sphereHurewicz 1 x c (a * b) = sphereHurewicz 1 x c a + sphereHurewicz 1 x c b :=
  sphereHurewicz_two_isomorphism_of_canonical_generator
    (sphereHurewiczTwoCanonical_of_hurewiczTwoFrontier h) x c hc

theorem hurewicz_three_isomorphism_of_frontier
    (h : HurewiczThreeBijective X ∧ HurewiczThreeMultiplicative X)
    (x : X) (hπ₂ : Subsingleton (HomotopyGroup (Fin 2) X x))
    (c : integralSingularHomology 3 (liftedHomotopySphere.{u} 2))
    (hc : IsSphereHomologyGenerator 2 c) :
    Function.Bijective (sphereHurewicz 2 x c) ∧
      ∀ a b : HomotopyGroup (Fin 3) X x,
        sphereHurewicz 2 x c (a * b) = sphereHurewicz 2 x c a + sphereHurewicz 2 x c b :=
  sphereHurewicz_three_isomorphism_of_canonical_generator
    (sphereHurewiczThreeCanonical_of_hurewiczThreeFrontier h) x hπ₂ c hc

theorem hurewicz_two_isomorphism_iff_frontier :
    (∀ (x : X) (c : integralSingularHomology 2 (liftedHomotopySphere.{u} 1))
      (_ : IsSphereHomologyGenerator 1 c),
        Function.Bijective (sphereHurewicz 1 x c) ∧
          ∀ a b : HomotopyGroup (Fin 2) X x,
            sphereHurewicz 1 x c (a * b) = sphereHurewicz 1 x c a + sphereHurewicz 1 x c b) ↔
      HurewiczTwoBijective X ∧ HurewiczTwoMultiplicative X :=
  ⟨fun h => ⟨fun x => (h x (integralLiftedSphereGenerator.{u} 1)
      (integralLiftedSphereGenerator_isGenerator 1)).1,
    fun x c hc => (h x c hc).2⟩,
    fun h x c hc => hurewicz_two_isomorphism_of_frontier h x c hc⟩

theorem hurewicz_three_isomorphism_iff_frontier :
    (∀ (x : X) (_ : Subsingleton (HomotopyGroup (Fin 2) X x))
      (c : integralSingularHomology 3 (liftedHomotopySphere.{u} 2))
      (_ : IsSphereHomologyGenerator 2 c),
        Function.Bijective (sphereHurewicz 2 x c) ∧
          ∀ a b : HomotopyGroup (Fin 3) X x,
            sphereHurewicz 2 x c (a * b) = sphereHurewicz 2 x c a + sphereHurewicz 2 x c b) ↔
      HurewiczThreeBijective X ∧ HurewiczThreeMultiplicative X :=
  ⟨fun h => ⟨fun x hπ => (h x hπ (integralLiftedSphereGenerator.{u} 2)
      (integralLiftedSphereGenerator_isGenerator 2)).1,
    fun x hπ c hc => (h x hπ c hc).2⟩,
    fun h x hπ c hc => hurewicz_three_isomorphism_of_frontier h x hπ c hc⟩

theorem hurewiczTwoMultiplicative_of_liftedSquareCollapse_bijective
    (hT : Function.Bijective (integralRelativeHomologyMap 2 liftedSquareCollapse.{u}
      liftedSquareCollapse_mapsTo))
    (hrel : ∃ φ : integralRelativeHomology 2 (liftedSquareBoundary.{u}) →ₗ[ℤ] ℤ,
      φ liftedSquareRelativeFundamentalClass.{u} = 1) :
    HurewiczTwoMultiplicative X :=
  fun x c hc => hurewicz_two_mul_of_liftedSquareCollapse_bijective hT hrel x c hc

theorem hurewiczTwoSphereGeneration_of_hurewiczTwoBijective [PathConnectedSpace X]
    (h : HurewiczTwoBijective X) (x : X) : HurewiczTwoSphereGeneration X := by
  change ∀ y : integralSingularHomology 2 X,
    ∃ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X),
      freeSphereHomologyImage 1 (integralLiftedSphereGenerator.{u} 1) (ZerothHomotopy.mk f) = y
  intro y
  obtain ⟨a, ha⟩ :=
    (surjective_sphereHurewicz_iff_surjective_freeSphereHomologyImage 1 x
      (integralLiftedSphereGenerator.{u} 1)).mp (h x).2 y
  have hout : ZerothHomotopy.mk (Quotient.out a) = a := Quotient.out_eq a
  exact ⟨Quotient.out a, by rw [hout]; exact ha⟩

theorem hurewiczTwoSphereNullhomotopic_of_hurewiczTwoBijective [PathConnectedSpace X]
    (h : HurewiczTwoBijective X) (x : X) : HurewiczTwoSphereNullhomotopic X := by
  change ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X),
    freeSphereHomologyImage 1 (integralLiftedSphereGenerator.{u} 1) (ZerothHomotopy.mk f) = 0 →
      f.Nullhomotopic
  intro f hf
  obtain ⟨a, ha⟩ := homotopyGroupToFreeSphere_surjective 1 x (ZerothHomotopy.mk f)
  have hzero : sphereHurewicz 1 x (integralLiftedSphereGenerator.{u} 1) a = 0 := by
    change freeSphereHomologyImage 1 (integralLiftedSphereGenerator.{u} 1)
      (homotopyGroupToFreeSphere 1 x a) = 0
    rw [ha, hf]
  have hone := forall_sphereHurewicz_eq_zero_of_injective 1 x
    (integralLiftedSphereGenerator.{u} 1) (h x).1 a hzero
  have hmk : ZerothHomotopy.mk f = ZerothHomotopy.mk (ContinuousMap.const _ x) := by
    rw [← ha, hone, homotopyGroupToFreeSphere_one]
  exact (zerothHomotopy_mk_eq_const_iff_nullhomotopic 1 x f).mp hmk

theorem hurewiczThreeSphereGeneration_of_hurewiczThreeBijective [PathConnectedSpace X]
    (h : HurewiczThreeBijective X) (x : X)
    (hπ : Subsingleton (HomotopyGroup (Fin 2) X x)) : HurewiczThreeSphereGeneration X := by
  change ∀ y : integralSingularHomology 3 X,
    ∃ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X),
      freeSphereHomologyImage 2 (integralLiftedSphereGenerator.{u} 2) (ZerothHomotopy.mk f) = y
  intro y
  obtain ⟨a, ha⟩ :=
    (surjective_sphereHurewicz_iff_surjective_freeSphereHomologyImage 2 x
      (integralLiftedSphereGenerator.{u} 2)).mp (h x hπ).2 y
  have hout : ZerothHomotopy.mk (Quotient.out a) = a := Quotient.out_eq a
  exact ⟨Quotient.out a, by rw [hout]; exact ha⟩

theorem hurewiczThreeSphereNullhomotopic_of_hurewiczThreeBijective [PathConnectedSpace X]
    (h : HurewiczThreeBijective X) (x : X)
    (hπ : Subsingleton (HomotopyGroup (Fin 2) X x)) :
    HurewiczThreeSphereNullhomotopic X := by
  change ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X),
    freeSphereHomologyImage 2 (integralLiftedSphereGenerator.{u} 2) (ZerothHomotopy.mk f) = 0 →
      f.Nullhomotopic
  intro f hf
  obtain ⟨a, ha⟩ := homotopyGroupToFreeSphere_surjective 2 x (ZerothHomotopy.mk f)
  have hzero : sphereHurewicz 2 x (integralLiftedSphereGenerator.{u} 2) a = 0 := by
    change freeSphereHomologyImage 2 (integralLiftedSphereGenerator.{u} 2)
      (homotopyGroupToFreeSphere 2 x a) = 0
    rw [ha, hf]
  have hone := forall_sphereHurewicz_eq_zero_of_injective 2 x
    (integralLiftedSphereGenerator.{u} 2) (h x hπ).1 a hzero
  have hmk : ZerothHomotopy.mk f = ZerothHomotopy.mk (ContinuousMap.const _ x) := by
    rw [← ha, hone, homotopyGroupToFreeSphere_one]
  exact (zerothHomotopy_mk_eq_const_iff_nullhomotopic 2 x f).mp hmk

theorem hurewiczTwoBijective_iff_sphereCriterion_of_multiplicative [SimplyConnectedSpace X]
    (hmul : HurewiczTwoMultiplicative X) (x₀ : X) :
    HurewiczTwoBijective X ↔
      HurewiczTwoSphereGeneration X ∧ HurewiczTwoSphereNullhomotopic X := by
  constructor
  · intro h
    exact ⟨hurewiczTwoSphereGeneration_of_hurewiczTwoBijective h x₀,
      hurewiczTwoSphereNullhomotopic_of_hurewiczTwoBijective h x₀⟩
  · rintro ⟨hg, hk⟩
    have hgen : ∀ y : integralSingularHomology 2 X,
        ∃ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X),
          freeSphereHomologyImage 1 (integralLiftedSphereGenerator.{u} 1)
            (ZerothHomotopy.mk f) = y := hg
    have hnull' : ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X),
        freeSphereHomologyImage 1 (integralLiftedSphereGenerator.{u} 1)
          (ZerothHomotopy.mk f) = 0 → f.Nullhomotopic := hk
    have hnull : ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X),
        freeSphereHomologyImage 1 (integralLiftedSphereGenerator.{u} 1)
          (ZerothHomotopy.mk f) = 0 →
        ZerothHomotopy.mk f = ZerothHomotopy.mk (ContinuousMap.const _ x₀) :=
      fun f hf => (zerothHomotopy_mk_eq_const_iff_nullhomotopic 1 x₀ f).mpr (hnull' f hf)
    have hx₀ : Function.Bijective (sphereHurewicz 1 x₀
        (integralLiftedSphereGenerator.{u} 1)) :=
      (bijective_sphereHurewicz_iff_forall_exists_map_eq_and_nullhomotopic_of_additive 1 x₀
        (integralLiftedSphereGenerator.{u} 1)
        (hmul x₀ (integralLiftedSphereGenerator.{u} 1)
          (integralLiftedSphereGenerator_isGenerator 1))).mpr ⟨hgen, hnull⟩
    intro x
    exact (bijective_sphereHurewicz_iff_of_path 1
      (PathConnectedSpace.somePath x₀ x) (integralLiftedSphereGenerator.{u} 1)).mp hx₀

theorem hurewiczThreeBijective_iff_sphereCriterion_of_multiplicative [SimplyConnectedSpace X]
    (hmul : HurewiczThreeMultiplicative X) (x₀ : X)
    (hπ₀ : Subsingleton (HomotopyGroup (Fin 2) X x₀)) :
    HurewiczThreeBijective X ↔
      HurewiczThreeSphereGeneration X ∧ HurewiczThreeSphereNullhomotopic X := by
  constructor
  · intro h
    exact ⟨hurewiczThreeSphereGeneration_of_hurewiczThreeBijective h x₀ hπ₀,
      hurewiczThreeSphereNullhomotopic_of_hurewiczThreeBijective h x₀ hπ₀⟩
  · rintro ⟨hg, hk⟩
    have hgen : ∀ y : integralSingularHomology 3 X,
        ∃ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X),
          freeSphereHomologyImage 2 (integralLiftedSphereGenerator.{u} 2)
            (ZerothHomotopy.mk f) = y := hg
    have hnull' : ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X),
        freeSphereHomologyImage 2 (integralLiftedSphereGenerator.{u} 2)
          (ZerothHomotopy.mk f) = 0 → f.Nullhomotopic := hk
    have hnull : ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X),
        freeSphereHomologyImage 2 (integralLiftedSphereGenerator.{u} 2)
          (ZerothHomotopy.mk f) = 0 →
        ZerothHomotopy.mk f = ZerothHomotopy.mk (ContinuousMap.const _ x₀) :=
      fun f hf => (zerothHomotopy_mk_eq_const_iff_nullhomotopic 2 x₀ f).mpr (hnull' f hf)
    have hx₀ : Function.Bijective (sphereHurewicz 2 x₀
        (integralLiftedSphereGenerator.{u} 2)) :=
      (bijective_sphereHurewicz_iff_forall_exists_map_eq_and_nullhomotopic_of_additive 2 x₀
        (integralLiftedSphereGenerator.{u} 2)
        (hmul x₀ hπ₀ (integralLiftedSphereGenerator.{u} 2)
          (integralLiftedSphereGenerator_isGenerator 2))).mpr ⟨hgen, hnull⟩
    intro x hπ
    exact (bijective_sphereHurewicz_iff_of_path 2
      (PathConnectedSpace.somePath x₀ x) (integralLiftedSphereGenerator.{u} 2)).mp hx₀

theorem hurewiczTwoBijective_punit : HurewiczTwoBijective PUnit.{u + 1} :=
  fun x => (sphereHurewiczTwoCanonical_punit x).1

theorem hurewiczThreeBijective_punit : HurewiczThreeBijective PUnit.{u + 1} :=
  fun x hπ => (sphereHurewiczThreeCanonical_punit x hπ).1

theorem hurewiczTwoMultiplicative_punit : HurewiczTwoMultiplicative PUnit.{u + 1} :=
  fun x c hc => (IsSphereHurewiczIsomorphism.of_isSphereHomologyGenerator 1 (c := c) x hc
    (sphereHurewiczTwoCanonical_punit x)).2

theorem hurewiczThreeMultiplicative_punit : HurewiczThreeMultiplicative PUnit.{u + 1} :=
  fun x hπ c hc => (IsSphereHurewiczIsomorphism.of_isSphereHomologyGenerator 2 (c := c) x hc
    (sphereHurewiczThreeCanonical_punit x hπ)).2

theorem hurewiczTwoBijective_of_subsingleton
    (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin 2) X x))
    (hH : Subsingleton (integralSingularHomology 2 X)) : HurewiczTwoBijective X := by
  refine fun x => ?_
  have hinst := hπ x
  have hinst' := hH
  exact (IsSphereHurewiczIsomorphism.of_subsingleton 1 x
    (integralLiftedSphereGenerator.{u} 1)).1

theorem hurewiczTwoMultiplicative_of_subsingleton
    (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin 2) X x))
    (hH : Subsingleton (integralSingularHomology 2 X)) : HurewiczTwoMultiplicative X := by
  refine fun x c hc => ?_
  have hinst := hπ x
  have hinst' := hH
  exact (IsSphereHurewiczIsomorphism.of_subsingleton 1 x c).2

theorem not_surjective_sphereHurewicz_zero_twoSphere
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ Function.Surjective (sphereHurewicz 1 x
      (0 : integralSingularHomology 2 (liftedHomotopySphere.{0} 1))) := by
  intro hsurj
  have hzero : sphereHurewicz 1 x
      (0 : integralSingularHomology 2 (liftedHomotopySphere.{0} 1)) = 0 :=
    funext fun a => sphereHurewicz_zero 1 x a
  have hsub : Subsingleton
      (integralSingularHomology 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    ⟨fun a b => by
      obtain ⟨p, hp⟩ := hsurj a
      obtain ⟨q, hq⟩ := hsurj b
      rw [← hp, ← hq, hzero]
      rfl⟩
  exact not_subsingleton_integralSingularHomology_two_twoSphere hsub

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/HurewiczBijectionFrontier.lean ======
