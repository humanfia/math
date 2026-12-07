-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/TriangleLocalDegree.lean, DifferentialGeometry/Topology/Homology/SquareSphereGenerator.lean, DifferentialGeometry/Topology/Homology/HurewiczTwoAdditivity.lean, DifferentialGeometry/Topology/Homology/ConeSpherePairing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homology.ContractibleCoverChainEvaluation
import Submission.DG.Topology.Homology.TriangleBoundaryDegree
import Submission.DG.Topology.Homology.SquareBoundaryDegree
import Submission.DG.Topology.Homology.CubeSphereLocalHomology
import Submission.DG.Topology.Homology.LiftedSquareBoundaryDegree
import Submission.DG.Topology.Homology.TwoCycleRealization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/TriangleLocalDegree.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial Topology

namespace DifferentialGeometry.Topology.SimplexDegree

universe u

private theorem standardTriangleBoundaryChain_inclusion_hom :
    integralChainHom 1 standardTriangleBoundaryChain.{u} ≫
      (integralSingularChainMap (singularSubspaceInclusion puncturedPlane.{u})).f 1 =
        integralChainHom 2 standardTriangleChain.{u} ≫
          (integralSingularChains (liftedSphereSpace.{u} 0)).d 2 1 := by
  rw [integralChainHom_comp_map, standardTriangleBoundaryChain_inclusion, integralChainHom_d]

def standardTriangleRelativeChain :
    integralSingularCoefficients ⟶ (integralRelativeChains puncturedPlane.{u}).X 2 :=
  integralChainHom 2 standardTriangleChain ≫ (integralRelativeProjection puncturedPlane).f 2

theorem standardTriangleRelativeChain_boundary :
    standardTriangleRelativeChain.{u} ≫ (integralRelativeChains puncturedPlane).d 2 1 = 0 :=
  integralRelativeChain_projection_boundary 0 puncturedPlane
    (integralChainHom 2 standardTriangleChain) (integralChainHom 1 standardTriangleBoundaryChain)
    standardTriangleBoundaryChain_inclusion_hom

def standardTriangleLocalClass : integralLocalHomology 2 (0 : liftedSphereSpace.{u} 0) :=
  integralRelativeClassOf 1 puncturedPlane standardTriangleRelativeChain
    standardTriangleRelativeChain_boundary

theorem integralRelativeConnecting_standardTriangleLocalClass :
    integralRelativeConnecting 1 puncturedPlane standardTriangleLocalClass.{u} =
      standardTriangleBoundaryClass :=
  integralRelativeConnecting_liftCycles_apply 0 puncturedPlane
    (integralChainHom 2 standardTriangleChain) standardTriangleRelativeChain_boundary
    (integralChainHom 1 standardTriangleBoundaryChain)
    (by rw [integralChainHom_d 0 standardTriangleBoundaryChain,
      standardTriangleBoundaryChain_boundary, integralChainHom_zero])
    standardTriangleBoundaryChain_inclusion_hom

def standardTriangleLocalDegree :
    integralLocalHomology 2 (0 : liftedSphereSpace.{u} 0) →ₗ[ℤ] ℤ :=
  puncturedPlaneDiagonalDegree.comp (integralRelativeConnecting 1 puncturedPlane)

theorem standardTriangleLocalDegree_standardTriangleLocalClass :
    standardTriangleLocalDegree standardTriangleLocalClass.{u} = 1 := by
  rw [standardTriangleLocalDegree, LinearMap.comp_apply,
    integralRelativeConnecting_standardTriangleLocalClass,
    puncturedPlaneDiagonalDegree_standardTriangleBoundaryClass]

end DifferentialGeometry.Topology.SimplexDegree
end
end
-- ====== end DifferentialGeometry/Topology/Homology/TriangleLocalDegree.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/SquareSphereGenerator.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial Topology

universe u

namespace DifferentialGeometry.Topology

private def squareTriangleCenter : liftedSquare.{u} :=
  ULift.up ![⟨2 / 3, by norm_num⟩, ⟨1 / 3, by norm_num⟩]

private def squareTriangleCoordinate : C(liftedSquare.{u}, liftedSphereSpace.{u} 0) where
  toFun t := ULift.up (WithLp.toLp 2
    ![1 - (t.down 0 : ℝ) - (t.down 1 : ℝ), (t.down 0 : ℝ) - 2 * (t.down 1 : ℝ)])
  continuous_toFun := by
    apply continuous_uliftUp.comp
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop

private theorem squareTriangleCoordinate_center :
    squareTriangleCoordinate squareTriangleCenter = (0 : liftedSphereSpace.{u} 0) := by
  apply ULift.ext
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [squareTriangleCoordinate, squareTriangleCenter]

private theorem squareTriangleCoordinate_eq_zero_iff (t : liftedSquare.{u}) :
    squareTriangleCoordinate t = 0 ↔ t = squareTriangleCenter := by
  constructor
  · intro h
    have h0 := congrArg (fun z : liftedSphereSpace.{u} 0 => z.down 0) h
    have h1 := congrArg (fun z : liftedSphereSpace.{u} 0 => z.down 1) h
    change 1 - (t.down 0 : ℝ) - (t.down 1 : ℝ) = 0 at h0
    change (t.down 0 : ℝ) - 2 * (t.down 1 : ℝ) = 0 at h1
    apply ULift.ext
    funext i
    apply Subtype.ext
    fin_cases i <;> dsimp [squareTriangleCenter] <;> linarith
  · rintro rfl
    exact squareTriangleCoordinate_center

private theorem squareTriangleCoordinate_mapsTo :
    MapsTo squareTriangleCoordinate ({squareTriangleCenter}ᶜ : Set (liftedSquare.{u}))
      ({0}ᶜ : Set (liftedSphereSpace.{u} 0)) := by
  intro t ht h
  exact ht ((squareTriangleCoordinate_eq_zero_iff t).mp h)

private theorem squareTriangleCenter_not_mem_boundary :
    squareTriangleCenter ∉ liftedSquareBoundary.{u} := by
  rintro ⟨i, hi⟩
  rcases hi with hi | hi <;>
    have h := congrArg (fun a : unitInterval => (a : ℝ)) hi <;>
    fin_cases i <;> norm_num [squareTriangleCenter] at h

private theorem squareTriangleCenter_mem_cubeInterior :
    squareTriangleCenter.{u}.down ∈ cubeInterior (Fin 2) := by
  rw [cubeInterior_eq_compl_boundary]
  exact squareTriangleCenter_not_mem_boundary.{u}



private theorem squareTriangleCoordinate_lower :
    (squareTriangleCoordinate.{u}.comp liftedSquareUp).comp
      (squareAffineMap 2 ![squareOrigin, squareEast, squareNorthEast]) =
        SimplexDegree.standardTriangleSimplex.comp
          ⟨Convexity.StdSimplex.coordinateEquiv ℝ _,
            (Convexity.StdSimplex.coordinateHomeomorph ℝ _).continuous⟩ := by
  apply ContinuousMap.ext
  intro t
  apply ULift.ext
  apply PiLp.ext
  intro i
  have hs := t.total_of_fintype
  rw [Fin.sum_univ_three] at hs
  fin_cases i <;>
    simp [squareTriangleCoordinate, liftedSquareUp, squareAffineMap_apply_coe,
      SimplexDegree.standardTriangleSimplex, Convexity.StdSimplex.coordinateHomeomorph,
      Convexity.StdSimplex.coordinateEquiv, affineSimplexMap, SimplexDegree.standardTriangleVertex,
      squareOrigin, squareEast, squareNorthEast, squarePoint, Fin.sum_univ_three] <;>
    linarith

private theorem squareTriangleCoordinate_upper_ne_zero (t : Convexity.StdSimplex ℝ (Fin 3)) :
    (squareTriangleCoordinate.{u}.comp liftedSquareUp)
      (squareAffineMap 2 ![squareOrigin, squareNorth, squareNorthEast] t) ≠ 0 := by
  intro h
  have ht := (squareTriangleCoordinate_eq_zero_iff _).mp h
  have h0 := congrArg (fun z : liftedSquare.{u} => (z.down 0 : ℝ)) ht
  have h1 := congrArg (fun z : liftedSquare.{u} => (z.down 1 : ℝ)) ht
  simp [liftedSquareUp, squareAffineMap_apply_coe, squareTriangleCenter,
    squareOrigin, squareNorth, squareNorthEast, squarePoint, Fin.sum_univ_three] at h0 h1
  linarith [t.weights_nonneg 1]

private theorem squareTriangleCoordinate_lower_chain :
    singularChainImageGen 2 (squareTriangleCoordinate.{u}.comp liftedSquareUp)
      (squareTriangleChain squareOrigin squareEast squareNorthEast) =
        SimplexDegree.standardTriangleChain := by
  rw [squareTriangleChain, singularChainImageGen_simplex]
  change integralSimplexChain 2 _ = integralSimplexChain 2 _
  congr 1
  apply (integralSingularSimplexEquiv 2 _).injective
  rw [singularSimplexImageGen_apply_val, squareAffineSimplex_coe]
  exact squareTriangleCoordinate_lower

private theorem squareTriangleCoordinate_upper_mem :
    singularChainImageGen 2 (squareTriangleCoordinate.{u}.comp liftedSquareUp)
      (squareTriangleChain squareOrigin squareNorth squareNorthEast) ∈
        integralSingularChainsIn 2 ({0}ᶜ : Set (liftedSphereSpace.{u} 0)) := by
  rw [squareTriangleChain, singularChainImageGen_simplex]
  apply Submodule.subset_span
  refine ⟨_, ?_, rfl⟩
  rintro _ ⟨t, rfl⟩
  rw [singularSimplexImageGen_apply_val, squareAffineSimplex_coe]
  exact squareTriangleCoordinate_upper_ne_zero t

private theorem integralRelativeProjection_eq_zero_of_mem {X : Type u} [TopologicalSpace X]
    (n : ℕ) (A : Set X) (c : (integralSingularChains X).X n)
    (hc : c ∈ integralSingularChainsIn n A) : (integralRelativeProjection A).f n c = 0 := by
  rw [integralSingularChainsIn_eq_range] at hc
  obtain ⟨z, hz⟩ := hc
  rw [← hz]
  have h := congrArg (fun f : integralSingularChains A ⟶ integralRelativeChains A => f.f n)
    (integralRelativeProjection_condition A)
  exact congrArg (fun f => f z) h

private theorem squareTriangleCoordinate_fundamentalChain_relative :
    (integralRelativeProjection ({0}ᶜ : Set (liftedSphereSpace.{u} 0))).f 2
      ((integralSingularChainMap squareTriangleCoordinate).f 2 liftedSquareFundamentalChain) =
    (integralRelativeProjection ({0}ᶜ : Set (liftedSphereSpace.{u} 0))).f 2
      SimplexDegree.standardTriangleChain := by
  rw [integralSingularChainMap_apply_eq_singularChainImageGen, liftedSquareFundamentalChain]
  change (integralRelativeProjection ({0}ᶜ : Set (liftedSphereSpace.{u} 0))).f 2
    (((singularChainImageGen 2 squareTriangleCoordinate).comp
      (singularChainImageGen 2 liftedSquareUp)) squareFundamentalChain) = _
  rw [← singularChainImageGen_comp, squareFundamentalChain, map_sub, map_sub,
    squareTriangleCoordinate_lower_chain,
    integralRelativeProjection_eq_zero_of_mem 2 _ _ squareTriangleCoordinate_upper_mem, sub_zero]



private theorem integralCoefficients_hom_ext {M : ModuleCat.{u} ℤ}
    {f g : integralSingularCoefficients ⟶ M}
    (h : f (ULift.up (1 : ℤ)) = g (ULift.up (1 : ℤ))) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨k⟩
  have hk : (ULift.up k : ULift.{u} ℤ) = k • (ULift.up (1 : ℤ) : ULift.{u} ℤ) := by
    ext
    simp
  rw [hk, map_zsmul, map_zsmul, h]

private theorem squareBoundary_avoids_triangleCenter :
    liftedSquareBoundary.{u} ⊆ ({squareTriangleCenter}ᶜ : Set liftedSquare) := by
  intro x hx h
  exact squareTriangleCenter_not_mem_boundary (h ▸ hx)

private theorem liftedSquareFundamentalChain_boundary_mem_triangleCenter_compl :
    (integralSingularChains liftedSquare).d 2 1 liftedSquareFundamentalChain ∈
      integralSingularChainsIn 1 ({squareTriangleCenter}ᶜ : Set (liftedSquare.{u})) := by
  apply integralSingularChainsIn_mono 1 squareBoundary_avoids_triangleCenter
  rw [integralSingularChainsIn_eq_range]
  exact ⟨liftedSquareBoundaryLoopChain, liftedSquareBoundaryLoopChain_inclusion⟩

private def squareTriangleLocalChain :
    integralSingularCoefficients ⟶
      (integralRelativeChains ({squareTriangleCenter}ᶜ : Set (liftedSquare.{u}))).X 2 :=
  integralChainHom 2 liftedSquareFundamentalChain ≫
    (integralRelativeProjection ({squareTriangleCenter}ᶜ : Set liftedSquare)).f 2

private theorem squareTriangleLocalChain_boundary :
    squareTriangleLocalChain ≫
      (integralRelativeChains ({squareTriangleCenter}ᶜ : Set (liftedSquare.{u}))).d 2 1 = 0 := by
  rw [squareTriangleLocalChain, Category.assoc, HomologicalComplex.Hom.comm,
    ← Category.assoc, integralChainHom_d]
  apply integralCoefficients_hom_ext
  rw [ModuleCat.comp_apply, SimplexDegree.integralChainHom_apply_one,
    integralRelativeProjection_eq_zero_of_mem 1 _ _
      liftedSquareFundamentalChain_boundary_mem_triangleCenter_compl]
  rfl

private def squareTriangleLocalClass : integralLocalHomology 2 squareTriangleCenter.{u} :=
  integralRelativeClassOf 1 ({squareTriangleCenter}ᶜ : Set liftedSquare)
    squareTriangleLocalChain squareTriangleLocalChain_boundary

private theorem squareTriangleCoordinate_localChain :
    squareTriangleLocalChain ≫
      (integralRelativeChainMap squareTriangleCoordinate squareTriangleCoordinate_mapsTo).f 2 =
        SimplexDegree.standardTriangleRelativeChain.{u} := by
  rw [squareTriangleLocalChain, Category.assoc, integralRelativeProjection_chainMap_component,
    ← Category.assoc, integralChainHom_comp_map, SimplexDegree.standardTriangleRelativeChain]
  apply integralCoefficients_hom_ext
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
    SimplexDegree.integralChainHom_apply_one, SimplexDegree.integralChainHom_apply_one]
  exact squareTriangleCoordinate_fundamentalChain_relative

private theorem squareTriangleCoordinate_localClass :
    integralRelativeHomologyMap 2 squareTriangleCoordinate squareTriangleCoordinate_mapsTo
      squareTriangleLocalClass = SimplexDegree.standardTriangleLocalClass.{u} := by
  refine (integralRelativeHomologyMap_liftCycles_apply 1 squareTriangleCoordinate
    squareTriangleCoordinate_mapsTo squareTriangleLocalChain squareTriangleLocalChain_boundary
    (by rw [squareTriangleCoordinate_localChain]; exact
      SimplexDegree.standardTriangleRelativeChain_boundary)).trans ?_
  exact integralRelativeClassOf_congr 1 _ squareTriangleCoordinate_localChain



private theorem squareTriangleCollapse_mapsTo :
    MapsTo liftedSquareCollapse ({squareTriangleCenter}ᶜ : Set (liftedSquare.{u}))
      ({liftedSquareCollapse squareTriangleCenter}ᶜ : Set (liftedHomotopySphere.{u} 1)) := by
  intro t ht h
  exact ht (liftedCubeSphereProjection_eq_of_mem 1 squareTriangleCenter_mem_cubeInterior.{u} h)

private theorem squareTriangleCollapse_localChain :
    squareTriangleLocalChain ≫
      (integralRelativeChainMap liftedSquareCollapse squareTriangleCollapse_mapsTo).f 2 =
        integralChainHom 2 squareSphereFundamentalChain ≫
          (integralRelativeProjection
            ({liftedSquareCollapse squareTriangleCenter}ᶜ : Set (liftedHomotopySphere.{u} 1))).f 2 := by
  rw [squareTriangleLocalChain, Category.assoc, integralRelativeProjection_chainMap_component,
    ← Category.assoc, integralChainHom_comp_map, liftedSquareCollapse_fundamentalChain]

private theorem squareTriangleCollapse_localClass :
    integralRelativeHomologyMap 2 liftedSquareCollapse squareTriangleCollapse_mapsTo
      squareTriangleLocalClass =
        integralAbsoluteToRelative 2
          ({liftedSquareCollapse squareTriangleCenter}ᶜ : Set (liftedHomotopySphere.{u} 1))
          squareSphereFundamentalClass := by
  have hz : (integralChainHom 2 squareSphereFundamentalChain ≫
      (integralRelativeProjection
        ({liftedSquareCollapse squareTriangleCenter}ᶜ : Set (liftedHomotopySphere.{u} 1))).f 2) ≫
      (integralRelativeChains
        ({liftedSquareCollapse squareTriangleCenter}ᶜ : Set (liftedHomotopySphere.{u} 1))).d 2 1 = 0 := by
    rw [← squareTriangleCollapse_localChain, Category.assoc, HomologicalComplex.Hom.comm,
      ← Category.assoc, squareTriangleLocalChain_boundary, Limits.zero_comp]
  refine (integralRelativeHomologyMap_liftCycles_apply 1 liftedSquareCollapse
    squareTriangleCollapse_mapsTo squareTriangleLocalChain squareTriangleLocalChain_boundary
    (by rw [squareTriangleCollapse_localChain]; exact hz)).trans ?_
  refine (integralRelativeClassOf_congr 1 _ (hz := by rw [squareTriangleCollapse_localChain]; exact hz)
    (hz' := hz) squareTriangleCollapse_localChain).trans ?_
  exact (integralAbsoluteToRelative_homologyClass 1 _ squareSphereFundamentalChain
    squareSphereFundamentalChain_boundary hz).symm

def squareSphereLocalDegree : integralSingularHomology 2 (liftedHomotopySphere.{u} 1) →ₗ[ℤ] ℤ :=
  SimplexDegree.standardTriangleLocalDegree.comp
    ((integralRelativeHomologyMap 2 squareTriangleCoordinate squareTriangleCoordinate_mapsTo).comp
      ((LinearEquiv.ofBijective
        (integralRelativeHomologyMap 2 liftedSquareCollapse squareTriangleCollapse_mapsTo)
        (integralRelativeHomologyMap_liftedCubeSphereProjection_bijective 1 2 squareTriangleCenter
          squareTriangleCenter_mem_cubeInterior.{u})).symm.toLinearMap.comp
        (integralAbsoluteToRelative 2
          ({liftedSquareCollapse squareTriangleCenter}ᶜ : Set (liftedHomotopySphere.{u} 1)))))

theorem squareSphereLocalDegree_squareSphereFundamentalClass :
    squareSphereLocalDegree squareSphereFundamentalClass.{u} = 1 := by
  let e := LinearEquiv.ofBijective
    (integralRelativeHomologyMap 2 liftedSquareCollapse squareTriangleCollapse_mapsTo)
    (integralRelativeHomologyMap_liftedCubeSphereProjection_bijective 1 2 squareTriangleCenter
      squareTriangleCenter_mem_cubeInterior.{u})
  have he : e squareTriangleLocalClass =
      integralAbsoluteToRelative 2
        ({liftedSquareCollapse squareTriangleCenter}ᶜ : Set (liftedHomotopySphere.{u} 1))
        squareSphereFundamentalClass := squareTriangleCollapse_localClass
  unfold squareSphereLocalDegree
  simp only [LinearMap.comp_apply]
  change SimplexDegree.standardTriangleLocalDegree
    (integralRelativeHomologyMap 2 squareTriangleCoordinate squareTriangleCoordinate_mapsTo
      (e.symm (integralAbsoluteToRelative 2
        ({liftedSquareCollapse squareTriangleCenter}ᶜ : Set (liftedHomotopySphere.{u} 1))
        squareSphereFundamentalClass))) = 1
  rw [← he, e.symm_apply_apply]
  rw [squareTriangleCoordinate_localClass,
    SimplexDegree.standardTriangleLocalDegree_standardTriangleLocalClass]

theorem isSphereHomologyGenerator_squareSphereFundamentalClass :
    IsSphereHomologyGenerator 1 squareSphereFundamentalClass.{u} :=
  (isSphereHomologyGenerator_iff_exists_functional 1 _).mpr
    ⟨squareSphereLocalDegree, squareSphereLocalDegree_squareSphereFundamentalClass⟩


end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/SquareSphereGenerator.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/HurewiczTwoAdditivity.lean ======
section


noncomputable section

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

theorem sphereHurewicz_two_mul (x : X)
    (c : integralSingularHomology 2 (liftedHomotopySphere.{u} 1))
    (a b : HomotopyGroup (Fin 2) X x) :
    sphereHurewicz 1 x c (a * b) = sphereHurewicz 1 x c a + sphereHurewicz 1 x c b := by
  obtain ⟨k, rfl⟩ :=
    (isSphereHomologyGenerator_iff_forall_exists_zsmul 1 squareSphereFundamentalClass).mp
      isSphereHomologyGenerator_squareSphereFundamentalClass c
  rw [sphereHurewicz_zsmul, sphereHurewicz_zsmul, sphereHurewicz_zsmul,
    hurewicz_two_mul_squareSphereFundamentalClass, zsmul_add]

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/HurewiczTwoAdditivity.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/ConeSpherePairing.lean ======
section


noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap
open scoped Simplicial

namespace DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

def integralSingularConeSphereClass (x : X) (σ : integralSingularSimplex 2 X) :
    HomotopyGroup (Fin 2) X x :=
  (homotopyGroupFreeSphereEquiv 1 x).symm
    (ZerothHomotopy.mk (integralSingularConeSphereMap x σ))

def integralSingularConeSpherePairing (x : X) :
    (integralSingularChains X).X 2 →ₗ[ℤ] Additive (HomotopyGroup (Fin 2) X x) :=
  (integralSingularChainBasis 2 X).constr ℕ
    (fun σ => Additive.ofMul (integralSingularConeSphereClass x σ))

theorem integralSingularConeSpherePairing_simplex (x : X) (σ : integralSingularSimplex 2 X) :
    integralSingularConeSpherePairing x (integralSimplexChain 2 σ) =
      Additive.ofMul (integralSingularConeSphereClass x σ) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 2 X).constr_basis ℕ _ σ

variable (x : X)
    (hfaces : ∀ τ : integralSingularSimplex 3 X,
      integralSingularConeSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
        integralSingularConeSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) =
      integralSingularConeSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) *
        integralSingularConeSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 τ))

include hfaces

theorem integralSingularConeSpherePairing_boundary (b : (integralSingularChains X).X 3) :
    integralSingularConeSpherePairing x ((integralSingularChains X).d 3 2 b) = 0 := by
  have heq : (integralSingularConeSpherePairing x).comp
      ((integralSingularChains X).d 3 2).hom = 0 := by
    apply (integralSingularChainBasis 3 X).ext
    intro τ
    simp only [LinearMap.comp_apply, integralSingularChainBasis_apply, LinearMap.zero_apply]
    rw [integralSimplexChain_boundary, map_sum]
    simp only [map_zsmul, integralSingularConeSpherePairing_simplex]
    rw [Fin.sum_univ_four]
    norm_num
    have h := congrArg Additive.ofMul (hfaces τ)
    change Additive.ofMul (integralSingularConeSphereClass x
        ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ)) +
      Additive.ofMul (integralSingularConeSphereClass x
        ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ)) =
      Additive.ofMul (integralSingularConeSphereClass x
        ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ)) +
      Additive.ofMul (integralSingularConeSphereClass x
        ((TopCat.toSSet.obj (TopCat.of X)).δ 3 τ)) at h
    have hz := sub_eq_zero.mpr h
    convert hz using 1
    abel
  exact LinearMap.congr_fun heq b

private theorem integralSingularConeSpherePairing_range_le_ker :
    LinearMap.range (integralSingularBoundaryToCycles 1 X) ≤
      ((integralSingularConeSpherePairing x).comp
        (Submodule.subtype (integralSingularCycles 1 X))).ker := by
  rw [LinearMap.range_le_ker_iff]
  apply LinearMap.ext
  intro b
  rw [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    integralSingularBoundaryToCycles_coe, integralSingularConeSpherePairing_boundary x hfaces]

def integralSingularConeSphereHomologyPairing :
    integralSingularHomology 2 X →+ Additive (HomotopyGroup (Fin 2) X x) :=
  AddMonoidHom.mk' (fun y =>
    (Submodule.liftQ (LinearMap.range (integralSingularBoundaryToCycles 1 X))
      ((integralSingularConeSpherePairing x).comp (integralSingularCycles 1 X).subtype)
      (integralSingularConeSpherePairing_range_le_ker x hfaces))
        ((integralSingularHomologyCycleEquiv 1 X) y)) (by
          intro y₁ y₂
          rw [map_add, map_add])

theorem integralSingularConeSphereHomologyPairing_cycle (z : integralSingularCycles 1 X) :
    integralSingularConeSphereHomologyPairing x hfaces (integralSingularCycleClass 1 X z) =
      integralSingularConeSpherePairing x z.val := by
  change (Submodule.liftQ (LinearMap.range (integralSingularBoundaryToCycles 1 X))
      ((integralSingularConeSpherePairing x).comp (integralSingularCycles 1 X).subtype)
      (integralSingularConeSpherePairing_range_le_ker x hfaces))
      ((integralSingularHomologyCycleEquiv 1 X) (integralSingularCycleClass 1 X z)) = _
  rw [integralSingularCycleClass, AddEquiv.apply_symm_apply, Submodule.liftQ_apply,
    LinearMap.comp_apply, Submodule.subtype_apply]

omit hfaces in
theorem sphereHurewicz_integralSingularConeSphereClass (σ : integralSingularSimplex 2 X) :
    sphereHurewicz 1 x (simplexBoundarySphereClass.{u} 1)
      (integralSingularConeSphereClass x σ) =
        integralSingularCycleClass 1 X
          (integralSingularTwoCycleProjection x (integralSimplexChain 2 σ)) := by
  change freeSphereHomologyImage 1 (simplexBoundarySphereClass.{u} 1)
    ((homotopyGroupFreeSphereEquiv 1 x) ((homotopyGroupFreeSphereEquiv 1 x).symm
      (ZerothHomotopy.mk (integralSingularConeSphereMap x σ)))) = _
  rw [Equiv.apply_symm_apply, integralSingularConeSphereMap_simplexBoundarySphereClass]

omit hfaces in
private def sphereHurewiczTwoLinearMap
    (c : integralSingularHomology 2 (liftedHomotopySphere.{u} 1)) :
    Additive (HomotopyGroup (Fin 2) X x) →ₗ[ℤ] integralSingularHomology 2 X where
  toFun a := sphereHurewicz 1 x c a.toMul
  map_add' a b := sphereHurewicz_two_mul x c a.toMul b.toMul
  map_smul' k a :=
    map_intCast_smul
      (AddMonoidHom.mk' (fun b : Additive (HomotopyGroup (Fin 2) X x) =>
        sphereHurewicz 1 x c b.toMul)
        (fun b d => sphereHurewicz_two_mul x c b.toMul d.toMul)) ℤ ℤ k a

omit hfaces in
private theorem sphereHurewicz_integralSingularConeSpherePairing
    (b : (integralSingularChains X).X 2) :
    sphereHurewicz 1 x (simplexBoundarySphereClass.{u} 1)
      (integralSingularConeSpherePairing x b).toMul =
        integralSingularCycleClass 1 X (integralSingularTwoCycleProjection x b) := by
  have heq : (sphereHurewiczTwoLinearMap x (simplexBoundarySphereClass.{u} 1)).comp
      (integralSingularConeSpherePairing x) =
        (integralSingularCycleClassLinearMap 1 X).comp
          (integralSingularTwoCycleProjection x) := by
    apply (integralSingularChainBasis 2 X).ext
    intro σ
    simp only [LinearMap.comp_apply, integralSingularChainBasis_apply,
      integralSingularConeSpherePairing_simplex, integralSingularCycleClassLinearMap_apply]
    exact sphereHurewicz_integralSingularConeSphereClass x σ
  exact LinearMap.congr_fun heq b

theorem sphereHurewicz_integralSingularConeSphereHomologyPairing
    (y : integralSingularHomology 2 X) :
    sphereHurewicz 1 x (simplexBoundarySphereClass.{u} 1)
      (integralSingularConeSphereHomologyPairing x hfaces y).toMul = y := by
  obtain ⟨z, rfl⟩ := integralSingularCycleClass_surjective 1 X y
  rw [integralSingularConeSphereHomologyPairing_cycle,
    sphereHurewicz_integralSingularConeSpherePairing, integralSingularTwoCycleProjection_cycle]

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/ConeSpherePairing.lean ======
