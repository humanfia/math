-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/TriangleSphereHurewicz.lean, DifferentialGeometry/Topology/Homology/TriangleSphereHomologyInverse.lean, DifferentialGeometry/Topology/Simplex/BoundarySphereFilling.lean, DifferentialGeometry/Topology/Homology/TriangleConeHomotopy.lean, DifferentialGeometry/Topology/Homology/SphereFaceChains.lean, DifferentialGeometry/Topology/Homology/SphereConeNormalization.lean, DifferentialGeometry/Topology/Homology/TriangleSphereFacePairing.lean, DifferentialGeometry/Topology/Homology/SphereNullity.lean, DifferentialGeometry/Topology/Homology/HurewiczTwo.lean, DifferentialGeometry/Topology/Simplex/TetrahedronGenLoopRepresentation.lean, DifferentialGeometry/Topology/Homology/SimplexSphereChain.lean, DifferentialGeometry/Topology/Homology/TetrahedronSphereChain.lean, DifferentialGeometry/Topology/Homology/HurewiczThree.lean, DifferentialGeometry/Topology/Homology/HurewiczLowDegrees.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homology.SphereHurewiczPrecomposition
import Submission.DG.Topology.Homology.TriangleSphereHomologyPairing
import Submission.DG.Topology.Homology.SimplexBoundarySphereGenerator
import Mathlib.Topology.Homotopy.Contractible
import Submission.DG.Topology.Simplex.Coordinates
import Submission.DG.Topology.Simplex.BoundaryGluing
import Submission.DG.Topology.Simplex.VertexContraction
import Submission.DG.Topology.Homology.ConeEdgeHomotopy
import Submission.DG.Topology.Simplex.HomotopyExtension
import Submission.DG.Topology.Homology.ConeSpherePairing
import Submission.DG.Topology.Homology.ConeSphereHomotopy
import Submission.DG.Topology.Simplex.TetrahedronOneSkeleton
import Submission.DG.Topology.Simplex.TetrahedronFill
import Submission.DG.Topology.Homology.HurewiczNullhomotopyCriterion
import Submission.DG.Topology.Simplex.TetrahedronJoinQuotient
import Submission.DG.Topology.Simplex.TetrahedronSphereCollapse
import Submission.DG.Topology.Homology.SimplexBoundaryChain
import Submission.DG.Topology.Simplex.Sphere
import Submission.DG.Topology.Homology.CycleClassMaps
import Submission.DG.Topology.Simplex.TetrahedronSphere
import Submission.DG.Topology.Homology.SphereHurewicz
import Submission.DG.Topology.Homology.TetrahedronSphereHomologyInverse
import Submission.DG.Topology.Homology.TetrahedronSphereIdentification

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/TriangleSphereHurewicz.lean ======
section


noncomputable section

namespace DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

def triangleSphereFundamentalClass :
    integralSingularHomology 2 (liftedHomotopySphere.{u} 1) :=
  integralSingularHomologyMap 2
    (liftedHomotopySphereMap 1 Simplex.triangleSphereCollapse)
      (simplexBoundarySphereClass.{u} 1)

theorem sphereHurewicz_integralSingularTriangleSphereClass
    (x : X) (σ : integralSingularSimplex 2 X) :
    sphereHurewicz 1 x triangleSphereFundamentalClass
      (integralSingularTriangleSphereClass x σ) =
        integralSingularCycleClass 1 X
          (integralSingularTwoCycleProjection x (integralSimplexChain 2 σ)) := by
  rw [triangleSphereFundamentalClass, sphereHurewicz_precompose,
    homotopyGroupSpherePrecompose_integralSingularTriangleSphereClass,
    sphereHurewicz_integralSingularConeSphereClass]

theorem isSphereHomologyGenerator_triangleSphereFundamentalClass :
    IsSphereHomologyGenerator 1 triangleSphereFundamentalClass.{u} := by
  obtain ⟨e, he⟩ := Simplex.triangleSphereCollapse_homotopyEquiv
  have h := isSphereHomologyGenerator_liftedHomotopySphereMap 1 e
    isSphereHomologyGenerator_simplexBoundarySphereClass
  simpa only [he, triangleSphereFundamentalClass] using h

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/TriangleSphereHurewicz.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/TriangleSphereHomologyInverse.lean ======
section


noncomputable section

namespace DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X)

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

private theorem sphereHurewicz_integralSingularTriangleSpherePairing
    (b : (integralSingularChains X).X 2) :
    sphereHurewicz 1 x triangleSphereFundamentalClass
      (integralSingularTriangleSpherePairing x b).toMul =
        integralSingularCycleClass 1 X (integralSingularTwoCycleProjection x b) := by
  have heq : (sphereHurewiczTwoLinearMap x triangleSphereFundamentalClass).comp
      (integralSingularTriangleSpherePairing x) =
        (integralSingularCycleClassLinearMap 1 X).comp
          (integralSingularTwoCycleProjection x) := by
    apply (integralSingularChainBasis 2 X).ext
    intro σ
    simp only [LinearMap.comp_apply, integralSingularChainBasis_apply,
      integralSingularTriangleSpherePairing_simplex, integralSingularCycleClassLinearMap_apply]
    exact sphereHurewicz_integralSingularTriangleSphereClass x σ
  exact LinearMap.congr_fun heq b

theorem sphereHurewicz_integralSingularTriangleSphereHomologyPairing
    (y : integralSingularHomology 2 X) :
    sphereHurewicz 1 x triangleSphereFundamentalClass
      (integralSingularTriangleSphereHomologyPairing x y).toMul = y := by
  obtain ⟨z, rfl⟩ := integralSingularCycleClass_surjective 1 X y
  rw [integralSingularTriangleSphereHomologyPairing_cycle,
    sphereHurewicz_integralSingularTriangleSpherePairing, integralSingularTwoCycleProjection_cycle]


end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/TriangleSphereHomologyInverse.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/BoundarySphereFilling.lean ======
section


noncomputable section

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

variable {X : Type*} [TopologicalSpace X]

theorem boundarySphereDesc_nullhomotopic_of_extension
    (g : Fin 4 → C(coordinateSet ℝ (Fin 3), X))
    (hg : ∀ (i : Fin 4) (j : Fin 3) (p : coordinateSet ℝ (Fin 2)),
      g i (coordinateMap j.succAbove p) =
        g (i.succAbove j) (coordinateMap (j.predAbove i).succAbove p))
    (F : C(coordinateSet ℝ (Fin 4), X))
    (hF : ∀ i p, F (coordinateMap i.succAbove p) = g i p) :
    (boundarySphereDesc g hg).Nullhomotopic := by
  let e := stdSimplexNormedBoundarySphereHomeomorph
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
  let j : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      coordinateSet ℝ (Fin 4)) :=
    ⟨fun z => (e.symm z).val, continuous_subtype_val.comp e.symm.continuous⟩
  have heq : F.comp j = boundarySphereDesc g hg := by
    apply ContinuousMap.ext
    intro z
    obtain ⟨q, rfl⟩ := e.surjective z
    obtain ⟨i, hi⟩ := q.property
    let p := faceDelete i ⟨q.val, hi⟩
    have hq : q = ⟨coordinateMap i.succAbove p, ⟨i, map_succAbove_apply_pivot i p⟩⟩ :=
      Subtype.ext (congrArg Subtype.val (faceInsert_faceDelete i ⟨q.val, hi⟩)).symm
    rw [hq, boundarySphereDesc_face]
    change F ((e.symm (e _)).val) = _
    rw [Homeomorph.symm_apply_apply]
    exact hF i p
  let K : ContinuousMap.Homotopy F (ContinuousMap.const _ (F (coordinateSingle (0 : Fin 4)))) :=
    { toContinuousMap := F.comp (vertexContraction (0 : Fin 4))
      map_zero_left := fun p => congrArg F (vertexContraction_zero (0 : Fin 4) p)
      map_one_left := fun p => congrArg F (vertexContraction_one (0 : Fin 4) p) }
  rw [← heq]
  exact (show F.Nullhomotopic from ⟨_, ⟨K⟩⟩).comp_left j

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/BoundarySphereFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/TriangleConeHomotopy.lean ======
section


noncomputable section

namespace DifferentialGeometry.Topology

open CategoryTheory AlgebraicTopology
open Convexity.StdSimplex (coordinateSet coordinateMap coordinateMap_comp_apply
  coordinateHomeomorph coordinateHomeomorphI coordinateEquiv_map)
open scoped Simplicial

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

theorem exists_triangle_cone_edge_homotopy
    (x : X) (sigma : integralSingularSimplex 2 X) :
    ∃ g : C(coordinateSet ℝ (Fin 3), X),
      (∀ p ∈ Simplex.boundary (Fin 3), g p = x) ∧
      ∃ F : ((integralSingularSimplexEquiv 2 X sigma).comp
          ⟨(coordinateHomeomorph ℝ (Fin 3)).symm,
            (coordinateHomeomorph ℝ (Fin 3)).symm.continuous⟩).Homotopy g,
        ∀ (t : unitInterval) (i : Fin 3) (p : coordinateSet ℝ (Fin 2)),
          F (t, coordinateMap i.succAbove p) =
            integralSingularConeEdgeHomotopy x
              ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma)
              (t, coordinateHomeomorphI p) := by
  let f : C(coordinateSet ℝ (Fin 3), X) :=
    (integralSingularSimplexEquiv 2 X sigma).comp
      ⟨(coordinateHomeomorph ℝ (Fin 3)).symm,
        (coordinateHomeomorph ℝ (Fin 3)).symm.continuous⟩
  let H (i : Fin 3) : C(unitInterval × coordinateSet ℝ (Fin 2), X) :=
    (integralSingularConeEdgeHomotopy x
      ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma)).comp
      ⟨fun z => (z.1, coordinateHomeomorphI z.2),
        continuous_fst.prodMk (coordinateHomeomorphI.continuous.comp continuous_snd)⟩
  have hface (i : Fin 3) (p : coordinateSet ℝ (Fin 2)) :
      integralSingularSimplexEquiv 1 X ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma)
          ((coordinateHomeomorph ℝ (Fin 2)).symm p) =
        f (coordinateMap i.succAbove p) := by
    obtain ⟨p, rfl⟩ := (coordinateHomeomorph ℝ (Fin 2)).surjective p
    change (TopCat.of X).toSSetObjEquiv _ ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma) _ = _
    rw [Homeomorph.symm_apply_apply, TopCat.toSSetObjEquiv_δ_apply]
    change integralSingularSimplexEquiv 2 X sigma _ =
      integralSingularSimplexEquiv 2 X sigma
        ((coordinateHomeomorph ℝ (Fin 3)).symm
          (coordinateMap i.succAbove (Convexity.StdSimplex.coordinateEquiv ℝ (Fin 2) p)))
    rw [← coordinateEquiv_map]
    exact congrArg _ ((coordinateHomeomorph ℝ (Fin 3)).symm_apply_apply _).symm
  have hH (i : Fin 3) (j : Fin 2) (t : unitInterval) (p : coordinateSet ℝ (Fin 1)) :
      H i (t, coordinateMap j.succAbove p) =
        H (i.succAbove j) (t, coordinateMap (j.predAbove i).succAbove p) := by
    change integralSingularConeEdgeHomotopy x
        ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma)
        (t, coordinateHomeomorphI (coordinateMap j.succAbove p)) =
      integralSingularConeEdgeHomotopy x
        ((TopCat.toSSet.obj (TopCat.of X)).δ (i.succAbove j) sigma)
        (t, coordinateHomeomorphI (coordinateMap (j.predAbove i).succAbove p))
    rw [integralSingularConeEdgeHomotopy_boundary x _ _
        ⟨j, Simplex.map_succAbove_apply_pivot j p⟩,
      integralSingularConeEdgeHomotopy_boundary x _ _
        ⟨j.predAbove i, Simplex.map_succAbove_apply_pivot (j.predAbove i) p⟩,
      hface, hface]
    have he : coordinateMap i.succAbove (coordinateMap j.succAbove p) =
        coordinateMap (i.succAbove j).succAbove
          (coordinateMap (j.predAbove i).succAbove p) := by
      rw [coordinateMap_comp_apply, coordinateMap_comp_apply]
      congr 1
      funext k
      exact (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm
    rw [he]
  have h₀ (i : Fin 3) (p : coordinateSet ℝ (Fin 2)) :
      H i (0, p) = f (coordinateMap i.succAbove p) := by
    change integralSingularConeEdgeHomotopy x
      ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma)
      (0, coordinateHomeomorphI p) = _
    rw [integralSingularConeEdgeHomotopy_zero]
    have h := integralPathSimplex_apply
      (integralSimplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma))
        ((coordinateHomeomorph ℝ (Fin 2)).symm p)
    rw [integralPathSimplex_simplexPath] at h
    exact h.symm.trans (hface i p)
  obtain ⟨G, hG₀, hGs⟩ := Simplex.exists_continuous_homotopy_extension_of_faces
    0 f H hH h₀
  let g : C(coordinateSet ℝ (Fin 3), X) := G.comp ⟨fun p => (1, p), continuous_const.prodMk continuous_id⟩
  have hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x := by
    intro p hp
    obtain ⟨i, hi⟩ := hp
    let q := Simplex.faceDelete i ⟨p, hi⟩
    have hq : coordinateMap i.succAbove q = p :=
      congrArg Subtype.val (Simplex.faceInsert_faceDelete i ⟨p, hi⟩)
    change G (1, p) = x
    rw [← hq, hGs]
    exact integralSingularConeEdgeHomotopy_one x _ _
  let F : f.Homotopy g :=
    { toContinuousMap := G
      map_zero_left := hG₀
      map_one_left := fun _ => rfl }
  exact ⟨g, hg, F, fun t i p => hGs i t p⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/TriangleConeHomotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/SphereFaceChains.lean ======
section


noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap
open scoped Simplicial

namespace DifferentialGeometry.Topology

universe u
variable {X : Type u} [TopologicalSpace X]

def integralSingularSphereFace
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)) (i : Fin 4) :
    integralSingularSimplex 2 X :=
  integralSingularSimplexMap 2 (f.comp (liftedHomotopySphereDown 1))
    (integralSingularSimplexMap 2 (simplexBoundarySphereMap 1)
      ((integralSingularSimplexEquiv 2 _).symm (simplexBoundaryFace 1 i)))

theorem integralSingularSphereFace_apply
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)) (i : Fin 4)
    (p : Convexity.StdSimplex ℝ (Fin 3)) :
    integralSingularSimplexEquiv 2 X (integralSingularSphereFace f i) p =
      f (Simplex.stdSimplexNormedBoundarySphereHomeomorph
        (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ⟨Convexity.StdSimplex.coordinateMap i.succAbove
          (Convexity.StdSimplex.coordinateEquiv ℝ _ p),
          ⟨i, Simplex.map_succAbove_apply_pivot i
            (Convexity.StdSimplex.coordinateEquiv ℝ _ p)⟩⟩) := by
  simp only [integralSingularSphereFace, integralSingularSimplexMap_apply,
    Equiv.apply_symm_apply, ContinuousMap.comp_apply]
  rfl

theorem integralSingularChainMap_simplexBoundarySphereChain
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)) :
    (integralSingularChainMap (f.comp (liftedHomotopySphereDown 1))).f 2
      (simplexBoundarySphereChain.{u} 1) =
      ∑ i : Fin 4, (-1 : ℤ) ^ i.val • integralSimplexChain 2 (integralSingularSphereFace f i) := by
  rw [simplexBoundarySphereChain, simplexBoundaryChain, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, map_zsmul, integralSimplexChain_map, integralSimplexChain_map]
  rfl

variable [SimplyConnectedSpace X] (x : X)
    (hfaces : ∀ τ : integralSingularSimplex 3 X,
      integralSingularConeSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
        integralSingularConeSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) =
      integralSingularConeSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) *
        integralSingularConeSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 τ))

include hfaces

theorem integralSingularConeSphereHomologyPairing_freeSphereHomologyImage
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)) :
    integralSingularConeSphereHomologyPairing x hfaces
      (freeSphereHomologyImage 1 (simplexBoundarySphereClass.{u} 1) (ZerothHomotopy.mk f)) =
        ∑ i : Fin 4, (-1 : ℤ) ^ i.val •
          Additive.ofMul (integralSingularConeSphereClass x (integralSingularSphereFace f i)) := by
  rw [freeSphereHomologyImage_mk, simplexBoundarySphereClass, integralSingularCycleClass_map,
    integralSingularConeSphereHomologyPairing_cycle, integralSingularCycleMap_val,
    integralSingularChainMap_simplexBoundarySphereChain, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, integralSingularConeSpherePairing_simplex]

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/SphereFaceChains.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/SphereConeNormalization.lean ======
section


noncomputable section
namespace DifferentialGeometry.Topology
open CategoryTheory AlgebraicTopology
open Convexity.StdSimplex (coordinateSet coordinateMap coordinateHomeomorph
  coordinateEquiv coordinateEquiv_map)
open scoped Simplicial
universe u
variable {X : Type u} [TopologicalSpace X]

private theorem sphereFace_compatible
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X))
    (i : Fin 4) (j : Fin 3) (p : coordinateSet ℝ (Fin 2)) :
    integralSingularSimplexEquiv 2 X (integralSingularSphereFace f i)
        ((coordinateEquiv ℝ (Fin 3)).symm (coordinateMap j.succAbove p)) =
      integralSingularSimplexEquiv 2 X (integralSingularSphereFace f (i.succAbove j))
        ((coordinateEquiv ℝ (Fin 3)).symm
          (coordinateMap (j.predAbove i).succAbove p)) := by
  rw [integralSingularSphereFace_apply, integralSingularSphereFace_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, Simplex.boundary_face_point_eq]

private theorem sphereFace_face_eq
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X))
    (i : Fin 4) (j : Fin 3) :
    (TopCat.toSSet.obj (TopCat.of X)).δ j (integralSingularSphereFace f i) =
      (TopCat.toSSet.obj (TopCat.of X)).δ (j.predAbove i)
        (integralSingularSphereFace f (i.succAbove j)) := by
  apply (integralSingularSimplexEquiv 1 X).injective
  apply ContinuousMap.ext
  intro p
  change (TopCat.of X).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of X)).δ j (integralSingularSphereFace f i)) p =
    (TopCat.of X).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of X)).δ (j.predAbove i)
        (integralSingularSphereFace f (i.succAbove j))) p
  rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply]
  have h := sphereFace_compatible f i j (coordinateEquiv ℝ (Fin 2) p)
  change integralSingularSimplexEquiv 2 X (integralSingularSphereFace f i)
      ((coordinateEquiv ℝ (Fin 3)).symm
        (coordinateMap j.succAbove (coordinateEquiv ℝ (Fin 2) p))) =
    integralSingularSimplexEquiv 2 X (integralSingularSphereFace f (i.succAbove j))
      ((coordinateEquiv ℝ (Fin 3)).symm
        (coordinateMap (j.predAbove i).succAbove (coordinateEquiv ℝ (Fin 2) p))) at h
  rw [← coordinateEquiv_map, Equiv.symm_apply_apply,
    ← coordinateEquiv_map, Equiv.symm_apply_apply] at h
  exact h

private theorem sphereFace_boundarySphereDesc
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)) :
    Simplex.boundarySphereDesc
      (fun i => (integralSingularSimplexEquiv 2 X (integralSingularSphereFace f i)).comp
        ⟨(coordinateHomeomorph ℝ (Fin 3)).symm,
          (coordinateHomeomorph ℝ (Fin 3)).symm.continuous⟩)
      (sphereFace_compatible f) = f := by
  let e := Simplex.stdSimplexNormedBoundarySphereHomeomorph
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hb : Simplex.boundaryDesc
      (fun i => (integralSingularSimplexEquiv 2 X (integralSingularSphereFace f i)).comp
        ⟨(coordinateHomeomorph ℝ (Fin 3)).symm,
          (coordinateHomeomorph ℝ (Fin 3)).symm.continuous⟩)
      (sphereFace_compatible f) = f.comp ⟨e,e.continuous⟩ := by
    symm
    apply Simplex.boundaryDesc_unique
    intro i p
    change f (e ⟨coordinateMap i.succAbove p,
      ⟨i, Simplex.map_succAbove_apply_pivot i p⟩⟩) =
        integralSingularSimplexEquiv 2 X (integralSingularSphereFace f i)
          ((coordinateEquiv ℝ (Fin 3)).symm p)
    rw [integralSingularSphereFace_apply, Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro p
  change Simplex.boundaryDesc
    (fun i => (integralSingularSimplexEquiv 2 X (integralSingularSphereFace f i)).comp
        ⟨(coordinateHomeomorph ℝ (Fin 3)).symm,
          (coordinateHomeomorph ℝ (Fin 3)).symm.continuous⟩)
    (sphereFace_compatible f) (e.symm p) = f p
  rw [hb]
  exact congrArg f (e.apply_symm_apply p)


private theorem terminalSphereFace_compatible
    (g : Fin 4 → C(coordinateSet ℝ (Fin 3), X)) (x : X)
    (hg : ∀ i, ∀ p ∈ Simplex.boundary (Fin 3), g i p = x)
    (i : Fin 4) (j : Fin 3) (p : coordinateSet ℝ (Fin 2)) :
    g i (coordinateMap j.succAbove p) =
      g (i.succAbove j) (coordinateMap (j.predAbove i).succAbove p) :=
  (hg i _ ⟨j, Simplex.map_succAbove_apply_pivot j p⟩).trans
    (hg (i.succAbove j) _
      ⟨j.predAbove i, Simplex.map_succAbove_apply_pivot (j.predAbove i) p⟩).symm

variable [SimplyConnectedSpace X]

theorem exists_sphere_cone_terminal_faces
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)) (x : X) :
    ∃ g : Fin 4 → C(coordinateSet ℝ (Fin 3), X),
      ∃ hg : ∀ i, ∀ p ∈ Simplex.boundary (Fin 3), g i p = x,
        f.Homotopic (Simplex.boundarySphereDesc g (terminalSphereFace_compatible g x hg)) ∧
        ∀ i, (integralSingularConeSphereMap x (integralSingularSphereFace f i)).Homotopic
          (Simplex.triangleSphereMap (g i) x (hg i)) := by
  classical
  have hn (i : Fin 4) := exists_triangle_cone_edge_homotopy x (integralSingularSphereFace f i)
  choose g hg F hF using hn
  refine ⟨g, hg, ?_, ?_⟩
  · have hcomp : ∀ (i : Fin 4) (j : Fin 3) (t : unitInterval)
        (p : coordinateSet ℝ (Fin 2)),
        F i (t, coordinateMap j.succAbove p) =
          F (i.succAbove j) (t, coordinateMap (j.predAbove i).succAbove p) := by
      intro i j t p
      rw [hF, hF, sphereFace_face_eq f i j]
    let B := Simplex.boundaryHomotopy (sphereFace_compatible f)
      (terminalSphereFace_compatible g x hg) F hcomp
    have H : (Simplex.boundarySphereDesc
        (fun i => (integralSingularSimplexEquiv 2 X (integralSingularSphereFace f i)).comp
        ⟨(coordinateHomeomorph ℝ (Fin 3)).symm,
          (coordinateHomeomorph ℝ (Fin 3)).symm.continuous⟩)
        (sphereFace_compatible f)).Homotopic
          (Simplex.boundarySphereDesc g (terminalSphereFace_compatible g x hg)) :=
      ⟨B.comp (ContinuousMap.Homotopy.refl
        ⟨(Simplex.stdSimplexNormedBoundarySphereHomeomorph
          (EuclideanSpace.equiv (Fin 3) ℝ).symm).symm,
          (Simplex.stdSimplexNormedBoundarySphereHomeomorph
            (EuclideanSpace.equiv (Fin 3) ℝ).symm).symm.continuous⟩)⟩
    rw [sphereFace_boundarySphereDesc] at H
    exact H
  · intro i
    exact integralSingularConeSphereMap_homotopic_triangleSphereMap
      x (integralSingularSphereFace f i) (g i) (hg i) (F i) (hF i)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/SphereConeNormalization.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/TriangleSphereFacePairing.lean ======
section


noncomputable section

open ContinuousMap

namespace DifferentialGeometry.Topology

universe u
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

theorem integralSingularTriangleSphereHomologyPairing_freeSphereHomologyImage
    (x : X) (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)) :
    integralSingularTriangleSphereHomologyPairing x
      (freeSphereHomologyImage 1 (simplexBoundarySphereClass.{u} 1) (ZerothHomotopy.mk f)) =
        ∑ i : Fin 4, (-1 : ℤ) ^ i.val •
          Additive.ofMul (integralSingularTriangleSphereClass x (integralSingularSphereFace f i)) := by
  rw [freeSphereHomologyImage_mk, simplexBoundarySphereClass, integralSingularCycleClass_map,
    integralSingularTriangleSphereHomologyPairing_cycle, integralSingularCycleMap_val,
    integralSingularChainMap_simplexBoundarySphereChain, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, integralSingularTriangleSpherePairing_simplex]

theorem integralSingularTriangleSphereHomologyPairing_sphereHurewicz_mk
    (x : X) (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)) :
    integralSingularTriangleSphereHomologyPairing x
      (sphereHurewicz 1 x triangleSphereFundamentalClass
        ((homotopyGroupFreeSphereEquiv 1 x).symm (ZerothHomotopy.mk f))) =
      ∑ i : Fin 4, (-1 : ℤ) ^ i.val • Additive.ofMul
        (integralSingularTriangleSphereClass x
          (integralSingularSphereFace (f.comp Simplex.triangleSphereCollapse) i)) := by
  rw [triangleSphereFundamentalClass, sphereHurewicz_precompose]
  change integralSingularTriangleSphereHomologyPairing x
    (freeSphereHomologyImage 1 (simplexBoundarySphereClass.{u} 1)
      ((homotopyGroupFreeSphereEquiv 1 x)
        ((homotopyGroupFreeSphereEquiv 1 x).symm
          (freeSpherePrecompose 1 Simplex.triangleSphereCollapse
            ((homotopyGroupFreeSphereEquiv 1 x)
              ((homotopyGroupFreeSphereEquiv 1 x).symm (ZerothHomotopy.mk f))))))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, freeSpherePrecompose_mk,
    integralSingularTriangleSphereHomologyPairing_freeSphereHomologyImage]

theorem integralSingularTriangleSphereHomologyPairing_terminal_faces
    (x : X) (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X))
    (g : Fin 4 → C(Convexity.StdSimplex.coordinateSet ℝ (Fin 3), X))
    (hg : ∀ i, ∀ p ∈ Simplex.boundary (Fin 3), g i p = x)
    (hcones : ∀ i, (integralSingularConeSphereMap x (integralSingularSphereFace f i)).Homotopic
      (Simplex.triangleSphereMap (g i) x (hg i))) :
    integralSingularTriangleSphereHomologyPairing x
      (freeSphereHomologyImage 1 (simplexBoundarySphereClass.{u} 1) (ZerothHomotopy.mk f)) =
        ∑ i : Fin 4, (-1 : ℤ) ^ i.val •
          (Additive.ofMul ⟦Simplex.triangleGenLoop (g i) x (hg i)⟧ :
            Additive (HomotopyGroup (Fin 2) X x)) := by
  rw [integralSingularTriangleSphereHomologyPairing_freeSphereHomologyImage]
  apply Finset.sum_congr rfl
  intro i _
  rw [integralSingularTriangleSphereClass_eq_triangleGenLoop x _ (g i) (hg i) (hcones i)]

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/TriangleSphereFacePairing.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/SphereNullity.lean ======
section


noncomputable section

namespace DifferentialGeometry.Topology

universe u
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

theorem nullhomotopic_of_freeSphereHomologyImage_simplexBoundary_eq_zero
    (x : X) (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X))
    (hf : freeSphereHomologyImage 1 (simplexBoundarySphereClass.{u} 1)
      (ZerothHomotopy.mk f) = 0) : f.Nullhomotopic := by
  obtain ⟨g, hg, H, hcones⟩ := exists_sphere_cone_terminal_faces f x
  have hs := integralSingularTriangleSphereHomologyPairing_terminal_faces x f g hg hcones
  rw [hf, map_zero] at hs
  let q : Fin 4 → HomotopyGroup (Fin 2) X x :=
    fun i => ⟦Simplex.triangleGenLoop (g i) x (hg i)⟧
  have hq : q 0 * q 2 = q 1 * q 3 := by
    have hsum : (∑ i : Fin 4, (-1 : ℤ) ^ i.val • Additive.ofMul (q i)) = 0 := hs.symm
    rw [Fin.sum_univ_four] at hsum
    norm_num at hsum
    apply Additive.ofMul.injective
    change Additive.ofMul (q 0) + Additive.ofMul (q 2) =
      Additive.ofMul (q 1) + Additive.ofMul (q 3)
    have heq : Additive.ofMul (q 0) - Additive.ofMul (q 1) +
        Additive.ofMul (q 2) - Additive.ofMul (q 3) = 0 := by
      convert hsum using 1
      abel
    have he : (Additive.ofMul (q 0) + Additive.ofMul (q 2)) -
        (Additive.ofMul (q 1) + Additive.ofMul (q 3)) = 0 := by
      calc
        _ = Additive.ofMul (q 0) - Additive.ofMul (q 1) +
            Additive.ofMul (q 2) - Additive.ofMul (q 3) := by abel
        _ = 0 := heq
    exact sub_eq_zero.mp he
  obtain ⟨F, hF⟩ := exists_tetrahedron_extension_of_triangleGenLoop_relation g hg hq
  obtain ⟨y, hy⟩ := Simplex.boundarySphereDesc_nullhomotopic_of_extension g _ F hF
  exact ⟨y, H.trans hy⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/SphereNullity.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/HurewiczTwo.lean ======
section


noncomputable section

namespace DifferentialGeometry.Topology

universe u
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

theorem injective_sphereHurewicz_simplexBoundarySphereClass (x : X) :
    Function.Injective (sphereHurewicz 1 x (simplexBoundarySphereClass.{u} 1)) := by
  apply (injective_sphereHurewicz_iff_forall_eq_one_of_additive 1 x (simplexBoundarySphereClass 1)
    (fun a b => sphereHurewicz_two_mul x (simplexBoundarySphereClass 1) a b)).mpr
  apply (forall_sphereHurewicz_eq_zero_iff_forall_freeSphereHomologyImage_eq_zero 1 x
    (simplexBoundarySphereClass 1)).mpr
  intro f hf
  exact (zerothHomotopy_mk_eq_const_iff_nullhomotopic 1 x f).mpr
    (nullhomotopic_of_freeSphereHomologyImage_simplexBoundary_eq_zero x f hf)

theorem injective_sphereHurewicz_triangleSphereFundamentalClass (x : X) :
    Function.Injective (sphereHurewicz 1 x triangleSphereFundamentalClass) := by
  intro a b hab
  apply (Simplex.homotopyGroupSpherePrecompose_triangleSphereCollapse_bijective x).injective
  apply injective_sphereHurewicz_simplexBoundarySphereClass x
  simpa only [triangleSphereFundamentalClass, sphereHurewicz_precompose] using hab

theorem bijective_sphereHurewicz_triangleSphereFundamentalClass (x : X) :
    Function.Bijective (sphereHurewicz 1 x triangleSphereFundamentalClass) := by
  refine ⟨injective_sphereHurewicz_triangleSphereFundamentalClass x, ?_⟩
  intro y
  exact ⟨(integralSingularTriangleSphereHomologyPairing x y).toMul,
    sphereHurewicz_integralSingularTriangleSphereHomologyPairing x y⟩

theorem bijective_sphereHurewicz_two (x : X)
    (c : integralSingularHomology 2 (liftedHomotopySphere.{u} 1))
    (hc : IsSphereHomologyGenerator 1 c) :
    Function.Bijective (sphereHurewicz 1 x c) := by
  apply (bijective_sphereHurewicz_iff_bijective_integralLiftedSphereGenerator 1 x c hc).mpr
  exact (bijective_sphereHurewicz_iff_bijective_integralLiftedSphereGenerator 1 x
    triangleSphereFundamentalClass isSphereHomologyGenerator_triangleSphereFundamentalClass).mp
      (bijective_sphereHurewicz_triangleSphereFundamentalClass x)

theorem integralSingularTriangleSphereHomologyPairing_sphereHurewicz
    (x : X) (a : HomotopyGroup (Fin 2) X x) :
    integralSingularTriangleSphereHomologyPairing x
      (sphereHurewicz 1 x triangleSphereFundamentalClass a) = Additive.ofMul a := by
  apply Additive.toMul.injective
  apply injective_sphereHurewicz_triangleSphereFundamentalClass x
  exact sphereHurewicz_integralSingularTriangleSphereHomologyPairing x _

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/HurewiczTwo.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/TetrahedronGenLoopRepresentation.lean ======
section


noncomputable section
open ContinuousMap
open scoped unitInterval
open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex
variable {X : Type*} [TopologicalSpace X] {x : X}

private def genLoopCubeMap (p : GenLoop (Fin 3) X x) : C(I × I × I, X) :=
  ⟨fun q => p ![q.2.2,q.2.1,q.1], by fun_prop⟩

private theorem genLoopCubeMap_zero (p : GenLoop (Fin 3) X x) (t u v : I) :
    genLoopCubeMap p (0,t,u) = genLoopCubeMap p (0,t,v) := by
  exact (p.property _ ⟨2,Or.inl rfl⟩).trans (p.property _ ⟨2,Or.inl rfl⟩).symm

private theorem genLoopCubeMap_one (p : GenLoop (Fin 3) X x) (t u v : I) :
    genLoopCubeMap p (1,t,u) = genLoopCubeMap p (1,v,u) := by
  exact (p.property _ ⟨2,Or.inr rfl⟩).trans (p.property _ ⟨2,Or.inr rfl⟩).symm

def tetrahedronGenLoopRepresentative (p : GenLoop (Fin 3) X x) : C(coordinateSet ℝ (Fin 4), X) :=
  tetrahedronJoinDesc (genLoopCubeMap p) (genLoopCubeMap_zero p) (genLoopCubeMap_one p)

theorem tetrahedronGenLoopRepresentative_join (p : GenLoop (Fin 3) X x) (q : I × I × I) :
    tetrahedronGenLoopRepresentative p (tetrahedronJoin q) = p ![q.2.2,q.2.1,q.1] :=
  tetrahedronJoinDesc_apply (genLoopCubeMap p) (genLoopCubeMap_zero p) (genLoopCubeMap_one p) q

theorem tetrahedronGenLoopRepresentative_boundary (p : GenLoop (Fin 3) X x)
    (q : coordinateSet ℝ (Fin 4)) (hq : q ∈ boundary (Fin 4)) :
    tetrahedronGenLoopRepresentative p q = x := by
  obtain ⟨r, rfl⟩ := tetrahedronJoin_surjective q
  rw [tetrahedronGenLoopRepresentative_join]
  exact p.property _ ((tetrahedronJoin_mem_boundary_iff ![r.2.2,r.2.1,r.1]).mp hq)

theorem tetrahedronGenLoop_representative (p : GenLoop (Fin 3) X x) :
    tetrahedronGenLoop (tetrahedronGenLoopRepresentative p) x
      (tetrahedronGenLoopRepresentative_boundary p) = p := by
  ext v
  rw [tetrahedronGenLoop_apply, tetrahedronGenLoopRepresentative_join]
  congr 1
  ext i
  fin_cases i <;> rfl

theorem exists_tetrahedronGenLoop_eq (p : GenLoop (Fin 3) X x) :
    ∃ g : C(coordinateSet ℝ (Fin 4), X), ∃ hg : ∀ q ∈ boundary (Fin 4), g q = x,
      tetrahedronGenLoop g x hg = p :=
  ⟨tetrahedronGenLoopRepresentative p, tetrahedronGenLoopRepresentative_boundary p,
    tetrahedronGenLoop_representative p⟩

theorem exists_tetrahedronGenLoop_class_eq (a : HomotopyGroup (Fin 3) X x) :
    ∃ g : C(coordinateSet ℝ (Fin 4), X), ∃ hg : ∀ q ∈ boundary (Fin 4), g q = x,
      (⟦tetrahedronGenLoop g x hg⟧ : HomotopyGroup (Fin 3) X x) = a := by
  induction a using Quotient.inductionOn with
  | h p =>
    obtain ⟨g,hg,hp⟩ := exists_tetrahedronGenLoop_eq p
    exact ⟨g,hg,congrArg (fun q : GenLoop (Fin 3) X x => (⟦q⟧ : HomotopyGroup (Fin 3) X x)) hp⟩

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/TetrahedronGenLoopRepresentation.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/SimplexSphereChain.lean ======
section


namespace DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X]

theorem integralSingularChainMap_simplexSphereMap_simplexBoundarySphereChain_of_even
    (n : ℕ) (hn : Even n) (g : C(Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)), X)) (x : X)
    (hg : ∀ p ∈ Simplex.boundary (Fin (n + 2)), g p = x) :
    (integralSingularChainMap
      ((Simplex.simplexSphereMap g x hg).comp ⟨ULift.down, continuous_uliftDown⟩)).f (n + 1)
      (simplexBoundarySphereChain.{u} n) =
        integralSimplexChain (n + 1) ((integralSingularSimplexEquiv (n + 1) X).symm
          (g.comp ⟨Convexity.StdSimplex.coordinateEquiv ℝ _,
            (Convexity.StdSimplex.coordinateHomeomorph ℝ _).continuous⟩)) := by
  have h := integralSingularChainMap_boundarySphereDesc_simplexBoundarySphereChain n
    (Simplex.simplexSphereFaces g x) (Simplex.simplexSphereFaces_compatible g x hg)
  change (integralSingularChainMap
      ((Simplex.simplexSphereMap g x hg).comp ⟨ULift.down, continuous_uliftDown⟩)).f (n + 1)
      (simplexBoundarySphereChain.{u} n) = _ at h
  rw [h, Fin.sum_univ_succ]
  simp only [Simplex.simplexSphereFaces_zero, Simplex.simplexSphereFaces_succ,
    Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ, mul_neg_one,
    neg_zsmul, Finset.sum_neg_distrib, ContinuousMap.const_comp]
  have htail : (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
      integralSimplexChain (n + 1)
        ((integralSingularSimplexEquiv (n + 1) X).symm (ContinuousMap.const _ x))) = 0 := by
    let c := integralSimplexChain (n + 1)
      ((integralSingularSimplexEquiv (n + 1) X).symm (ContinuousMap.const _ x))
    rw [show (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • c) =
        (zmultiplesHom _ c) (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val) by
      simp only [map_sum, zmultiplesHom_apply]]
    have hne : Even (n + 2) := hn.add (by decide)
    rw [Fin.sum_neg_one_pow, ite_eq_left hne]
    exact map_zero _
  rw [htail]
  simp

theorem integralSimplexChain_boundary_eq_zero_of_even
    (n : ℕ) (hn : Even n) (g : C(Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)), X)) (x : X)
    (hg : ∀ p ∈ Simplex.boundary (Fin (n + 2)), g p = x) :
    (integralSingularChains X).d (n + 1) n
      (integralSimplexChain (n + 1) ((integralSingularSimplexEquiv (n + 1) X).symm
          (g.comp ⟨Convexity.StdSimplex.coordinateEquiv ℝ _,
            (Convexity.StdSimplex.coordinateHomeomorph ℝ _).continuous⟩))) = 0 := by
  rw [← integralSingularChainMap_simplexSphereMap_simplexBoundarySphereChain_of_even n hn g x hg]
  have hc := congrArg (fun k => k (simplexBoundarySphereChain.{u} n))
    ((integralSingularChainMap
      ((Simplex.simplexSphereMap g x hg).comp ⟨ULift.down, continuous_uliftDown⟩)).comm (n + 1) n)
  change (integralSingularChains X).d (n + 1) n
      ((integralSingularChainMap
        ((Simplex.simplexSphereMap g x hg).comp ⟨ULift.down, continuous_uliftDown⟩)).f (n + 1)
        (simplexBoundarySphereChain.{u} n)) =
    (integralSingularChainMap
      ((Simplex.simplexSphereMap g x hg).comp ⟨ULift.down, continuous_uliftDown⟩)).f n
      ((integralSingularChains (liftedHomotopySphere.{u} n)).d (n + 1) n
        (simplexBoundarySphereChain.{u} n)) at hc
  rw [hc, simplexBoundarySphereChain_boundary, map_zero]

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Homology/SimplexSphereChain.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/TetrahedronSphereChain.lean ======
section


noncomputable section
open CategoryTheory AlgebraicTopology ContinuousMap
open scoped Simplicial
namespace DifferentialGeometry.Topology
universe u
variable {X : Type u} [TopologicalSpace X]

theorem integralSingularChainMap_tetrahedronSphereMap_simplexBoundarySphereChain
    (g : C(Convexity.StdSimplex.coordinateSet ℝ (Fin 4), X)) (x : X)
    (hg : ∀ p ∈ Simplex.boundary (Fin 4), g p = x) :
    (integralSingularChainMap
      ((Simplex.tetrahedronSphereMap g x hg).comp ⟨ULift.down, continuous_uliftDown⟩)).f 3
      (simplexBoundarySphereChain.{u} 2) =
        integralSimplexChain 3 ((integralSingularSimplexEquiv 3 X).symm
          (g.comp ⟨Convexity.StdSimplex.coordinateEquiv ℝ _,
            (Convexity.StdSimplex.coordinateHomeomorph ℝ _).continuous⟩)) :=
  integralSingularChainMap_simplexSphereMap_simplexBoundarySphereChain_of_even 2 (by decide) g x hg

theorem integralSimplexChain_three_boundary_eq_zero
    (g : C(Convexity.StdSimplex.coordinateSet ℝ (Fin 4), X)) (x : X)
    (hg : ∀ p ∈ Simplex.boundary (Fin 4), g p = x) :
    (integralSingularChains X).d 3 2
      (integralSimplexChain 3 ((integralSingularSimplexEquiv 3 X).symm
          (g.comp ⟨Convexity.StdSimplex.coordinateEquiv ℝ _,
            (Convexity.StdSimplex.coordinateHomeomorph ℝ _).continuous⟩))) = 0 :=
  integralSimplexChain_boundary_eq_zero_of_even 2 (by decide) g x hg

def integralSingularTetrahedronCycle (g : C(Convexity.StdSimplex.coordinateSet ℝ (Fin 4), X)) (x : X)
    (hg : ∀ p ∈ Simplex.boundary (Fin 4), g p = x) : integralSingularCycles 2 X :=
  ⟨integralSimplexChain 3 ((integralSingularSimplexEquiv 3 X).symm
          (g.comp ⟨Convexity.StdSimplex.coordinateEquiv ℝ _,
            (Convexity.StdSimplex.coordinateHomeomorph ℝ _).continuous⟩)),
    integralSimplexChain_three_boundary_eq_zero g x hg⟩

theorem integralSingularTetrahedronCycle_val (g : C(Convexity.StdSimplex.coordinateSet ℝ (Fin 4), X)) (x : X)
    (hg : ∀ p ∈ Simplex.boundary (Fin 4), g p = x) :
    (integralSingularTetrahedronCycle g x hg).val =
      integralSimplexChain 3 ((integralSingularSimplexEquiv 3 X).symm
          (g.comp ⟨Convexity.StdSimplex.coordinateEquiv ℝ _,
            (Convexity.StdSimplex.coordinateHomeomorph ℝ _).continuous⟩)) := rfl

theorem tetrahedronSphereMap_simplexBoundarySphereClass
    (g : C(Convexity.StdSimplex.coordinateSet ℝ (Fin 4), X)) (x : X)
    (hg : ∀ p ∈ Simplex.boundary (Fin 4), g p = x) :
    freeSphereHomologyImage 2 (simplexBoundarySphereClass.{u} 2)
      (ZerothHomotopy.mk (Simplex.tetrahedronSphereMap g x hg)) =
        integralSingularCycleClass 2 X (integralSingularTetrahedronCycle g x hg) := by
  rw [freeSphereHomologyImage_mk, simplexBoundarySphereClass,
    integralSingularCycleClass_map]
  congr 1
  apply Subtype.ext
  rw [integralSingularCycleMap_val, integralSingularTetrahedronCycle_val]
  exact integralSingularChainMap_tetrahedronSphereMap_simplexBoundarySphereChain g x hg

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/TetrahedronSphereChain.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/HurewiczThree.lean ======
section


noncomputable section

namespace DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

theorem sphereHurewicz_tetrahedronGenLoop
    (g : C(Convexity.StdSimplex.coordinateSet ℝ (Fin 4), X)) (x : X)
    (hg : ∀ p ∈ Simplex.boundary (Fin 4), g p = x) :
    sphereHurewicz 2 x tetrahedronSphereFundamentalClass
      (⟦Simplex.tetrahedronGenLoop g x hg⟧ : HomotopyGroup (Fin 3) X x) =
        integralSingularCycleClass 2 X (integralSingularTetrahedronCycle g x hg) := by
  let a : HomotopyGroup (Fin 3) X x := ⟦Simplex.tetrahedronGenLoop g x hg⟧
  have h := sphereHurewicz_precompose 2 x Simplex.tetrahedronSphereCollapse
    (simplexBoundarySphereClass.{u} 2) a
  change sphereHurewicz 2 x tetrahedronSphereFundamentalClass a = _ at h
  rw [h]
  have he := Simplex.tetrahedronSphereMap_class_eq_precompose g x hg
  change (homotopyGroupFreeSphereEquiv 2 x).symm
    (ZerothHomotopy.mk (Simplex.tetrahedronSphereMap g x hg)) =
      homotopyGroupSpherePrecompose 2 x Simplex.tetrahedronSphereCollapse a at he
  rw [← he]
  change freeSphereHomologyImage 2 (simplexBoundarySphereClass.{u} 2)
    ((homotopyGroupFreeSphereEquiv 2 x) ((homotopyGroupFreeSphereEquiv 2 x).symm
      (ZerothHomotopy.mk (Simplex.tetrahedronSphereMap g x hg)))) = _
  rw [Equiv.apply_symm_apply, tetrahedronSphereMap_simplexBoundarySphereClass]

theorem isSphereHomologyGenerator_tetrahedronSphereFundamentalClass :
    IsSphereHomologyGenerator 2 tetrahedronSphereFundamentalClass.{u} := by
  obtain ⟨e, he⟩ := Simplex.tetrahedronSphereCollapse_homotopyEquiv
  have h := isSphereHomologyGenerator_liftedHomotopySphereMap 2 e
    isSphereHomologyGenerator_simplexBoundarySphereClass_three
  simpa only [he, tetrahedronSphereFundamentalClass] using h

variable (x : X) [Subsingleton (HomotopyGroup (Fin 2) X x)]

theorem integralSingularTetrahedronSphereHomologyPairing_sphereHurewicz
    (a : HomotopyGroup (Fin 3) X x) :
    integralSingularTetrahedronSphereHomologyPairing x
      (sphereHurewicz 2 x tetrahedronSphereFundamentalClass a) = Additive.ofMul a := by
  obtain ⟨g, hg, rfl⟩ := Simplex.exists_tetrahedronGenLoop_class_eq a
  rw [sphereHurewicz_tetrahedronGenLoop, integralSingularTetrahedronSphereHomologyPairing_cycle,
    integralSingularTetrahedronCycle_val, integralSingularTetrahedronSpherePairing_simplex]
  have hcomp :
      g.comp ⟨Convexity.StdSimplex.coordinateEquiv ℝ (Fin 4),
        (Convexity.StdSimplex.coordinateHomeomorph ℝ (Fin 4)).continuous⟩ =
        g.comp ⟨Convexity.StdSimplex.coordinateHomeomorph ℝ (Fin 4),
          (Convexity.StdSimplex.coordinateHomeomorph ℝ (Fin 4)).continuous⟩ := by
    ext p
    rfl
  rw [hcomp, integralSingularTetrahedronSphereClass_eq_tetrahedronGenLoop_of_boundary]

theorem bijective_sphereHurewicz_tetrahedronSphereFundamentalClass :
    Function.Bijective (sphereHurewicz 2 x tetrahedronSphereFundamentalClass) := by
  constructor
  · intro a b h
    have h' := congrArg (integralSingularTetrahedronSphereHomologyPairing x) h
    rw [integralSingularTetrahedronSphereHomologyPairing_sphereHurewicz,
      integralSingularTetrahedronSphereHomologyPairing_sphereHurewicz] at h'
    exact h'
  · intro y
    exact ⟨(integralSingularTetrahedronSphereHomologyPairing x y).toMul,
      sphereHurewicz_integralSingularTetrahedronSphereHomologyPairing x y⟩

theorem bijective_sphereHurewicz_three
    (c : integralSingularHomology 3 (liftedHomotopySphere.{u} 2))
    (hc : IsSphereHomologyGenerator 2 c) :
    Function.Bijective (sphereHurewicz 2 x c) := by
  apply (bijective_sphereHurewicz_iff_bijective_integralLiftedSphereGenerator 2 x c hc).mpr
  exact (bijective_sphereHurewicz_iff_bijective_integralLiftedSphereGenerator 2 x
    tetrahedronSphereFundamentalClass isSphereHomologyGenerator_tetrahedronSphereFundamentalClass).mp
      (bijective_sphereHurewicz_tetrahedronSphereFundamentalClass x)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/HurewiczThree.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/HurewiczLowDegrees.lean ======
section













noncomputable section

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]




theorem hurewicz_two_isomorphism (x : X)
    (c : integralSingularHomology 2 (liftedHomotopySphere.{u} 1))
    (hc : IsSphereHomologyGenerator 1 c) :
    Function.Bijective (sphereHurewicz 1 x c) ∧
      ∀ a b : HomotopyGroup (Fin 2) X x,
        sphereHurewicz 1 x c (a * b) = sphereHurewicz 1 x c a + sphereHurewicz 1 x c b :=
  ⟨bijective_sphereHurewicz_two x c hc, sphereHurewicz_two_mul x c⟩




theorem hurewicz_three_isomorphism (x : X)
    (hπ₂ : Subsingleton (HomotopyGroup (Fin 2) X x))
    (c : integralSingularHomology 3 (liftedHomotopySphere.{u} 2))
    (hc : IsSphereHomologyGenerator 2 c) :
    Function.Bijective (sphereHurewicz 2 x c) ∧
      ∀ a b : HomotopyGroup (Fin 3) X x,
        sphereHurewicz 2 x c (a * b) = sphereHurewicz 2 x c a + sphereHurewicz 2 x c b := by
  let _ := hπ₂
  exact ⟨bijective_sphereHurewicz_three x c hc, sphereHurewicz_three_mul x c⟩

theorem bijective_sphereHurewicz_iff_bijective_freeSphereHomologyImage (n : ℕ) (x : X)
    (c : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n)) :
    Function.Bijective (sphereHurewicz n x c) ↔
      Function.Bijective (freeSphereHomologyImage (X := X) n c) :=
  Equiv.bijective_comp (homotopyGroupFreeSphereEquiv n x)
    (freeSphereHomologyImage (X := X) n c)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/HurewiczLowDegrees.lean ======
