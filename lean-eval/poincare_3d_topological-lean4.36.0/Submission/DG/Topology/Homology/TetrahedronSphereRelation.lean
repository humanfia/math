-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/CubeLocalHomology.lean, DifferentialGeometry/Topology/Homology/CubeSphereGenerator.lean, DifferentialGeometry/Topology/Simplex/FourSimplexHomotopyRelation.lean, DifferentialGeometry/Topology/Simplex/ConeContraction.lean, DifferentialGeometry/Topology/Homology/ConeThreeSphereHomotopy.lean, DifferentialGeometry/Topology/Homology/FourSimplexTerminalFaces.lean, DifferentialGeometry/Topology/Homology/ConeThreeSpherePairing.lean, DifferentialGeometry/Topology/Homology/TetrahedronSpherePairing.lean, DifferentialGeometry/Topology/Homology/TetrahedronSphereRelation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homotopy.CubeCompactification
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeHomeomorphism
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.LowDegreeHurewiczCubeBridge
import Submission.DG.Topology.Homology.EuclideanSimplexGenerator
import Submission.DG.Topology.Homology.SimplexDegreeNaturality
import Submission.DG.Topology.Homology.CubeLocalClass
import Submission.DG.Topology.Homology.CubeSphereLocalHomology
import Submission.DG.Topology.Homology.SpherePunctureHomology
import Submission.DG.Topology.Simplex.Coordinates
import Submission.DG.Topology.Simplex.FourSimplexCubeRelation
import Submission.DG.Topology.Simplex.TetrahedronSphereCollapse
import Submission.DG.Topology.Homology.FourSimplexConeHomotopy
import Submission.DG.Topology.Simplex.VertexContraction
import Submission.DG.Topology.Homology.ThreeCycleRealization
import Submission.DG.Topology.Simplex.TetrahedronSphere
import Submission.DG.Topology.Simplex.BoundaryHomotopy
import Submission.DG.Topology.Homotopy.SphereNaturality

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/CubeLocalHomology.lean ======
section


noncomputable section

namespace DifferentialGeometry.Topology

universe u v

open Set

def cubeCoordinateInclusion (N : Type u) : C(N → unitInterval, N → ℝ) :=
  ⟨fun x i => (x i : ℝ), by fun_prop⟩

theorem cubeCoordinateInclusion_injective (N : Type u) :
    Function.Injective (cubeCoordinateInclusion N) := by
  intro x y h
  funext i
  exact Subtype.ext (congrFun h i)

private def openCube (N : Type u) : Set (N → ℝ) :=
  {x | ∀ i, 0 < x i ∧ x i < 1}

private theorem isOpen_openCube (N : Type u) [Finite N] : IsOpen (openCube N) := by
  have h : openCube N = ⋂ i : N, (fun x : N → ℝ => x i) ⁻¹' Ioo (0 : ℝ) 1 := by
    ext x
    simp only [openCube, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioo]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

private def cubeInteriorCoordinateHomeomorph (N : Type u) :
    cubeInterior N ≃ₜ openCube N where
  toFun x := ⟨cubeCoordinateInclusion N x, x.property⟩
  invFun x := ⟨fun i => ⟨x.val i, (x.property i).1.le, (x.property i).2.le⟩, x.property⟩
  left_inv x := by rfl
  right_inv x := by rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

theorem cubeCoordinateInclusion_mapsTo_pointComplement (N : Type u)
    (p : N → unitInterval) :
    MapsTo (cubeCoordinateInclusion N) ({p}ᶜ : Set (N → unitInterval))
      ({cubeCoordinateInclusion N p}ᶜ : Set (N → ℝ)) :=
  fun _ hx => (cubeCoordinateInclusion_injective N).ne hx

theorem integralRelativeHomologyMap_cubeCoordinateInclusion_bijective
    (N : Type u) [Finite N] (k : ℕ) (p : N → unitInterval) (hp : p ∈ cubeInterior N) :
    Function.Bijective (integralRelativeHomologyMap k (cubeCoordinateInclusion N)
      (cubeCoordinateInclusion_mapsTo_pointComplement N p)) := by
  let f := cubeCoordinateInclusion N
  let e := cubeInteriorCoordinateHomeomorph N
  have hUV : MapsTo f (cubeInterior N) (openCube N) := fun _ h => h
  let Jx := integralLocalHomologyNeighborhoodIso k p (cubeInterior N) (isOpen_cubeInterior N) hp
  let Jy := integralLocalHomologyNeighborhoodIso k (f p) (openCube N) (isOpen_openCube N) (hUV hp)
  let L := integralLocalHomologyHomeomorphIso k e (⟨p, hp⟩ : cubeInterior N)
  have h := integralLocalHomologyNeighborhoodIso_map k f p
    (cubeCoordinateInclusion_mapsTo_pointComplement N p) (cubeInterior N) (openCube N)
    (isOpen_cubeInterior N) (isOpen_openCube N) hUV hp
  change (integralRelativeHomologyMap k f _).comp Jx.hom.hom =
    Jy.hom.hom.comp L.hom.hom at h
  have hcomp : Function.Bijective ((integralRelativeHomologyMap k f
      (cubeCoordinateInclusion_mapsTo_pointComplement N p)).comp Jx.hom.hom) := by
    rw [h]
    exact Jy.toLinearEquiv.bijective.comp L.toLinearEquiv.bijective
  exact (Function.Bijective.of_comp_iff _ Jx.toLinearEquiv.bijective).mp hcomp


def liftedCubeCoordinateInclusion (N : Type u) :
    C(ULift.{v} (N → unitInterval), ULift.{v} (N → ℝ)) :=
  ⟨fun x => ULift.up (cubeCoordinateInclusion N x.down), by fun_prop⟩

theorem liftedCubeCoordinateInclusion_injective (N : Type u) :
    Function.Injective (liftedCubeCoordinateInclusion.{u,v} N) := by
  intro x y h
  apply ULift.ext
  exact cubeCoordinateInclusion_injective N (congrArg ULift.down h)

theorem liftedCubeCoordinateInclusion_mapsTo_pointComplement (N : Type u)
    (p : ULift.{v} (N → unitInterval)) :
    MapsTo (liftedCubeCoordinateInclusion N) ({p}ᶜ : Set (ULift.{v} (N → unitInterval)))
      ({liftedCubeCoordinateInclusion N p}ᶜ : Set (ULift.{v} (N → ℝ))) :=
  fun _ hx => (liftedCubeCoordinateInclusion_injective N).ne hx

private def liftedCubeInterior (N : Type u) : Set (ULift.{v} (N → unitInterval)) :=
  {x | x.down ∈ cubeInterior N}

private def liftedOpenCube (N : Type u) : Set (ULift.{v} (N → ℝ)) :=
  {x | ∀ i, 0 < x.down i ∧ x.down i < 1}

private theorem isOpen_liftedCubeInterior (N : Type u) [Finite N] :
    IsOpen (liftedCubeInterior.{u,v} N) :=
  (isOpen_cubeInterior N).preimage continuous_uliftDown

private theorem isOpen_liftedOpenCube (N : Type u) [Finite N] :
    IsOpen (liftedOpenCube.{u,v} N) := by
  have h : liftedOpenCube.{u,v} N =
      ⋂ i : N, (fun x : ULift.{v} (N → ℝ) => x.down i) ⁻¹' Ioo (0 : ℝ) 1 := by
    ext x
    simp only [liftedOpenCube, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioo]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage ((continuous_apply i).comp continuous_uliftDown)

private def liftedCubeInteriorCoordinateHomeomorph (N : Type u) :
    liftedCubeInterior.{u,v} N ≃ₜ liftedOpenCube.{u,v} N where
  toFun x := ⟨liftedCubeCoordinateInclusion N x, x.property⟩
  invFun x := ⟨ULift.up (fun i => ⟨x.val.down i,
    (x.property i).1.le, (x.property i).2.le⟩), x.property⟩
  left_inv x := by rfl
  right_inv x := by rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_uliftUp.comp
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp
      (continuous_uliftDown.comp continuous_subtype_val)).subtype_mk _

theorem integralRelativeHomologyMap_liftedCubeCoordinateInclusion_bijective
    (N : Type u) [Finite N] (k : ℕ) (p : ULift.{v} (N → unitInterval))
    (hp : p.down ∈ cubeInterior N) :
    Function.Bijective (integralRelativeHomologyMap k (liftedCubeCoordinateInclusion N)
      (liftedCubeCoordinateInclusion_mapsTo_pointComplement N p)) := by
  let f := liftedCubeCoordinateInclusion N
  let e := liftedCubeInteriorCoordinateHomeomorph.{u,v} N
  have hUV : MapsTo f (liftedCubeInterior N) (liftedOpenCube N) := fun _ h => h
  let Jx := integralLocalHomologyNeighborhoodIso k p (liftedCubeInterior N)
    (isOpen_liftedCubeInterior N) hp
  let Jy := integralLocalHomologyNeighborhoodIso k (f p) (liftedOpenCube N)
    (isOpen_liftedOpenCube N) (hUV hp)
  let L := integralLocalHomologyHomeomorphIso k e (⟨p, hp⟩ : liftedCubeInterior N)
  have h := integralLocalHomologyNeighborhoodIso_map k f p
    (liftedCubeCoordinateInclusion_mapsTo_pointComplement N p)
    (liftedCubeInterior N) (liftedOpenCube N)
    (isOpen_liftedCubeInterior N) (isOpen_liftedOpenCube N) hUV hp
  change (integralRelativeHomologyMap k f _).comp Jx.hom.hom =
    Jy.hom.hom.comp L.hom.hom at h
  have hcomp : Function.Bijective ((integralRelativeHomologyMap k f
      (liftedCubeCoordinateInclusion_mapsTo_pointComplement N p)).comp Jx.hom.hom) := by
    rw [h]
    exact Jy.toLinearEquiv.bijective.comp L.toLinearEquiv.bijective
  exact (Function.Bijective.of_comp_iff _ Jx.toLinearEquiv.bijective).mp hcomp


end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/CubeLocalHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CubeSphereGenerator.lean ======
section


noncomputable section

open Set
open Convexity.StdSimplex (coordinateSet coordinateHomeomorph coordinateEquiv)

namespace DifferentialGeometry.Topology

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private def staircaseBarycenter : Fin 3 → ℝ := ![3 / 4, 1 / 2, 1 / 4]

private def tetrahedronStaircaseHomeomorph : liftedSphereSpace.{0} 1 ≃ₜ (Fin 3 → ℝ) where
  toFun v := ![3 / 4 + (v.down 0 + v.down 1 + v.down 2) / 4,
    1 / 2 + (-v.down 0 + v.down 1 + v.down 2) / 2,
    1 / 4 + (-v.down 0 - v.down 1 + 3 * v.down 2) / 4]
  invFun t := ULift.up (WithLp.toLp 2 ![2 * t 0 - t 1 - 1,
    t 0 + t 1 - t 2 - 1, t 0 + t 2 - 1])
  left_inv v := by
    apply ULift.ext
    ext i
    fin_cases i <;> simp <;> ring
  right_inv t := by
    funext i
    fin_cases i <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] private theorem tetrahedronStaircaseHomeomorph_zero :
    tetrahedronStaircaseHomeomorph 0 = staircaseBarycenter := by
  ext i
  fin_cases i <;> norm_num [tetrahedronStaircaseHomeomorph, staircaseBarycenter]

private theorem tetrahedronStaircaseHomeomorph_standardTetrahedronSimplex
    (q : coordinateSet ℝ (Fin 4)) :
    tetrahedronStaircaseHomeomorph (SimplexDegree.standardTetrahedronSimplex q) =
      fun i => (staircaseSimplex (Equiv.refl (Fin 3)) ((coordinateHomeomorph ℝ _).symm q) i).val := by
  have hq := q.property.2
  simp [Fin.sum_univ_succ] at hq
  change tetrahedronStaircaseHomeomorph (ULift.up (positiveTetrahedron ((coordinateHomeomorph ℝ _).symm q))) = _
  funext i
  fin_cases i <;>
    simp [tetrahedronStaircaseHomeomorph,
      positiveTetrahedron_coordinate, staircaseSimplex, staircaseCoordinate,
      Fin.sum_univ_succ, coordinateHomeomorph, coordinateEquiv] <;> linarith

universe u

private def liftedTetrahedronStaircaseHomeomorph :
    liftedSphereSpace.{u} 1 ≃ₜ ULift.{u} (Fin 3 → ℝ) :=
  Homeomorph.ulift.trans ((Homeomorph.ulift.symm.trans tetrahedronStaircaseHomeomorph).trans
    Homeomorph.ulift.symm)

private def liftedStaircaseSimplex : C(coordinateSet ℝ (Fin 4), ULift.{u} (Fin 3 → ℝ)) :=
  ⟨fun q => ULift.up (fun i => (staircaseSimplex (Equiv.refl (Fin 3)) ((coordinateHomeomorph ℝ _).symm q) i).val),
    continuous_uliftUp.comp (continuous_pi fun i =>
      continuous_subtype_val.comp ((continuous_apply i).comp
        ((staircaseSimplex _).continuous.comp (coordinateHomeomorph ℝ _).symm.continuous)))⟩

@[simp] private theorem liftedTetrahedronStaircaseHomeomorph_zero :
    liftedTetrahedronStaircaseHomeomorph.{u} 0 = ULift.up staircaseBarycenter := by
  exact congrArg ULift.up tetrahedronStaircaseHomeomorph_zero

private theorem liftedTetrahedronStaircaseHomeomorph_standardTetrahedronSimplex :
    (⟨liftedTetrahedronStaircaseHomeomorph.{u},
      liftedTetrahedronStaircaseHomeomorph.continuous⟩ :
        C(liftedSphereSpace.{u} 1, ULift.{u} (Fin 3 → ℝ))).comp
      SimplexDegree.standardTetrahedronSimplex = liftedStaircaseSimplex := by
  ext q i
  exact congrFun (tetrahedronStaircaseHomeomorph_standardTetrahedronSimplex q) i

private theorem liftedStaircaseSimplex_face_ne_barycenter (i : Fin 4)
    (q : coordinateSet ℝ (Fin 3)) :
    liftedStaircaseSimplex.{u} (SimplexDegree.orientedSimplexFace i q) ≠
      ULift.up staircaseBarycenter := by
  rw [← liftedTetrahedronStaircaseHomeomorph_standardTetrahedronSimplex,
    ← liftedTetrahedronStaircaseHomeomorph_zero]
  exact liftedTetrahedronStaircaseHomeomorph.injective.ne
    (SimplexDegree.standardTetrahedronSimplex_face_ne_zero i q)

private theorem liftedStaircaseSimplex_localClass_generator_aux :
    Function.Bijective (fun z : ℤ => z •
      SimplexDegree.simplexLocalClass (liftedTetrahedronStaircaseHomeomorph.{u} 0)
        liftedStaircaseSimplex.{u} (fun i q => by
          rw [← liftedTetrahedronStaircaseHomeomorph_standardTetrahedronSimplex]
          apply liftedTetrahedronStaircaseHomeomorph.injective.ne
          exact SimplexDegree.standardTetrahedronSimplex_face_ne_zero i q)) := by
  let e := (integralLocalHomologyHomeomorphIso 3
    liftedTetrahedronStaircaseHomeomorph.{u} 0).toLinearEquiv
  have hf : (fun z : ℤ => z • e SimplexDegree.euclideanStandardSimplexClass) =
      e ∘ (fun z : ℤ => z • SimplexDegree.euclideanStandardSimplexClass.{u}) := by
    funext z
    exact (map_zsmul e z _).symm
  have hgen : Function.Bijective (fun z : ℤ => z • e SimplexDegree.euclideanStandardSimplexClass) := by
    rw [hf]
    exact e.bijective.comp SimplexDegree.euclideanStandardSimplexClass_generator
  change Function.Bijective (fun z : ℤ => z •
    (integralLocalHomologyHomeomorphIso 3 liftedTetrahedronStaircaseHomeomorph.{u} 0).hom.hom
      (SimplexDegree.simplexLocalClass 0 SimplexDegree.standardTetrahedronSimplex
        SimplexDegree.standardTetrahedronSimplex_face_ne_zero)) at hgen
  simpa only [SimplexDegree.integralLocalHomologyHomeomorphIso_simplexLocalClass,
    liftedTetrahedronStaircaseHomeomorph_standardTetrahedronSimplex] using hgen

private theorem liftedStaircaseSimplex_localClass_generator :
    Function.Bijective (fun z : ℤ => z •
      SimplexDegree.simplexLocalClass (ULift.up staircaseBarycenter)
        liftedStaircaseSimplex.{u} liftedStaircaseSimplex_face_ne_barycenter) := by
  have transport (p q : ULift.{u} (Fin 3 → ℝ)) (heq : p = q)
      (hp : ∀ i t, liftedStaircaseSimplex (SimplexDegree.orientedSimplexFace i t) ≠ p)
      (hq : ∀ i t, liftedStaircaseSimplex (SimplexDegree.orientedSimplexFace i t) ≠ q) :
      Function.Bijective (fun z : ℤ => z •
        SimplexDegree.simplexLocalClass p liftedStaircaseSimplex hp) →
      Function.Bijective (fun z : ℤ => z •
        SimplexDegree.simplexLocalClass q liftedStaircaseSimplex hq) := by
    subst q
    exact id
  exact transport _ _ liftedTetrahedronStaircaseHomeomorph_zero _ _
    liftedStaircaseSimplex_localClass_generator_aux

end DifferentialGeometry.Topology

noncomputable section

namespace DifferentialGeometry.Topology

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private theorem cubeStaircasePoint_mem_interior : cubeStaircasePoint ∈ cubeInterior (Fin 3) := by
  intro i
  fin_cases i <;> norm_num [cubeStaircasePoint]

private theorem liftedCubeCoordinateInclusion_point :
    liftedCubeCoordinateInclusion (Fin 3) (ULift.up cubeStaircasePoint : ULift.{u} _) =
      ULift.up staircaseBarycenter := by
  apply ULift.ext
  funext i
  fin_cases i <;> norm_num [liftedCubeCoordinateInclusion, cubeCoordinateInclusion,
    cubeStaircasePoint, staircaseBarycenter]


theorem liftedCubeLocalClass_generator :
    Function.Bijective (fun z : ℤ => z • liftedCubeLocalClass.{u}) := by
  let f := integralRelativeHomologyMap 3 (liftedCubeCoordinateInclusion (Fin 3))
    (liftedCubeCoordinateInclusion_mapsTo_pointComplement (Fin 3)
      (ULift.up cubeStaircasePoint : ULift.{u} _))
  have hf : Function.Bijective f :=
    integralRelativeHomologyMap_liftedCubeCoordinateInclusion_bijective (Fin 3) 3 _
      cubeStaircasePoint_mem_interior
  have hfaces (i : Fin 4) (q : coordinateSet ℝ (Fin 3)) :
      liftedStaircaseSimplex.{u} (SimplexDegree.orientedSimplexFace i q) ≠
        liftedCubeCoordinateInclusion (Fin 3) (ULift.up cubeStaircasePoint) := by
    rw [liftedCubeCoordinateInclusion_point]
    exact liftedStaircaseSimplex_face_ne_barycenter i q
  have himg : f liftedCubeLocalClass =
      SimplexDegree.simplexLocalClass
        (liftedCubeCoordinateInclusion (Fin 3) (ULift.up cubeStaircasePoint))
        liftedStaircaseSimplex hfaces := by
    rw [liftedCubeLocalClass_eq_simplexLocalClass]
    exact SimplexDegree.integralRelativeHomologyMap_simplexLocalClass
      (liftedCubeCoordinateInclusion (Fin 3)) _ _ _ _ _
  have htarget : Function.Bijective (fun z : ℤ => z •
      SimplexDegree.simplexLocalClass
        (liftedCubeCoordinateInclusion (Fin 3) (ULift.up cubeStaircasePoint))
        liftedStaircaseSimplex hfaces) := by
    have transport (p q : ULift.{u} (Fin 3 → ℝ)) (heq : p = q)
        (hp : ∀ i t, liftedStaircaseSimplex (SimplexDegree.orientedSimplexFace i t) ≠ p)
        (hq : ∀ i t, liftedStaircaseSimplex (SimplexDegree.orientedSimplexFace i t) ≠ q) :
        Function.Bijective (fun z : ℤ => z •
          SimplexDegree.simplexLocalClass p liftedStaircaseSimplex hp) →
        Function.Bijective (fun z : ℤ => z •
          SimplexDegree.simplexLocalClass q liftedStaircaseSimplex hq) := by
      subst q
      exact id
    exact transport _ _ liftedCubeCoordinateInclusion_point.symm _ _
      liftedStaircaseSimplex_localClass_generator
  have hgen : Function.Bijective (fun z : ℤ => f (z • liftedCubeLocalClass)) := by
    simpa only [map_zsmul, himg] using htarget
  exact ⟨fun a b h => hgen.1 (congrArg f h), fun y => by
    obtain ⟨z, hz⟩ := hgen.2 (f y)
    exact ⟨z, hf.1 hz⟩⟩

theorem cubeSphereFundamentalClass_isSphereHomologyGenerator :
    IsSphereHomologyGenerator.{u} 2 cubeSphereFundamentalClass := by
  apply (isSphereHomologyGenerator_iff_forall_exists_zsmul 2 cubeSphereFundamentalClass).mpr
  intro y
  let p := liftedCubeSphereProjection.{u} 2 (ULift.up cubeStaircasePoint)
  let hfmap := liftedCubeSphereProjection_mapsTo 2
    (ULift.up cubeStaircasePoint : ULift.{u} _)
    cubeStaircasePoint_mem_interior
  let f := integralRelativeHomologyMap 3 (liftedCubeSphereProjection.{u} 2) hfmap
  let g := integralAbsoluteToRelative 3 ({p}ᶜ : Set (liftedHomotopySphere.{u} 2))
  have hf : Function.Bijective f :=
    integralRelativeHomologyMap_liftedCubeSphereProjection_bijective
      2 3 (ULift.up cubeStaircasePoint) cubeStaircasePoint_mem_interior
  have hg : Function.Bijective g :=
    integralAbsoluteToRelative_liftedSphere_puncture_bijective 2 1 p
  have heq : f liftedCubeLocalClass = g cubeSphereFundamentalClass :=
    integralRelativeHomologyMap_liftedCubeLocalClass (liftedCubeSphereProjection 2) p
      hfmap (cubeSphereCollapse 2) rfl
  obtain ⟨a, ha⟩ := hf.2 (g y)
  obtain ⟨k, hk⟩ := liftedCubeLocalClass_generator.2 a
  change k • liftedCubeLocalClass = a at hk
  refine ⟨k, hg.1 ?_⟩
  change g y = g (k • cubeSphereFundamentalClass)
  rw [map_zsmul, ← heq, ← map_zsmul, hk, ha]

variable {X : Type u} [TopologicalSpace X]

theorem sphereHurewicz_three_mul (x : X) (c : integralSingularHomology 3 (liftedHomotopySphere.{u} 2))
    (a b : HomotopyGroup (Fin 3) X x) :
    sphereHurewicz 2 x c (a * b) = sphereHurewicz 2 x c a + sphereHurewicz 2 x c b := by
  obtain ⟨k, hk⟩ := (isSphereHomologyGenerator_iff_forall_exists_zsmul 2 cubeSphereFundamentalClass).mp
    cubeSphereFundamentalClass_isSphereHomologyGenerator c
  exact sphereHurewicz_mul_of_eq_zsmul_cubeSphereFundamentalClass c k hk x a b

end DifferentialGeometry.Topology
end
end
end
-- ====== end DifferentialGeometry/Topology/Homology/CubeSphereGenerator.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/FourSimplexHomotopyRelation.lean ======
section


noncomputable section

open ContinuousMap
open scoped unitInterval

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

theorem map_succAbove_mem_skeleton_of_mem_boundary {n : ℕ} (i : Fin (n + 3))
    {p : coordinateSet ℝ (Fin (n + 2))} (hp : p ∈ boundary (Fin (n + 2))) :
    coordinateMap i.succAbove p ∈ skeleton (Fin (n + 3)) n := by
  obtain ⟨j, hj⟩ := hp
  let s : Finset (Fin (n + 3)) := Finset.univ.erase i
  have hsc : s.card ≤ n + 2 := by simp [s]
  have hps : coordinateMap i.succAbove p ∈ supportFace s := by
    intro k hk
    by_cases hki : k = i
    · subst k
      exact map_succAbove_apply_pivot i p
    · have hkis : k ∈ s := by simp [s, hki]
      exact (hk hkis).elim
  exact mem_skeleton_of_zero_coordinate hsc hps
    (Finset.mem_erase.mpr ⟨Fin.succAbove_ne i j, Finset.mem_univ _⟩)
    ((map_succAbove_apply_image i p j).trans hj)

end DifferentialGeometry.Simplex

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] {x : X}

private def fourSimplexFace (F : C(coordinateSet ℝ (Fin 5), X)) (i : Fin 5) :
    C(coordinateSet ℝ (Fin 4), X) :=
  F.comp ⟨coordinateMap i.succAbove, continuous_coordinateMap i.succAbove⟩

private theorem fourSimplexFace_boundary (F : C(coordinateSet ℝ (Fin 5), X))
    (hF : ∀ p ∈ Simplex.skeleton (Fin 5) 2, F p = x) (i : Fin 5) :
    ∀ p ∈ Simplex.boundary (Fin 4), fourSimplexFace F i p = x := by
  intro p hp
  exact hF _ (Simplex.map_succAbove_mem_skeleton_of_mem_boundary i hp)

private theorem fourSimplexCubeFace_first_one (F : C(coordinateSet ℝ (Fin 5), X))
    (hF : ∀ p ∈ Simplex.skeleton (Fin 5) 2, F p = x) :
    fourSimplexCubeFace F hF 0 1 (Or.inr rfl) =
      Simplex.tetrahedronConeGenLoop (fourSimplexFace F 0) x
        (fourSimplexFace_boundary F hF 0) := by
  ext v
  rw [fourSimplexCubeFace_apply]
  change F (Simplex.fourSimplexJoin (v 2, 1, v 1, v 0)) =
    F (coordinateMap (0 : Fin 5).succAbove (Simplex.tetrahedronCone (v 2, v 1, v 0)))
  rw [Simplex.fourSimplexJoin_second_one]

private theorem fourSimplexCubeFace_first_zero (F : C(coordinateSet ℝ (Fin 5), X))
    (hF : ∀ p ∈ Simplex.skeleton (Fin 5) 2, F p = x) :
    fourSimplexCubeFace F hF 0 0 (Or.inl rfl) =
      Simplex.tetrahedronConeGenLoop (fourSimplexFace F 1) x
        (fourSimplexFace_boundary F hF 1) := by
  ext v
  rw [fourSimplexCubeFace_apply]
  change F (Simplex.fourSimplexJoin (v 2, 0, v 1, v 0)) =
    F (coordinateMap (1 : Fin 5).succAbove (Simplex.tetrahedronCone (v 2, v 1, v 0)))
  rw [Simplex.fourSimplexJoin_second_zero]

private theorem fourSimplexCubeFace_second_one (F : C(coordinateSet ℝ (Fin 5), X))
    (hF : ∀ p ∈ Simplex.skeleton (Fin 5) 2, F p = x) :
    fourSimplexCubeFace F hF 1 1 (Or.inr rfl) =
      Simplex.tetrahedronGenLoop (fourSimplexFace F 2) x
        (fourSimplexFace_boundary F hF 2) := by
  ext v
  rw [fourSimplexCubeFace_apply]
  change F (Simplex.fourSimplexJoin (v 2, v 1, 1, v 0)) =
    F (coordinateMap (2 : Fin 5).succAbove (Simplex.tetrahedronJoin (v 2, v 1, v 0)))
  rw [Simplex.fourSimplexJoin_third_one]

private theorem fourSimplexCubeFace_third_one (F : C(coordinateSet ℝ (Fin 5), X))
    (hF : ∀ p ∈ Simplex.skeleton (Fin 5) 2, F p = x) :
    fourSimplexCubeFace F hF 2 1 (Or.inr rfl) =
      Simplex.tetrahedronGenLoop (fourSimplexFace F 3) x
        (fourSimplexFace_boundary F hF 3) := by
  ext v
  rw [fourSimplexCubeFace_apply]
  change F (Simplex.fourSimplexJoin (v 2, v 1, v 0, 1)) =
    F (coordinateMap (3 : Fin 5).succAbove (Simplex.tetrahedronJoin (v 2, v 1, v 0)))
  rw [Simplex.fourSimplexJoin_fourth_one]

private theorem fourSimplexCubeFace_third_zero (F : C(coordinateSet ℝ (Fin 5), X))
    (hF : ∀ p ∈ Simplex.skeleton (Fin 5) 2, F p = x) :
    fourSimplexCubeFace F hF 2 0 (Or.inl rfl) =
      Simplex.tetrahedronGenLoop (fourSimplexFace F 4) x
        (fourSimplexFace_boundary F hF 4) := by
  ext v
  rw [fourSimplexCubeFace_apply]
  change F (Simplex.fourSimplexJoin (v 2, v 1, v 0, 0)) =
    F (coordinateMap (4 : Fin 5).succAbove (Simplex.tetrahedronJoin (v 2, v 1, v 0)))
  rw [Simplex.fourSimplexJoin_fourth_zero]

private theorem five_face_group_identity {A : Type*} [CommGroup A]
    (a b c d e : A) (h : a⁻¹ * d = b⁻¹ * c * e) : a * c * e = b * d := by
  have h' := congrArg (fun z => a * b * z) h
  calc
    a * c * e = a * b * (b⁻¹ * c * e) := by simp [mul_assoc]
    _ = a * b * (a⁻¹ * d) := h'.symm
    _ = (a * a⁻¹) * (b * d) := by ac_rfl
    _ = b * d := by rw [mul_inv_cancel, one_mul]

theorem tetrahedronGenLoop_fourSimplex_face_relation
    (F : C(coordinateSet ℝ (Fin 5), X))
    (hF : ∀ p ∈ Simplex.skeleton (Fin 5) 2, F p = x) :
    let q : Fin 5 → HomotopyGroup (Fin 3) X x := fun i =>
      ⟦Simplex.tetrahedronGenLoop
        (F.comp ⟨coordinateMap i.succAbove, continuous_coordinateMap i.succAbove⟩) x
        (fun p hp => hF (coordinateMap i.succAbove p)
          (Simplex.map_succAbove_mem_skeleton_of_mem_boundary i hp))⟧
    q 0 * q 2 * q 4 = q 1 * q 3 := by
  let q : Fin 5 → HomotopyGroup (Fin 3) X x := fun i =>
    ⟦Simplex.tetrahedronGenLoop (fourSimplexFace F i) x (fourSimplexFace_boundary F hF i)⟧
  change q 0 * q 2 * q 4 = q 1 * q 3
  have h := homotopyGroup_fourSimplexCubeFace_relation F hF
  dsimp only at h
  rw [fourSimplexCubeFace_first_one, fourSimplexCubeFace_first_zero,
    fourSimplexCubeFace_second_one, fourSimplexCubeFace_third_one,
    fourSimplexCubeFace_third_zero, Simplex.tetrahedronConeGenLoop_class_eq_inv,
    Simplex.tetrahedronConeGenLoop_class_eq_inv] at h
  exact five_face_group_identity (q 0) (q 1) (q 2) (q 3) (q 4) h

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/FourSimplexHomotopyRelation.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/ConeContraction.lean ======
section


noncomputable section

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

theorem vertexContraction_zero_face_eq_simplexCone (n : ℕ) (t : unitInterval)
    (p : coordinateSet ℝ (Fin (n + 1))) :
    vertexContraction (0 : Fin (n + 2)) (t, coordinateMap (0 : Fin (n + 2)).succAbove p) =
      simplexCone n (t, p) := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [vertexContraction_apply, simplexCone_apply_zero, map_succAbove_apply_pivot]
    simp
  · rw [vertexContraction_apply, simplexCone_apply_succ]
    have h := map_succAbove_apply_image (0 : Fin (n + 2)) p j
    simp only [Fin.succAbove_zero] at h ⊢
    rw [h]
    simp [eq_comm]

theorem vertexContraction_zero_face_succ (n : ℕ) (i : Fin (n + 1)) (t : unitInterval)
    (p : coordinateSet ℝ (Fin (n + 1))) :
    vertexContraction (0 : Fin (n + 2)) (t, coordinateMap i.succ.succAbove p) =
      coordinateMap i.succ.succAbove (vertexContraction (0 : Fin (n + 1)) (t, p)) := by
  simpa only [Fin.succ_succAbove_zero] using
    vertexContraction_map i.succ.succAbove (0 : Fin (n + 1)) t p

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/ConeContraction.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/ConeThreeSphereHomotopy.lean ======
section


noncomputable section

open ContinuousMap

namespace DifferentialGeometry.Topology

open CategoryTheory AlgebraicTopology
open Convexity.StdSimplex (coordinateSet coordinateMap coordinateHomeomorph coordinateSingle)
open scoped Simplicial

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
variable (x : X) [Subsingleton (HomotopyGroup (Fin 2) X x)]

private def coneTetrahedronHomotopy (σ : integralSingularSimplex 2 X) :
    ((integralSingularSimplexEquiv 3 X (integralSingularConeTetrahedron x σ)).comp
      ⟨(coordinateHomeomorph ℝ (Fin 4)).symm,
        (coordinateHomeomorph ℝ (Fin 4)).symm.continuous⟩).Homotopy
      (ContinuousMap.const _ x) where
  toContinuousMap := ((integralSingularSimplexEquiv 3 X
    (integralSingularConeTetrahedron x σ)).comp
      ⟨(coordinateHomeomorph ℝ (Fin 4)).symm,
        (coordinateHomeomorph ℝ (Fin 4)).symm.continuous⟩).comp
          (Simplex.vertexContraction (0 : Fin 4))
  map_zero_left p := by simp
  map_one_left p := by
    change integralSingularSimplexEquiv 3 X (integralSingularConeTetrahedron x σ)
      ((coordinateHomeomorph ℝ (Fin 4)).symm
        (Simplex.vertexContraction (0 : Fin 4) (1, p))) = x
    rw [Simplex.vertexContraction_one]
    have h := integralSingularConeTriangleHomotopy_one x σ (coordinateSingle 0)
    simpa only [integralSingularConeTriangleHomotopy, ContinuousMap.comp_apply,
      Simplex.simplexCone_one, ContinuousMap.coe_mk] using h

private theorem coneTetrahedronHomotopy_face_zero (σ : integralSingularSimplex 2 X)
    (t : unitInterval) (p : coordinateSet ℝ (Fin 3)) :
    coneTetrahedronHomotopy x σ (t, coordinateMap (0 : Fin 4).succAbove p) =
      integralSingularConeTriangleHomotopy x σ (t, p) := by
  change integralSingularSimplexEquiv 3 X (integralSingularConeTetrahedron x σ)
    ((coordinateHomeomorph ℝ (Fin 4)).symm
      (Simplex.vertexContraction (0 : Fin 4) (t, coordinateMap (0 : Fin 4).succAbove p))) = _
  rw [Simplex.vertexContraction_zero_face_eq_simplexCone]
  rfl

private theorem coneTetrahedronHomotopy_face_succ (σ : integralSingularSimplex 2 X)
    (i : Fin 3) (t : unitInterval) (p : coordinateSet ℝ (Fin 3)) :
    coneTetrahedronHomotopy x σ (t, coordinateMap i.succ.succAbove p) =
      integralSingularSimplexEquiv 3 X (integralSingularConeTetrahedron x σ)
        ((coordinateHomeomorph ℝ (Fin 4)).symm
          (coordinateMap i.succ.succAbove
            (Simplex.vertexContraction (0 : Fin 3) (t, p)))) := by
  change integralSingularSimplexEquiv 3 X (integralSingularConeTetrahedron x σ)
    ((coordinateHomeomorph ℝ (Fin 4)).symm
      (Simplex.vertexContraction (0 : Fin 4) (t, coordinateMap i.succ.succAbove p))) = _
  rw [Simplex.vertexContraction_zero_face_succ]

theorem integralSingularConeThreeSphereMap_homotopic_tetrahedronSphereMap
    (σ : integralSingularSimplex 3 X) (g : C(coordinateSet ℝ (Fin 4), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 4), g p = x)
    (F : ((integralSingularSimplexEquiv 3 X σ).comp
      ⟨(coordinateHomeomorph ℝ (Fin 4)).symm,
        (coordinateHomeomorph ℝ (Fin 4)).symm.continuous⟩).Homotopy g)
    (hF : ∀ (t : unitInterval) (i : Fin 4) (p : coordinateSet ℝ (Fin 3)),
      F (t, coordinateMap i.succAbove p) =
        integralSingularConeTriangleHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) (t, p)) :
    (integralSingularConeThreeSphereMap x σ).Homotopic
      (Simplex.tetrahedronSphereMap g x hg) := by
  let f : Fin 5 → C(coordinateSet ℝ (Fin 4), X) := fun i =>
    (integralSingularSimplexEquiv 3 X (integralSingularConeThreeFaces x σ i)).comp
      ⟨(coordinateHomeomorph ℝ (Fin 4)).symm,
        (coordinateHomeomorph ℝ (Fin 4)).symm.continuous⟩
  have hf : ∀ (i : Fin 5) (j : Fin 4) (p : coordinateSet ℝ (Fin 3)),
      f i (coordinateMap j.succAbove p) =
        f (i.succAbove j) (coordinateMap (j.predAbove i).succAbove p) := by
    intro i j p
    have h := congrArg (fun a => integralSingularSimplexEquiv 2 X a
      ((coordinateHomeomorph ℝ (Fin 3)).symm p))
      (integralSingularConeThreeFaces_compatible x σ i j)
    change (TopCat.of X).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of X)).δ j (integralSingularConeThreeFaces x σ i))
        ((coordinateHomeomorph ℝ (Fin 3)).symm p) =
      (TopCat.of X).toSSetObjEquiv _
        ((TopCat.toSSet.obj (TopCat.of X)).δ (j.predAbove i)
          (integralSingularConeThreeFaces x σ (i.succAbove j)))
            ((coordinateHomeomorph ℝ (Fin 3)).symm p) at h
    rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply] at h
    have hmap (k : Fin 4) : (coordinateHomeomorph ℝ (Fin 4)).symm
        (coordinateMap k.succAbove p) = Convexity.StdSimplex.map k.succAbove
          ((coordinateHomeomorph ℝ (Fin 3)).symm p) := by
      apply (coordinateHomeomorph ℝ (Fin 4)).injective
      rw [Homeomorph.apply_symm_apply]
      change _ = Convexity.StdSimplex.coordinateEquiv ℝ (Fin 4) _
      rw [Convexity.StdSimplex.coordinateEquiv_map]
      congr 1
    change integralSingularSimplexEquiv 3 X (integralSingularConeThreeFaces x σ i)
        ((coordinateHomeomorph ℝ (Fin 4)).symm (coordinateMap j.succAbove p)) =
      integralSingularSimplexEquiv 3 X (integralSingularConeThreeFaces x σ (i.succAbove j))
        ((coordinateHomeomorph ℝ (Fin 4)).symm
          (coordinateMap (j.predAbove i).succAbove p))
    rw [hmap, hmap]
    exact h
  let H : ∀ i : Fin 5, (f i).Homotopy (Simplex.tetrahedronSphereFaces g x i) :=
    Fin.cases F (fun i => coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ i σ))
  have hH : ∀ (i : Fin 5) (j : Fin 4) (t : unitInterval)
      (p : coordinateSet ℝ (Fin 3)), H i (t, coordinateMap j.succAbove p) =
        H (i.succAbove j) (t, coordinateMap (j.predAbove i).succAbove p) := by
    intro i j t p
    fin_cases i <;> fin_cases j
    · change F (t, coordinateMap (0 : Fin 4).succAbove p) =
        coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)
          (t, coordinateMap (0 : Fin 4).succAbove p)
      rw [coneTetrahedronHomotopy_face_zero]
      exact hF t 0 p
    · change F (t, coordinateMap (1 : Fin 4).succAbove p) =
        coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)
          (t, coordinateMap (0 : Fin 4).succAbove p)
      rw [coneTetrahedronHomotopy_face_zero]
      exact hF t 1 p
    · change F (t, coordinateMap (2 : Fin 4).succAbove p) =
        coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)
          (t, coordinateMap (0 : Fin 4).succAbove p)
      rw [coneTetrahedronHomotopy_face_zero]
      exact hF t 2 p
    · change F (t, coordinateMap (3 : Fin 4).succAbove p) =
        coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ)
          (t, coordinateMap (0 : Fin 4).succAbove p)
      rw [coneTetrahedronHomotopy_face_zero]
      exact hF t 3 p
    · change coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)
        (t, coordinateMap (0 : Fin 4).succAbove p) =
          F (t, coordinateMap (0 : Fin 4).succAbove p)
      rw [coneTetrahedronHomotopy_face_zero]
      exact (hF t 0 p).symm
    · change coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)
        (t, coordinateMap (0 : Fin 3).succ.succAbove p) =
          coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)
            (t, coordinateMap (0 : Fin 3).succ.succAbove p)
      rw [coneTetrahedronHomotopy_face_succ, coneTetrahedronHomotopy_face_succ]
      exact hf 1 1 (Simplex.vertexContraction (0 : Fin 3) (t, p))
    · change coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)
        (t, coordinateMap (1 : Fin 3).succ.succAbove p) =
          coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)
            (t, coordinateMap (0 : Fin 3).succ.succAbove p)
      rw [coneTetrahedronHomotopy_face_succ, coneTetrahedronHomotopy_face_succ]
      exact hf 1 2 (Simplex.vertexContraction (0 : Fin 3) (t, p))
    · change coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)
        (t, coordinateMap (2 : Fin 3).succ.succAbove p) =
          coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ)
            (t, coordinateMap (0 : Fin 3).succ.succAbove p)
      rw [coneTetrahedronHomotopy_face_succ, coneTetrahedronHomotopy_face_succ]
      exact hf 1 3 (Simplex.vertexContraction (0 : Fin 3) (t, p))
    · change coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)
        (t, coordinateMap (0 : Fin 4).succAbove p) =
          F (t, coordinateMap (1 : Fin 4).succAbove p)
      rw [coneTetrahedronHomotopy_face_zero]
      exact (hF t 1 p).symm
    · change coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)
        (t, coordinateMap (0 : Fin 3).succ.succAbove p) =
          coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)
            (t, coordinateMap (0 : Fin 3).succ.succAbove p)
      rw [coneTetrahedronHomotopy_face_succ, coneTetrahedronHomotopy_face_succ]
      exact hf 2 1 (Simplex.vertexContraction (0 : Fin 3) (t, p))
    · change coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)
        (t, coordinateMap (1 : Fin 3).succ.succAbove p) =
          coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)
            (t, coordinateMap (1 : Fin 3).succ.succAbove p)
      rw [coneTetrahedronHomotopy_face_succ, coneTetrahedronHomotopy_face_succ]
      exact hf 2 2 (Simplex.vertexContraction (0 : Fin 3) (t, p))
    · change coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)
        (t, coordinateMap (2 : Fin 3).succ.succAbove p) =
          coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ)
            (t, coordinateMap (1 : Fin 3).succ.succAbove p)
      rw [coneTetrahedronHomotopy_face_succ, coneTetrahedronHomotopy_face_succ]
      exact hf 2 3 (Simplex.vertexContraction (0 : Fin 3) (t, p))
    · change coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)
        (t, coordinateMap (0 : Fin 4).succAbove p) =
          F (t, coordinateMap (2 : Fin 4).succAbove p)
      rw [coneTetrahedronHomotopy_face_zero]
      exact (hF t 2 p).symm
    · change coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)
        (t, coordinateMap (0 : Fin 3).succ.succAbove p) =
          coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)
            (t, coordinateMap (1 : Fin 3).succ.succAbove p)
      rw [coneTetrahedronHomotopy_face_succ, coneTetrahedronHomotopy_face_succ]
      exact hf 3 1 (Simplex.vertexContraction (0 : Fin 3) (t, p))
    · change coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)
        (t, coordinateMap (1 : Fin 3).succ.succAbove p) =
          coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)
            (t, coordinateMap (1 : Fin 3).succ.succAbove p)
      rw [coneTetrahedronHomotopy_face_succ, coneTetrahedronHomotopy_face_succ]
      exact hf 3 2 (Simplex.vertexContraction (0 : Fin 3) (t, p))
    · change coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)
        (t, coordinateMap (2 : Fin 3).succ.succAbove p) =
          coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ)
            (t, coordinateMap (2 : Fin 3).succ.succAbove p)
      rw [coneTetrahedronHomotopy_face_succ, coneTetrahedronHomotopy_face_succ]
      exact hf 3 3 (Simplex.vertexContraction (0 : Fin 3) (t, p))
    · change coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ)
        (t, coordinateMap (0 : Fin 4).succAbove p) =
          F (t, coordinateMap (3 : Fin 4).succAbove p)
      rw [coneTetrahedronHomotopy_face_zero]
      exact (hF t 3 p).symm
    · change coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ)
        (t, coordinateMap (0 : Fin 3).succ.succAbove p) =
          coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)
            (t, coordinateMap (2 : Fin 3).succ.succAbove p)
      rw [coneTetrahedronHomotopy_face_succ, coneTetrahedronHomotopy_face_succ]
      exact hf 4 1 (Simplex.vertexContraction (0 : Fin 3) (t, p))
    · change coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ)
        (t, coordinateMap (1 : Fin 3).succ.succAbove p) =
          coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)
            (t, coordinateMap (2 : Fin 3).succ.succAbove p)
      rw [coneTetrahedronHomotopy_face_succ, coneTetrahedronHomotopy_face_succ]
      exact hf 4 2 (Simplex.vertexContraction (0 : Fin 3) (t, p))
    · change coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ)
        (t, coordinateMap (2 : Fin 3).succ.succAbove p) =
          coneTetrahedronHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)
            (t, coordinateMap (2 : Fin 3).succ.succAbove p)
      rw [coneTetrahedronHomotopy_face_succ, coneTetrahedronHomotopy_face_succ]
      exact hf 4 3 (Simplex.vertexContraction (0 : Fin 3) (t, p))
  let B := Simplex.boundaryHomotopy hf (Simplex.tetrahedronSphereFaces_compatible g x hg) H hH
  exact ⟨B.comp (ContinuousMap.Homotopy.refl
    ⟨(Simplex.stdSimplexNormedBoundarySphereHomeomorph
      (EuclideanSpace.equiv (Fin 4) ℝ).symm).symm,
      (Simplex.stdSimplexNormedBoundarySphereHomeomorph
        (EuclideanSpace.equiv (Fin 4) ℝ).symm).symm.continuous⟩)⟩

theorem integralSingularConeThreeSphereMap_free_class_eq_tetrahedronSphereMap
    (σ : integralSingularSimplex 3 X) (g : C(coordinateSet ℝ (Fin 4), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 4), g p = x)
    (F : ((integralSingularSimplexEquiv 3 X σ).comp
      ⟨(coordinateHomeomorph ℝ (Fin 4)).symm,
        (coordinateHomeomorph ℝ (Fin 4)).symm.continuous⟩).Homotopy g)
    (hF : ∀ (t : unitInterval) (i : Fin 4) (p : coordinateSet ℝ (Fin 3)),
      F (t, coordinateMap i.succAbove p) =
        integralSingularConeTriangleHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) (t, p)) :
    (homotopyGroupFreeSphereEquiv 2 x).symm
      (ZerothHomotopy.mk (integralSingularConeThreeSphereMap x σ)) =
      (homotopyGroupFreeSphereEquiv 2 x).symm
        (ZerothHomotopy.mk (Simplex.tetrahedronSphereMap g x hg)) := by
  apply congrArg (homotopyGroupFreeSphereEquiv 2 x).symm
  exact Quotient.sound ((homotopic_iff_joined _ _).mp
    (integralSingularConeThreeSphereMap_homotopic_tetrahedronSphereMap x σ g hg F hF))

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/ConeThreeSphereHomotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/FourSimplexTerminalFaces.lean ======
section


noncomputable section

namespace DifferentialGeometry.Topology

open CategoryTheory AlgebraicTopology ContinuousMap
open Convexity.StdSimplex (coordinateSet coordinateMap continuous_coordinateMap
  coordinateEquiv coordinateHomeomorph coordinateEquiv_map coordinateMap_comp_apply)
open scoped Simplicial

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
variable (x : X) [Subsingleton (HomotopyGroup (Fin 2) X x)]

theorem exists_fourSimplex_cone_terminal_faces
    (τ : integralSingularSimplex 4 X) :
    ∃ g : C(coordinateSet ℝ (Fin 5), X),
      ((integralSingularSimplexEquiv 4 X τ).comp
        ⟨(coordinateHomeomorph ℝ (Fin 5)).symm,
          (coordinateHomeomorph ℝ (Fin 5)).symm.continuous⟩).Homotopic g ∧
      (∀ p : Simplex.skeleton (Fin 5) 2, g p.val = x) ∧
      ∀ i : Fin 5,
        ∃ hgi : ∀ p ∈ Simplex.boundary (Fin 4),
          (g.comp ⟨coordinateMap i.succAbove, continuous_coordinateMap i.succAbove⟩) p = x,
          (integralSingularConeThreeSphereMap x ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)).Homotopic
            (Simplex.tetrahedronSphereMap
              (g.comp ⟨coordinateMap i.succAbove, continuous_coordinateMap i.succAbove⟩) x hgi) := by
  classical
  obtain ⟨F, hF0, hFs, hFskel⟩ := exists_fourSimplex_cone_triangle_homotopy x τ
  have htrace (i : Fin 5) (j : Fin 4) (t : unitInterval) (p : coordinateSet ℝ (Fin 3)) :
      F (t, coordinateMap i.succAbove (coordinateMap j.succAbove p)) =
        integralSingularConeTriangleHomotopy x
          ((TopCat.toSSet.obj (TopCat.of X)).δ j
            ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)) (t, p) := by
    let f : Fin 3 → Fin 5 := i.succAbove ∘ j.succAbove
    have hf : StrictMono f := (Fin.strictMono_succAbove i).comp (Fin.strictMono_succAbove j)
    let s : Finset (Fin 5) := Finset.univ.image f
    have hs : s.card = 3 := by
      rw [Finset.card_image_of_injective _ hf.injective]
      rfl
    have he : f = s.orderEmbOfFin hs :=
      Finset.orderEmbOfFin_unique hs (fun k => Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩) hf
    have h := hFs s hs t p
    rw [← he] at h
    have hsimplex : (integralSingularSimplexEquiv 2 X).symm
        ((integralSingularSimplexEquiv 4 X τ).comp
          ⟨Convexity.StdSimplex.map f, Convexity.StdSimplex.continuous_map ℝ f⟩) =
        (TopCat.toSSet.obj (TopCat.of X)).δ j
          ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) := by
      apply (integralSingularSimplexEquiv 2 X).injective
      rw [Equiv.apply_symm_apply]
      ext q
      change integralSingularSimplexEquiv 4 X τ (Convexity.StdSimplex.map f q) =
        (TopCat.of X).toSSetObjEquiv _
          ((TopCat.toSSet.obj (TopCat.of X)).δ j
            ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)) q
      rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply]
      change integralSingularSimplexEquiv 4 X τ (Convexity.StdSimplex.map f q) =
        integralSingularSimplexEquiv 4 X τ
          (Convexity.StdSimplex.map i.succAbove (Convexity.StdSimplex.map j.succAbove q))
      congr 1
      apply (coordinateEquiv ℝ (Fin 5)).injective
      rw [coordinateEquiv_map, coordinateEquiv_map, coordinateEquiv_map,
        coordinateMap_comp_apply]
    rw [hsimplex] at h
    simpa only [coordinateMap_comp_apply] using h
  let g : C(coordinateSet ℝ (Fin 5), X) := ⟨fun p => F (1, p), by fun_prop⟩
  let H : ((integralSingularSimplexEquiv 4 X τ).comp
      ⟨(coordinateHomeomorph ℝ (Fin 5)).symm,
        (coordinateHomeomorph ℝ (Fin 5)).symm.continuous⟩).Homotopy g :=
    { toContinuousMap := F
      map_zero_left := hF0
      map_one_left := fun _ => rfl }
  refine ⟨g, ⟨H⟩, hFskel, ?_⟩
  intro i
  let gi : C(coordinateSet ℝ (Fin 4), X) :=
    g.comp ⟨coordinateMap i.succAbove, continuous_coordinateMap i.succAbove⟩
  have hgi : ∀ p ∈ Simplex.boundary (Fin 4), gi p = x := by
    intro p hp
    obtain ⟨j, hj⟩ := hp
    let q := Simplex.faceDelete j ⟨p, hj⟩
    have hq : coordinateMap j.succAbove q = p :=
      congrArg Subtype.val (Simplex.faceInsert_faceDelete j ⟨p, hj⟩)
    change F (1, coordinateMap i.succAbove p) = x
    rw [← hq, htrace, integralSingularConeTriangleHomotopy_one]
  let Hi : ((integralSingularSimplexEquiv 3 X
      ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)).comp
        ⟨(coordinateHomeomorph ℝ (Fin 4)).symm,
          (coordinateHomeomorph ℝ (Fin 4)).symm.continuous⟩).Homotopy gi :=
    { toContinuousMap := ⟨fun z => F (z.1, coordinateMap i.succAbove z.2),
        F.continuous.comp (continuous_fst.prodMk
          ((continuous_coordinateMap i.succAbove).comp continuous_snd))⟩
      map_zero_left := by
        intro p
        change F (0, coordinateMap i.succAbove p) = _
        rw [hF0]
        obtain ⟨p, rfl⟩ := (coordinateHomeomorph ℝ (Fin 4)).surjective p
        change integralSingularSimplexEquiv 4 X τ
            ((coordinateEquiv ℝ (Fin 5)).symm
              (coordinateMap i.succAbove (coordinateEquiv ℝ (Fin 4) p))) =
          (TopCat.of X).toSSetObjEquiv _ ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)
            ((coordinateHomeomorph ℝ (Fin 4)).symm (coordinateHomeomorph ℝ (Fin 4) p))
        rw [← coordinateEquiv_map, Equiv.symm_apply_apply, Homeomorph.symm_apply_apply,
          TopCat.toSSetObjEquiv_δ_apply]
        rfl
      map_one_left := fun _ => rfl }
  exact ⟨hgi, integralSingularConeThreeSphereMap_homotopic_tetrahedronSphereMap x
    ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) gi hgi Hi (fun t j p => htrace i j t p)⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/FourSimplexTerminalFaces.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/ConeThreeSpherePairing.lean ======
section


noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap
open scoped Simplicial

namespace DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
variable (x : X) [hpi : Subsingleton (HomotopyGroup (Fin 2) X x)]

def integralSingularConeThreeSphereClass (σ : integralSingularSimplex 3 X) :
    HomotopyGroup (Fin 3) X x :=
  (homotopyGroupFreeSphereEquiv 2 x).symm
    (ZerothHomotopy.mk (integralSingularConeThreeSphereMap x σ))

def integralSingularConeThreeSpherePairing :
    (integralSingularChains X).X 3 →ₗ[ℤ] Additive (HomotopyGroup (Fin 3) X x) :=
  (integralSingularChainBasis 3 X).constr ℕ
    (fun σ => Additive.ofMul (integralSingularConeThreeSphereClass x σ))

theorem integralSingularConeThreeSpherePairing_simplex (σ : integralSingularSimplex 3 X) :
    integralSingularConeThreeSpherePairing x (integralSimplexChain 3 σ) =
      Additive.ofMul (integralSingularConeThreeSphereClass x σ) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 3 X).constr_basis ℕ _ σ

variable
    (hfaces : ∀ τ : integralSingularSimplex 4 X,
      integralSingularConeThreeSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
        integralSingularConeThreeSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
        integralSingularConeThreeSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 4 τ) =
      integralSingularConeThreeSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) *
        integralSingularConeThreeSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 τ))

include hfaces

theorem integralSingularConeThreeSpherePairing_boundary (b : (integralSingularChains X).X 4) :
    integralSingularConeThreeSpherePairing x ((integralSingularChains X).d 4 3 b) = 0 := by
  have heq : (integralSingularConeThreeSpherePairing x).comp
      ((integralSingularChains X).d 4 3).hom = 0 := by
    apply (integralSingularChainBasis 4 X).ext
    intro τ
    simp only [LinearMap.comp_apply, integralSingularChainBasis_apply, LinearMap.zero_apply]
    rw [integralSimplexChain_boundary, map_sum]
    simp only [map_zsmul, integralSingularConeThreeSpherePairing_simplex]
    rw [Fin.sum_univ_succ, Fin.sum_univ_four]
    norm_num
    have h := congrArg Additive.ofMul (hfaces τ)
    change Additive.ofMul (integralSingularConeThreeSphereClass x
        ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ)) +
      Additive.ofMul (integralSingularConeThreeSphereClass x
        ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ)) +
      Additive.ofMul (integralSingularConeThreeSphereClass x
        ((TopCat.toSSet.obj (TopCat.of X)).δ 4 τ)) =
      Additive.ofMul (integralSingularConeThreeSphereClass x
        ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ)) +
      Additive.ofMul (integralSingularConeThreeSphereClass x
        ((TopCat.toSSet.obj (TopCat.of X)).δ 3 τ)) at h
    have halg {A : Type u} [AddCommGroup A] (a b c d e : A)
        (heq : a + c + e = b + d) : a + (-b + c + -d + e) = 0 := by
      have hz := sub_eq_zero.mpr heq
      convert hz using 1
      abel
    exact halg _ _ _ _ _ h
  exact LinearMap.congr_fun heq b

private theorem integralSingularConeThreeSpherePairing_range_le_ker :
    LinearMap.range (integralSingularBoundaryToCycles 2 X) ≤
      ((integralSingularConeThreeSpherePairing x).comp
        (Submodule.subtype (integralSingularCycles 2 X))).ker := by
  rw [LinearMap.range_le_ker_iff]
  apply LinearMap.ext
  intro b
  rw [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    integralSingularBoundaryToCycles_coe, integralSingularConeThreeSpherePairing_boundary x hfaces]

def integralSingularConeThreeSphereHomologyPairing :
    integralSingularHomology 3 X →+ Additive (HomotopyGroup (Fin 3) X x) :=
  AddMonoidHom.mk' (fun y =>
    (Submodule.liftQ (LinearMap.range (integralSingularBoundaryToCycles 2 X))
      ((integralSingularConeThreeSpherePairing x).comp (integralSingularCycles 2 X).subtype)
      (integralSingularConeThreeSpherePairing_range_le_ker x hfaces))
        ((integralSingularHomologyCycleEquiv 2 X) y)) (by
          intro y₁ y₂
          rw [map_add, map_add])

theorem integralSingularConeThreeSphereHomologyPairing_cycle (z : integralSingularCycles 2 X) :
    integralSingularConeThreeSphereHomologyPairing x hfaces (integralSingularCycleClass 2 X z) =
      integralSingularConeThreeSpherePairing x z.val := by
  change (Submodule.liftQ (LinearMap.range (integralSingularBoundaryToCycles 2 X))
      ((integralSingularConeThreeSpherePairing x).comp (integralSingularCycles 2 X).subtype)
      (integralSingularConeThreeSpherePairing_range_le_ker x hfaces))
      ((integralSingularHomologyCycleEquiv 2 X) (integralSingularCycleClass 2 X z)) = _
  rw [integralSingularCycleClass, AddEquiv.apply_symm_apply, Submodule.liftQ_apply,
    LinearMap.comp_apply, Submodule.subtype_apply]

omit hfaces in
theorem sphereHurewicz_integralSingularConeThreeSphereClass (σ : integralSingularSimplex 3 X) :
    sphereHurewicz 2 x (simplexBoundarySphereClass.{u} 2)
      (integralSingularConeThreeSphereClass x σ) =
        integralSingularCycleClass 2 X
          (integralSingularThreeCycleProjection x (integralSimplexChain 3 σ)) := by
  change freeSphereHomologyImage 2 (simplexBoundarySphereClass.{u} 2)
    ((homotopyGroupFreeSphereEquiv 2 x) ((homotopyGroupFreeSphereEquiv 2 x).symm
      (ZerothHomotopy.mk (integralSingularConeThreeSphereMap x σ)))) = _
  rw [Equiv.apply_symm_apply, integralSingularConeThreeSphereMap_simplexBoundarySphereClass]

omit hpi hfaces in
private def sphereHurewiczThreeLinearMap
    (c : integralSingularHomology 3 (liftedHomotopySphere.{u} 2)) :
    Additive (HomotopyGroup (Fin 3) X x) →ₗ[ℤ] integralSingularHomology 3 X where
  toFun a := sphereHurewicz 2 x c a.toMul
  map_add' a b := sphereHurewicz_three_mul x c a.toMul b.toMul
  map_smul' k a :=
    map_intCast_smul
      (AddMonoidHom.mk' (fun b : Additive (HomotopyGroup (Fin 3) X x) =>
        sphereHurewicz 2 x c b.toMul)
        (fun b d => sphereHurewicz_three_mul x c b.toMul d.toMul)) ℤ ℤ k a

omit hfaces in
private theorem sphereHurewicz_integralSingularConeThreeSpherePairing
    (b : (integralSingularChains X).X 3) :
    sphereHurewicz 2 x (simplexBoundarySphereClass.{u} 2)
      (integralSingularConeThreeSpherePairing x b).toMul =
        integralSingularCycleClass 2 X (integralSingularThreeCycleProjection x b) := by
  have heq : (sphereHurewiczThreeLinearMap x (simplexBoundarySphereClass.{u} 2)).comp
      (integralSingularConeThreeSpherePairing x) =
        (integralSingularCycleClassLinearMap 2 X).comp
          (integralSingularThreeCycleProjection x) := by
    apply (integralSingularChainBasis 3 X).ext
    intro σ
    simp only [LinearMap.comp_apply, integralSingularChainBasis_apply,
      integralSingularConeThreeSpherePairing_simplex, integralSingularCycleClassLinearMap_apply]
    exact sphereHurewicz_integralSingularConeThreeSphereClass x σ
  exact LinearMap.congr_fun heq b

theorem sphereHurewicz_integralSingularConeThreeSphereHomologyPairing
    (y : integralSingularHomology 3 X) :
    sphereHurewicz 2 x (simplexBoundarySphereClass.{u} 2)
      (integralSingularConeThreeSphereHomologyPairing x hfaces y).toMul = y := by
  obtain ⟨z, rfl⟩ := integralSingularCycleClass_surjective 2 X y
  rw [integralSingularConeThreeSphereHomologyPairing_cycle,
    sphereHurewicz_integralSingularConeThreeSpherePairing, integralSingularThreeCycleProjection_cycle]

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/ConeThreeSpherePairing.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/TetrahedronSpherePairing.lean ======
section


noncomputable section

open ContinuousMap

namespace DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

def integralSingularTetrahedronSphereClass (x : X) [Subsingleton (HomotopyGroup (Fin 2) X x)]
    (σ : integralSingularSimplex 3 X) :
    HomotopyGroup (Fin 3) X x :=
  Function.invFun
    (homotopyGroupSpherePrecompose 2 x Simplex.tetrahedronSphereCollapse)
    (integralSingularConeThreeSphereClass x σ)

theorem homotopyGroupSpherePrecompose_integralSingularTetrahedronSphereClass
    (x : X) [Subsingleton (HomotopyGroup (Fin 2) X x)]
    (σ : integralSingularSimplex 3 X) :
    homotopyGroupSpherePrecompose 2 x Simplex.tetrahedronSphereCollapse
      (integralSingularTetrahedronSphereClass x σ) =
        integralSingularConeThreeSphereClass x σ :=
  Function.rightInverse_invFun
    (Simplex.homotopyGroupSpherePrecompose_tetrahedronSphereCollapse_bijective x).surjective _

theorem integralSingularTetrahedronSphereClass_eq_tetrahedronGenLoop
    (x : X) [Subsingleton (HomotopyGroup (Fin 2) X x)]
    (σ : integralSingularSimplex 3 X)
    (g : C(Convexity.StdSimplex.coordinateSet ℝ (Fin 4), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 4), g p = x)
    (h : (integralSingularConeThreeSphereMap x σ).Homotopic
      (Simplex.tetrahedronSphereMap g x hg)) :
    integralSingularTetrahedronSphereClass x σ =
      (⟦Simplex.tetrahedronGenLoop g x hg⟧ : HomotopyGroup (Fin 3) X x) := by
  apply (Simplex.homotopyGroupSpherePrecompose_tetrahedronSphereCollapse_bijective x).injective
  rw [homotopyGroupSpherePrecompose_integralSingularTetrahedronSphereClass,
    ← Simplex.tetrahedronSphereMap_class_eq_precompose]
  apply congrArg (homotopyGroupFreeSphereEquiv 2 x).symm
  exact Quotient.sound ((homotopic_iff_joined _ _).mp h)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/TetrahedronSpherePairing.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/TetrahedronSphereRelation.lean ======
section


noncomputable section

namespace DifferentialGeometry.Topology

open CategoryTheory AlgebraicTopology
open scoped Simplicial

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

theorem integralSingularTetrahedronSphereClass_face_relation
    (x : X) [Subsingleton (HomotopyGroup (Fin 2) X x)]
    (τ : integralSingularSimplex 4 X) :
    integralSingularTetrahedronSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
      integralSingularTetrahedronSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
      integralSingularTetrahedronSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 4 τ) =
    integralSingularTetrahedronSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) *
      integralSingularTetrahedronSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 τ) := by
  obtain ⟨g, _, hskel, hfaces⟩ := exists_fourSimplex_cone_terminal_faces x τ
  have hg : ∀ p ∈ Simplex.skeleton (Fin 5) 2, g p = x := fun p hp => hskel ⟨p, hp⟩
  have heq (i : Fin 5) := integralSingularTetrahedronSphereClass_eq_tetrahedronGenLoop x
    ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)
    (g.comp ⟨Convexity.StdSimplex.coordinateMap i.succAbove,
      Convexity.StdSimplex.continuous_coordinateMap i.succAbove⟩)
    (fun p hp => hg _ (Simplex.map_succAbove_mem_skeleton_of_mem_boundary i hp))
    (hfaces i).choose_spec
  rw [heq 0, heq 2, heq 4, heq 1, heq 3]
  exact tetrahedronGenLoop_fourSimplex_face_relation g hg

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/TetrahedronSphereRelation.lean ======
