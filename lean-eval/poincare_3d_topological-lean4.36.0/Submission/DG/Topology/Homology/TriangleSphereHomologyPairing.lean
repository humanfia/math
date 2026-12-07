-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Simplex/TriangleSphereCollapse.lean, DifferentialGeometry/Topology/Homology/TriangleSpherePairing.lean, DifferentialGeometry/Topology/Homology/TerminalTetrahedronFaces.lean, DifferentialGeometry/Topology/Homology/TriangleSphereRelation.lean, DifferentialGeometry/Topology/Homology/TriangleSphereHomologyPairing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Homotopy.Equiv
import Submission.DG.Topology.Homology.ConeSphereHomotopy
import Submission.DG.Topology.Simplex.TriangleGenLoop
import Submission.DG.Topology.Simplex.TriangleCubeSphere
import Submission.DG.Topology.Homotopy.SpherePrecomposition
import Submission.DG.Topology.Simplex.VertexContraction
import Submission.DG.Topology.Simplex.HomotopyExtension
import Submission.DG.Topology.Homotopy.SphereNaturality
import Submission.DG.Topology.Homology.ConeSpherePairing
import Submission.DG.Topology.Homology.TetrahedronConeHomotopy
import Submission.DG.Topology.Simplex.TetrahedronOneSkeleton
import Submission.DG.Topology.Simplex.TetrahedronHomotopyRelation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Simplex/TriangleSphereCollapse.lean ======
section


noncomputable section

open ContinuousMap
open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem triangleSphereMap_natural (g : C(coordinateSet ℝ (Fin 3), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 3), g p = x) (f : C(X, Y)) :
    triangleSphereMap (f.comp g) (f x) (fun p hp => congrArg f (hg p hp)) =
      f.comp (triangleSphereMap g x hg) := by
  ext z
  obtain ⟨p, rfl⟩ := (stdSimplexNormedBoundarySphereHomeomorph
    (EuclideanSpace.equiv (Fin 3) ℝ).symm).surjective z
  obtain ⟨i, hi⟩ := p.property
  let q := faceDelete i ⟨p.val, hi⟩
  have he : p = ⟨coordinateMap i.succAbove q,
      ⟨i, map_succAbove_apply_pivot i q⟩⟩ := by
    apply Subtype.ext
    exact (congrArg Subtype.val (faceInsert_faceDelete i ⟨p.val, hi⟩)).symm
  rw [he]
  change boundarySphereDesc _ _ _ = f (boundarySphereDesc _ _ _)
  rw [boundarySphereDesc_face, boundarySphereDesc_face]
  fin_cases i <;> rfl


theorem genLoopSphereHomeomorph_triangleGenLoop_comp (g : C(coordinateSet ℝ (Fin 3), X))
    (x : X) (hg : ∀ p ∈ boundary (Fin 3), g p = x) :
    (Topology.genLoopSphereHomeomorph 1 x (triangleGenLoop g x hg)).val.comp
      triangleCubeSphereMap = g := by
  ext p
  obtain ⟨q, rfl⟩ := triangleJoin_surjective p
  rw [ContinuousMap.comp_apply, triangleCubeSphereMap_triangleJoin,
    Topology.genLoopSphereHomeomorph_projection]
  rfl

def triangleSphereCollapse :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  triangleSphereMap triangleCubeSphereMap (Topology.cubeSphereBasepoint 1)
    triangleCubeSphereMap_boundary

theorem triangleSphereMap_eq_comp_triangleSphereCollapse
    (g : C(coordinateSet ℝ (Fin 3), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 3), g p = x) :
    triangleSphereMap g x hg =
      (Topology.genLoopSphereHomeomorph 1 x (triangleGenLoop g x hg)).val.comp
        triangleSphereCollapse := by
  let f := (Topology.genLoopSphereHomeomorph 1 x (triangleGenLoop g x hg)).val
  have hfg : f.comp triangleCubeSphereMap = g :=
    genLoopSphereHomeomorph_triangleGenLoop_comp g x hg
  have hfx : f (Topology.cubeSphereBasepoint 1) = x :=
    (Topology.genLoopSphereHomeomorph 1 x (triangleGenLoop g x hg)).property
  have h := triangleSphereMap_natural triangleCubeSphereMap (Topology.cubeSphereBasepoint 1)
    triangleCubeSphereMap_boundary f
  simpa only [hfg, hfx, triangleSphereCollapse] using h

end DifferentialGeometry.Simplex

namespace DifferentialGeometry.Simplex

private def inactiveDisk : Set (boundary (Fin 4)) :=
  {p | ∃ j : Fin 4, j ≠ 0 ∧ p.val.val j = 0}

private theorem vertexContraction_mem_inactiveDisk (t : unitInterval) (q : inactiveDisk) :
    ∃ j : Fin 4, j ≠ 0 ∧ (vertexContraction (0 : Fin 4) (t, q.1.1)).val j = 0 := by
  obtain ⟨j, hj, hz⟩ := q.2
  refine ⟨j, hj, ?_⟩
  rw [vertexContraction_apply]
  simp [hz, Ne.symm hj]

private def inactiveDiskContraction :
    C(unitInterval × inactiveDisk, inactiveDisk) where
  toFun z :=
    ⟨⟨vertexContraction (0 : Fin 4) (z.1, z.2.1.1), by
      obtain ⟨j, hj, hz⟩ := vertexContraction_mem_inactiveDisk z.1 z.2
      exact ⟨j, hz⟩⟩, vertexContraction_mem_inactiveDisk z.1 z.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (vertexContraction (I := Fin 4) (0 : Fin 4)).continuous.comp
      (continuous_fst.prodMk
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))

private theorem inactiveDiskContraction_apply (t : unitInterval) (q : inactiveDisk) :
    (inactiveDiskContraction (t, q)).val.val = vertexContraction (0 : Fin 4) (t, q.1.1) :=
  rfl

private def inactiveVertex0 : inactiveDisk :=
  ⟨⟨coordinateSingle (S := ℝ) (0 : Fin 4), by
    exact ⟨1, by simp⟩⟩, by
    exact ⟨1, by decide, by simp⟩⟩

private theorem inactiveDiskContraction_zero (q : inactiveDisk) :
    inactiveDiskContraction (0, q) = q := by
  apply Subtype.ext
  apply Subtype.ext
  exact vertexContraction_zero (0 : Fin 4) q.1.1

private theorem inactiveDiskContraction_one (q : inactiveDisk) :
    inactiveDiskContraction (1, q) = inactiveVertex0 := by
  apply Subtype.ext
  apply Subtype.ext
  exact vertexContraction_one (0 : Fin 4) q.1.1

private theorem inactiveDiskContraction_vertex (t : unitInterval) :
    inactiveDiskContraction (t, inactiveVertex0) = inactiveVertex0 := by
  apply Subtype.ext
  apply Subtype.ext
  exact vertexContraction_vertex (0 : Fin 4) t

private def boundaryTriangleToInactive :
    C(boundary (Fin 3), inactiveDisk) where
  toFun q :=
    ⟨⟨coordinateMap (0 : Fin 4).succAbove q.1,
      ⟨0, map_succAbove_apply_pivot (0 : Fin 4) q.1⟩⟩, by
      obtain ⟨j, hz⟩ := q.2
      refine ⟨(0 : Fin 4).succAbove j, Fin.succAbove_ne _ _, ?_⟩
      rw [map_succAbove_apply_image]
      exact hz⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_coordinateMap (0 : Fin 4).succAbove).comp continuous_subtype_val

private def inactiveDiskBoundaryInclusion :
    C(inactiveDisk, boundary (Fin 4)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private def boundaryTriangleContraction :
    C(unitInterval × boundary (Fin 3), boundary (Fin 4)) :=
  inactiveDiskBoundaryInclusion.comp
    (inactiveDiskContraction.comp
      (ContinuousMap.prodMap (ContinuousMap.id unitInterval) boundaryTriangleToInactive))

private theorem boundaryTriangleContraction_apply (t : unitInterval) (q : boundary (Fin 3)) :
    (boundaryTriangleContraction (t, q)).val =
      vertexContraction (0 : Fin 4) (t, coordinateMap (0 : Fin 4).succAbove q.val) :=
  rfl

private theorem boundaryTriangleContraction_mem_inactiveDisk
    (t : unitInterval) (q : boundary (Fin 3)) :
    boundaryTriangleContraction (t, q) ∈ inactiveDisk :=
  (inactiveDiskContraction (t, boundaryTriangleToInactive q)).property

private theorem boundaryTriangleContraction_zero (q : boundary (Fin 3)) :
    boundaryTriangleContraction (0, q) =
      ⟨coordinateMap (0 : Fin 4).succAbove q.1,
        ⟨0, map_succAbove_apply_pivot (0 : Fin 4) q.1⟩⟩ := by
  apply Subtype.ext
  exact vertexContraction_zero (0 : Fin 4) _

private theorem boundaryTriangleContraction_one (q : boundary (Fin 3)) :
    boundaryTriangleContraction (1, q) = inactiveVertex0.val := by
  apply Subtype.ext
  exact vertexContraction_one (0 : Fin 4) _

private def tetrahedronFaceInclusion (i : Fin 4) :
    C(coordinateSet ℝ (Fin 3), boundary (Fin 4)) where
  toFun p := ⟨coordinateMap i.succAbove p, ⟨i, map_succAbove_apply_pivot i p⟩⟩
  continuous_toFun := (continuous_coordinateMap i.succAbove).subtype_mk _

private def inactiveFaceInclusion (i : Fin 4) (hi : i ≠ 0) :
    C(coordinateSet ℝ (Fin 3), inactiveDisk) where
  toFun p := ⟨tetrahedronFaceInclusion i p, ⟨i, hi, map_succAbove_apply_pivot i p⟩⟩
  continuous_toFun := (tetrahedronFaceInclusion i).continuous.subtype_mk _

private def inactiveFaceContraction (i : Fin 4) (hi : i ≠ 0) :
    C(unitInterval × coordinateSet ℝ (Fin 3), boundary (Fin 4)) :=
  inactiveDiskBoundaryInclusion.comp
    (inactiveDiskContraction.comp
      (ContinuousMap.prodMap (ContinuousMap.id unitInterval) (inactiveFaceInclusion i hi)))

private theorem exists_boundaryHomotopy_contraction_inactiveDisk :
    ∃ K : C(unitInterval × boundary (Fin 4), boundary (Fin 4)),
      (∀ p, K (0, p) = p) ∧
      (∀ (t : unitInterval) (p : boundary (Fin 4)), p ∈ inactiveDisk →
        (K (t, p)).val = vertexContraction (0 : Fin 4) (t, p.val)) := by
  classical
  obtain ⟨F, hF, hside⟩ := exists_continuous_homotopy_extension 2
    (tetrahedronFaceInclusion 0) boundaryTriangleContraction boundaryTriangleContraction_zero
  let L (i : Fin 4) : C(unitInterval × coordinateSet ℝ (Fin 3), boundary (Fin 4)) :=
    if hi : i = 0 then F else inactiveFaceContraction i hi
  have hL (i : Fin 4) (j : Fin 3) (t : unitInterval)
      (p : coordinateSet ℝ (Fin 2)) :
      (L i (t, coordinateMap j.succAbove p)).val =
        vertexContraction (0 : Fin 4)
          (t, coordinateMap i.succAbove (coordinateMap j.succAbove p)) := by
    by_cases hi : i = 0
    · subst i
      simp only [L, dite_eq_left rfl]
      exact congrArg Subtype.val (hside t
        ⟨coordinateMap j.succAbove p, ⟨j, map_succAbove_apply_pivot j p⟩⟩)
    · simp only [L, dite_eq_right hi]
      rfl
  have hfaces (i : Fin 4) (j : Fin 3) (t : unitInterval)
      (p : coordinateSet ℝ (Fin 2)) :
      L i (t, coordinateMap j.succAbove p) =
        L (i.succAbove j) (t, coordinateMap (j.predAbove i).succAbove p) := by
    apply Subtype.ext
    rw [hL, hL]
    congr 2
    rw [coordinateMap_comp_apply, coordinateMap_comp_apply]
    congr 1
    funext k
    exact (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm
  let G (i : Fin 4) : C(coordinateSet ℝ (Fin 3), C(unitInterval, boundary (Fin 4))) :=
    ((L i).comp ContinuousMap.prodSwap).curry
  have hG (i : Fin 4) (j : Fin 3) (p : coordinateSet ℝ (Fin 2)) :
      G i (coordinateMap j.succAbove p) =
        G (i.succAbove j) (coordinateMap (j.predAbove i).succAbove p) := by
    apply ContinuousMap.ext
    intro t
    exact hfaces i j t p
  let K : C(unitInterval × boundary (Fin 4), boundary (Fin 4)) :=
    (boundaryDesc G hG).uncurry.comp ContinuousMap.prodSwap
  have hK (i : Fin 4) (t : unitInterval) (p : coordinateSet ℝ (Fin 3)) :
      K (t, tetrahedronFaceInclusion i p) = L i (t, p) := by
    change boundaryDesc G hG ⟨coordinateMap i.succAbove p,
      ⟨i, map_succAbove_apply_pivot i p⟩⟩ t = L i (t, p)
    rw [boundaryDesc_face]
    rfl
  refine ⟨K, ?_, ?_⟩
  · intro p
    obtain ⟨i, hi⟩ := p.property
    let q := faceDelete i ⟨p.val, hi⟩
    have hq : tetrahedronFaceInclusion i q = p := by
      apply Subtype.ext
      change coordinateMap i.succAbove q = p.val
      exact congrArg (fun r : face i => r.val) (faceInsert_faceDelete i ⟨p.val, hi⟩)
    rw [← hq, hK]
    by_cases hi0 : i = 0
    · subst i
      exact hF q
    · simp only [L, dite_eq_right hi0]
      apply Subtype.ext
      exact vertexContraction_zero (0 : Fin 4) _
  · intro t p hp
    obtain ⟨i, hi0, hi⟩ := hp
    let q := faceDelete i ⟨p.val, hi⟩
    have hq : tetrahedronFaceInclusion i q = p := by
      apply Subtype.ext
      change coordinateMap i.succAbove q = p.val
      exact congrArg (fun r : face i => r.val) (faceInsert_faceDelete i ⟨p.val, hi⟩)
    rw [← hq, hK]
    simp only [L, dite_eq_right hi0]
    rfl

private theorem exists_boundaryHomotopy_preserves_inactiveDisk :
    ∃ K : C(unitInterval × boundary (Fin 4), boundary (Fin 4)),
      (∀ p, K (0, p) = p) ∧
      (∀ p ∈ inactiveDisk, K (1, p) = inactiveVertex0.val) ∧
      ∀ (t : unitInterval) p, p ∈ inactiveDisk → K (t, p) ∈ inactiveDisk := by
  obtain ⟨K, hK0, hKA⟩ := exists_boundaryHomotopy_contraction_inactiveDisk
  refine ⟨K, hK0, ?_, ?_⟩
  · intro p hp
    apply Subtype.ext
    exact (hKA 1 p hp).trans (vertexContraction_one (0 : Fin 4) p.val)
  · intro t p hp
    obtain ⟨j, hj, hz⟩ := vertexContraction_mem_inactiveDisk t ⟨p, hp⟩
    refine ⟨j, hj, ?_⟩
    rw [hKA t p hp]
    exact hz


private abbrev B := boundary (Fin 4)
private abbrev S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private def vertexZero : B := ⟨coordinateSingle (S := ℝ) 0, ⟨1, by simp⟩⟩

private def inactive : Set B := {p : B | ∃ j : Fin 4, j ≠ 0 ∧ p.val.val j = 0}

private def faceB (i : Fin 4) : C(coordinateSet ℝ (Fin 3), B) where
  toFun p := ⟨coordinateMap i.succAbove p, ⟨i, map_succAbove_apply_pivot i p⟩⟩
  continuous_toFun := (continuous_coordinateMap i.succAbove).subtype_mk _

private theorem face_zero_boundary (p : coordinateSet ℝ (Fin 3))
    (hp : p ∈ boundary (Fin 3)) : faceB 0 p ∈ inactive := by
  obtain ⟨j, hj⟩ := hp
  exact ⟨(0 : Fin 4).succAbove j, Fin.succAbove_ne _ _, by
    simpa only [faceB, ContinuousMap.coe_mk, map_succAbove_apply_image] using hj⟩

private theorem face_inactive (i : Fin 4) (hi : i ≠ 0) (p : coordinateSet ℝ (Fin 3)) :
    faceB i p ∈ inactive := ⟨i, hi, map_succAbove_apply_pivot i p⟩

private def collapseBoundary : C(B, S) :=
  boundaryDesc (triangleSphereFaces triangleCubeSphereMap (Topology.cubeSphereBasepoint 1))
    (triangleSphereFaces_compatible triangleCubeSphereMap (Topology.cubeSphereBasepoint 1)
      triangleCubeSphereMap_boundary)

private theorem collapseBoundary_face (i : Fin 4) (p : coordinateSet ℝ (Fin 3)) :
    collapseBoundary (faceB i p) =
      triangleSphereFaces triangleCubeSphereMap (Topology.cubeSphereBasepoint 1) i p :=
  boundaryDesc_face _ _ i p

private theorem collapseBoundary_inactive (p : B) (hp : p ∈ inactive) :
    collapseBoundary p = Topology.cubeSphereBasepoint 1 := by
  obtain ⟨i, hi, hpi⟩ := hp
  let q := faceDelete i ⟨p.val, hpi⟩
  have he : p = faceB i q :=
    Subtype.ext (congrArg Subtype.val (faceInsert_faceDelete i ⟨p.val, hpi⟩)).symm
  rw [he, collapseBoundary_face]
  fin_cases i <;> first | contradiction | rfl

private theorem collapseBoundary_zero (p : coordinateSet ℝ (Fin 3)) :
    collapseBoundary (faceB 0 p) = triangleCubeSphereMap p :=
  collapseBoundary_face 0 p

private theorem exists_collapseBoundary_homotopyEquiv
    (K : C(unitInterval × B, B))
    (hzero : ∀ p, K (0, p) = p)
    (hone : ∀ p ∈ inactive, K (1, p) = vertexZero)
    (hpres : ∀ t p, p ∈ inactive → K (t, p) ∈ inactive) :
    ∃ e : HomotopyEquiv B S, e.toFun = collapseBoundary := by
  let g : C(coordinateSet ℝ (Fin 3), B) :=
    K.comp ⟨fun p => (1, faceB 0 p), continuous_const.prodMk (faceB 0).continuous⟩
  have hg : ∀ p ∈ boundary (Fin 3), g p = vertexZero :=
    fun p hp => hone (faceB 0 p) (face_zero_boundary p hp)
  let R : C(S, B) :=
    (Topology.genLoopSphereHomeomorph 1 vertexZero (triangleGenLoop g vertexZero hg)).val
  have hRg : R.comp triangleCubeSphereMap = g :=
    genLoopSphereHomeomorph_triangleGenLoop_comp g vertexZero hg
  have hRb : R (Topology.cubeSphereBasepoint 1) = vertexZero :=
    (Topology.genLoopSphereHomeomorph 1 vertexZero (triangleGenLoop g vertexZero hg)).property
  have hRK (p : B) : R (collapseBoundary p) = K (1, p) := by
    obtain ⟨i, hi⟩ := p.property
    let q := faceDelete i ⟨p.val, hi⟩
    have he : p = faceB i q :=
      Subtype.ext (congrArg Subtype.val (faceInsert_faceDelete i ⟨p.val, hi⟩)).symm
    rw [he]
    by_cases h : i = 0
    · subst i
      rw [collapseBoundary_zero]
      exact congrArg (fun F : C(coordinateSet ℝ (Fin 3), B) => F q) hRg
    · rw [collapseBoundary_inactive _ (face_inactive i h q), hRb]
      exact (hone _ (face_inactive i h q)).symm
  have hleft : (R.comp collapseBoundary).Homotopic (ContinuousMap.id B) := by
    refine ⟨(show (ContinuousMap.id B).Homotopy (R.comp collapseBoundary) from ?_).symm⟩
    exact ⟨K, hzero, fun p => (hRK p).symm⟩
  let F : C(unitInterval × (Fin 2 → unitInterval), S) :=
    collapseBoundary.comp (K.comp ⟨fun z =>
      (z.1, faceB 0 (triangleJoin (z.2 0, z.2 1))),
      continuous_fst.prodMk ((faceB 0).continuous.comp
        (triangleJoin.continuous.comp
          (((continuous_apply 0).comp continuous_snd).prodMk
            ((continuous_apply 1).comp continuous_snd))))⟩)
  have hF : ∀ t v, v ∈ Cube.boundary (Fin 2) →
      F (t, v) = Topology.cubeSphereBasepoint 1 := by
    intro t v hv
    apply collapseBoundary_inactive
    apply hpres
    apply face_zero_boundary
    apply (triangleJoin_mem_boundary_iff (v 0, v 1)).mpr
    have he : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
    rwa [he]
  let Z : C(unitInterval, S) := ContinuousMap.const _ (Topology.cubeSphereBasepoint 1)
  have hright : (collapseBoundary.comp R).Homotopic (ContinuousMap.id S) := by
    refine ⟨(show (ContinuousMap.id S).Homotopy (collapseBoundary.comp R) from ?_).symm⟩
    refine {
      toFun := Topology.sphereFamilyDescendValue 1 F Z
      continuous_toFun := Topology.continuous_sphereFamilyDescendValue 1 F Z hF
      map_zero_left := ?_
      map_one_left := ?_ }
    · intro z
      obtain ⟨v, rfl⟩ := Topology.cubeSphereProjection_surjective 1 z
      rw [Topology.sphereFamilyDescendValue_projection 1 F Z hF]
      change collapseBoundary (K (0, faceB 0 (triangleJoin (v 0, v 1)))) = _
      rw [hzero, collapseBoundary_zero, triangleCubeSphereMap_triangleJoin]
      have he : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
      exact congrArg (Topology.cubeSphereProjection 1) he
    · intro z
      obtain ⟨v, rfl⟩ := Topology.cubeSphereProjection_surjective 1 z
      rw [Topology.sphereFamilyDescendValue_projection 1 F Z hF]
      change collapseBoundary (K (1, faceB 0 (triangleJoin (v 0, v 1)))) = _
      rw [← hRK, collapseBoundary_zero, triangleCubeSphereMap_triangleJoin]
      have he : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
      exact congrArg (fun w => collapseBoundary (R (Topology.cubeSphereProjection 1 w))) he
  exact ⟨⟨collapseBoundary, R, hleft, hright⟩, rfl⟩


private theorem exists_triangleSphereCollapse_homotopyEquiv_of_contraction
    (K : C(unitInterval × B, B))
    (hzero : ∀ p, K (0, p) = p)
    (hone : ∀ p ∈ inactive, K (1, p) = vertexZero)
    (hpres : ∀ t p, p ∈ inactive → K (t, p) ∈ inactive) :
    ∃ e : HomotopyEquiv S S, e.toFun = triangleSphereCollapse := by
  obtain ⟨e, he⟩ := exists_collapseBoundary_homotopyEquiv K hzero hone hpres
  let b := stdSimplexNormedBoundarySphereHomeomorph
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
  refine ⟨b.symm.toHomotopyEquiv.trans e, ?_⟩
  change e.toFun.comp (⟨b.symm, b.symm.continuous⟩ : C(S, B)) = triangleSphereCollapse
  rw [he]
  rfl


theorem triangleSphereCollapse_homotopyEquiv :
    ∃ e : ContinuousMap.HomotopyEquiv
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      e.toFun = triangleSphereCollapse := by
  obtain ⟨K, hK0, hKA, hKpres⟩ := exists_boundaryHomotopy_preserves_inactiveDisk
  exact exists_triangleSphereCollapse_homotopyEquiv_of_contraction K hK0 hKA hKpres

end DifferentialGeometry.Simplex

namespace DifferentialGeometry.Simplex

variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]

theorem triangleSphereMap_class_eq_precompose
    (g : C(coordinateSet ℝ (Fin 3), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 3), g p = x) :
    (Topology.homotopyGroupFreeSphereEquiv 1 x).symm
      (ZerothHomotopy.mk (triangleSphereMap g x hg)) =
      Topology.homotopyGroupSpherePrecompose 1 x triangleSphereCollapse
        (⟦triangleGenLoop g x hg⟧ : HomotopyGroup (Fin 2) X x) := by
  unfold Topology.homotopyGroupSpherePrecompose
  rw [Topology.homotopyGroupToFreeSphere_mk, Topology.freeSpherePrecompose_mk,
    triangleSphereMap_eq_comp_triangleSphereCollapse]

end DifferentialGeometry.Simplex

namespace DifferentialGeometry.Simplex

variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]

theorem homotopyGroupSpherePrecompose_triangleSphereCollapse_bijective (x : X) :
    Function.Bijective (Topology.homotopyGroupSpherePrecompose 1 x triangleSphereCollapse) := by
  obtain ⟨e, he⟩ := triangleSphereCollapse_homotopyEquiv
  rw [← he]
  exact Topology.homotopyGroupSpherePrecompose_homotopyEquiv 1 x e

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/TriangleSphereCollapse.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/TriangleSpherePairing.lean ======
section


noncomputable section

open ContinuousMap

namespace DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

def integralSingularTriangleSphereClass (x : X) (σ : integralSingularSimplex 2 X) :
    HomotopyGroup (Fin 2) X x :=
  Function.invFun
    (homotopyGroupSpherePrecompose 1 x Simplex.triangleSphereCollapse)
    (integralSingularConeSphereClass x σ)

theorem homotopyGroupSpherePrecompose_integralSingularTriangleSphereClass
    (x : X) (σ : integralSingularSimplex 2 X) :
    homotopyGroupSpherePrecompose 1 x Simplex.triangleSphereCollapse
      (integralSingularTriangleSphereClass x σ) =
        integralSingularConeSphereClass x σ :=
  Function.rightInverse_invFun
    (Simplex.homotopyGroupSpherePrecompose_triangleSphereCollapse_bijective x).surjective _

theorem integralSingularTriangleSphereClass_eq_triangleGenLoop
    (x : X) (σ : integralSingularSimplex 2 X)
    (g : C(Convexity.StdSimplex.coordinateSet ℝ (Fin 3), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x)
    (h : (integralSingularConeSphereMap x σ).Homotopic
      (Simplex.triangleSphereMap g x hg)) :
    integralSingularTriangleSphereClass x σ =
      (⟦Simplex.triangleGenLoop g x hg⟧ : HomotopyGroup (Fin 2) X x) := by
  apply (Simplex.homotopyGroupSpherePrecompose_triangleSphereCollapse_bijective x).injective
  rw [homotopyGroupSpherePrecompose_integralSingularTriangleSphereClass,
    ← Simplex.triangleSphereMap_class_eq_precompose]
  apply congrArg (homotopyGroupFreeSphereEquiv 1 x).symm
  exact Quotient.sound ((homotopic_iff_joined _ _).mp h)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/TriangleSpherePairing.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/TerminalTetrahedronFaces.lean ======
section


noncomputable section
namespace DifferentialGeometry.Topology
open CategoryTheory AlgebraicTopology ContinuousMap
open Convexity.StdSimplex (coordinateSet coordinateMap continuous_coordinateMap
  coordinateHomeomorph coordinateHomeomorphI coordinateEquiv coordinateEquiv_map)
open scoped Simplicial
universe u
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

theorem exists_terminal_tetrahedron_faces
    (x : X) (tau : integralSingularSimplex 3 X) :
    ∃ G : C(coordinateSet ℝ (Fin 4), X),
      ∃ hG : ∀ p : Simplex.tetrahedronOneSkeleton, G p.val = x,
      ∀ i : Fin 4,
        (integralSingularConeSphereMap x
          ((TopCat.toSSet.obj (TopCat.of X)).δ i tau)).Homotopic
          (Simplex.triangleSphereMap
            (G.comp ⟨coordinateMap i.succAbove, continuous_coordinateMap i.succAbove⟩)
            x
            (fun p hp => hG (Simplex.faceBoundaryIntoTetrahedronOneSkeleton i ⟨p, hp⟩))) := by
  obtain ⟨F, hF0, hFtrace, hF1⟩ := exists_tetrahedron_cone_edge_homotopy x tau
  let G : C(coordinateSet ℝ (Fin 4), X) :=
    ⟨fun p => F (1, p), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hG : ∀ p : Simplex.tetrahedronOneSkeleton, G p.val = x := by
    intro p
    exact hF1 p
  refine ⟨G, hG, ?_⟩
  intro i
  let g : C(coordinateSet ℝ (Fin 3), X) :=
    G.comp ⟨coordinateMap i.succAbove, continuous_coordinateMap i.succAbove⟩
  let H : ((integralSingularSimplexEquiv 2 X
      ((TopCat.toSSet.obj (TopCat.of X)).δ i tau)).comp
        ⟨(coordinateHomeomorph ℝ (Fin 3)).symm,
          (coordinateHomeomorph ℝ (Fin 3)).symm.continuous⟩).Homotopy g := by
    let K : C(unitInterval × coordinateSet ℝ (Fin 3), X) := F.comp ⟨fun z => (z.1, coordinateMap i.succAbove z.2), continuous_fst.prodMk ((continuous_coordinateMap i.succAbove).comp continuous_snd)⟩
    refine { toContinuousMap := K, map_zero_left := ?_, map_one_left := ?_ }
    · intro p
      change F (0, coordinateMap i.succAbove p) = _
      rw [hF0]
      obtain ⟨p, rfl⟩ := (coordinateHomeomorph ℝ (Fin 3)).surjective p
      change integralSingularSimplexEquiv 3 X tau
          ((coordinateEquiv ℝ (Fin 4)).symm
            (coordinateMap i.succAbove (coordinateEquiv ℝ (Fin 3) p))) =
        (TopCat.of X).toSSetObjEquiv _
          ((TopCat.toSSet.obj (TopCat.of X)).δ i tau)
          ((coordinateHomeomorph ℝ (Fin 3)).symm (coordinateHomeomorph ℝ (Fin 3) p))
      rw [← coordinateEquiv_map, Equiv.symm_apply_apply, Homeomorph.symm_apply_apply,
        TopCat.toSSetObjEquiv_δ_apply]
      rfl
    · intro p
      change F (1, coordinateMap i.succAbove p) = _
      rfl
  have hH : ∀ (t : unitInterval) (j : Fin 3) (p : coordinateSet ℝ (Fin 2)),
      H (t, coordinateMap j.succAbove p) =
        integralSingularConeEdgeHomotopy x
          ((TopCat.toSSet.obj (TopCat.of X)).δ j
            ((TopCat.toSSet.obj (TopCat.of X)).δ i tau))
          (t, coordinateHomeomorphI p) := by
    intro t j p
    change F (t, coordinateMap i.succAbove (coordinateMap j.succAbove p)) = _
    exact hFtrace i j t p
  exact integralSingularConeSphereMap_homotopic_triangleSphereMap x
    ((TopCat.toSSet.obj (TopCat.of X)).δ i tau) g
    (fun p hp => hG (Simplex.faceBoundaryIntoTetrahedronOneSkeleton i ⟨p, hp⟩)) H hH

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/TerminalTetrahedronFaces.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/TriangleSphereRelation.lean ======
section


noncomputable section
namespace DifferentialGeometry.Topology
open CategoryTheory AlgebraicTopology
open scoped Simplicial
universe u
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

theorem integralSingularTriangleSphereClass_face_relation
    (x : X) (tau : integralSingularSimplex 3 X) :
    integralSingularTriangleSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 tau) *
      integralSingularTriangleSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 tau) =
    integralSingularTriangleSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 tau) *
      integralSingularTriangleSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 tau) := by
  obtain ⟨G, hG, hfaces⟩ := exists_terminal_tetrahedron_faces x tau
  have heq (i : Fin 4) := integralSingularTriangleSphereClass_eq_triangleGenLoop x
    ((TopCat.toSSet.obj (TopCat.of X)).δ i tau)
    (G.comp ⟨Convexity.StdSimplex.coordinateMap i.succAbove, Convexity.StdSimplex.continuous_coordinateMap i.succAbove⟩)
    (fun p hp => hG (Simplex.faceBoundaryIntoTetrahedronOneSkeleton i ⟨p, hp⟩))
    (hfaces i)
  rw [heq 0, heq 2, heq 1, heq 3]
  exact triangleGenLoop_tetrahedron_face_relation G hG

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/TriangleSphereRelation.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/TriangleSphereHomologyPairing.lean ======
section


noncomputable section

open CategoryTheory AlgebraicTopology
open scoped Simplicial

namespace DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

def integralSingularTriangleSpherePairing (x : X) :
    (integralSingularChains X).X 2 →ₗ[ℤ] Additive (HomotopyGroup (Fin 2) X x) :=
  (integralSingularChainBasis 2 X).constr ℕ
    (fun σ => Additive.ofMul (integralSingularTriangleSphereClass x σ))

theorem integralSingularTriangleSpherePairing_simplex (x : X) (σ : integralSingularSimplex 2 X) :
    integralSingularTriangleSpherePairing x (integralSimplexChain 2 σ) =
      Additive.ofMul (integralSingularTriangleSphereClass x σ) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 2 X).constr_basis ℕ _ σ

variable (x : X)

theorem integralSingularTriangleSpherePairing_boundary (b : (integralSingularChains X).X 3) :
    integralSingularTriangleSpherePairing x ((integralSingularChains X).d 3 2 b) = 0 := by
  have heq : (integralSingularTriangleSpherePairing x).comp
      ((integralSingularChains X).d 3 2).hom = 0 := by
    apply (integralSingularChainBasis 3 X).ext
    intro τ
    simp only [LinearMap.comp_apply, integralSingularChainBasis_apply, LinearMap.zero_apply]
    rw [integralSimplexChain_boundary, map_sum]
    simp only [map_zsmul, integralSingularTriangleSpherePairing_simplex]
    rw [Fin.sum_univ_four]
    norm_num
    have h := congrArg Additive.ofMul (integralSingularTriangleSphereClass_face_relation x τ)
    change Additive.ofMul (integralSingularTriangleSphereClass x
        ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ)) +
      Additive.ofMul (integralSingularTriangleSphereClass x
        ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ)) =
      Additive.ofMul (integralSingularTriangleSphereClass x
        ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ)) +
      Additive.ofMul (integralSingularTriangleSphereClass x
        ((TopCat.toSSet.obj (TopCat.of X)).δ 3 τ)) at h
    have hz := sub_eq_zero.mpr h
    convert hz using 1
    abel
  exact LinearMap.congr_fun heq b

private theorem integralSingularTriangleSpherePairing_range_le_ker :
    LinearMap.range (integralSingularBoundaryToCycles 1 X) ≤
      ((integralSingularTriangleSpherePairing x).comp
        (Submodule.subtype (integralSingularCycles 1 X))).ker := by
  rw [LinearMap.range_le_ker_iff]
  apply LinearMap.ext
  intro b
  rw [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    integralSingularBoundaryToCycles_coe, integralSingularTriangleSpherePairing_boundary x]

def integralSingularTriangleSphereHomologyPairing :
    integralSingularHomology 2 X →+ Additive (HomotopyGroup (Fin 2) X x) :=
  AddMonoidHom.mk' (fun y =>
    (Submodule.liftQ (LinearMap.range (integralSingularBoundaryToCycles 1 X))
      ((integralSingularTriangleSpherePairing x).comp (integralSingularCycles 1 X).subtype)
      (integralSingularTriangleSpherePairing_range_le_ker x))
        ((integralSingularHomologyCycleEquiv 1 X) y)) (by
          intro y₁ y₂
          rw [map_add, map_add])

theorem integralSingularTriangleSphereHomologyPairing_cycle (z : integralSingularCycles 1 X) :
    integralSingularTriangleSphereHomologyPairing x (integralSingularCycleClass 1 X z) =
      integralSingularTriangleSpherePairing x z.val := by
  change (Submodule.liftQ (LinearMap.range (integralSingularBoundaryToCycles 1 X))
      ((integralSingularTriangleSpherePairing x).comp (integralSingularCycles 1 X).subtype)
      (integralSingularTriangleSpherePairing_range_le_ker x))
      ((integralSingularHomologyCycleEquiv 1 X) (integralSingularCycleClass 1 X z)) = _
  rw [integralSingularCycleClass, AddEquiv.apply_symm_apply, Submodule.liftQ_apply,
    LinearMap.comp_apply, Submodule.subtype_apply]

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/TriangleSphereHomologyPairing.lean ======
