-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Simplex/FaceCompatibility.lean, DifferentialGeometry/Topology/Simplex/TetrahedronOneSkeleton.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Simplex.Coordinates
import Submission.DG.Topology.Simplex.Face
import Submission.DG.Topology.Simplex.BoundaryRetraction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Simplex/FaceCompatibility.lean ======
section


namespace Convexity.StdSimplex

variable {S : Type*} [Semiring S] [PartialOrder S] [IsOrderedRing S] {n : ℕ}

theorem map_succAbove_map_succAbove (i : Fin (n + 2)) (j : Fin (n + 1))
    (p : coordinateSet S (Fin n)) :
    coordinateMap i.succAbove (coordinateMap j.succAbove p) =
      coordinateMap (i.succAbove j).succAbove (coordinateMap (j.predAbove i).succAbove p) := by
  rw [coordinateMap_comp_apply, coordinateMap_comp_apply]
  congr 1
  funext k
  exact (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm

end Convexity.StdSimplex

open Convexity.StdSimplex (coordinateSet coordinateMap)

namespace DifferentialGeometry.Simplex

variable {n : ℕ}

theorem faceInsert_faceInsert_val (i : Fin (n + 3)) (j : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 1))) :
    (faceInsert i (faceInsert j p).val).val =
      (faceInsert (i.succAbove j) (faceInsert (j.predAbove i) p).val).val :=
  Convexity.StdSimplex.map_succAbove_map_succAbove i j p

theorem boundary_face_point_eq (i : Fin (n + 3)) (j : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 1))) :
    (⟨coordinateMap i.succAbove (coordinateMap j.succAbove p),
      ⟨i, map_succAbove_apply_pivot i _⟩⟩ : boundary (Fin (n + 3))) =
    ⟨coordinateMap (i.succAbove j).succAbove
      (coordinateMap (j.predAbove i).succAbove p),
      ⟨i.succAbove j, map_succAbove_apply_pivot (i.succAbove j) _⟩⟩ :=
  Subtype.ext (Convexity.StdSimplex.map_succAbove_map_succAbove i j p)

theorem face_restriction_compatibility {X : Type*}
    (f : Fin (n + 3) → coordinateSet ℝ (Fin (n + 2)) → X)
    (g : boundary (Fin (n + 3)) → X)
    (hf : ∀ (i : Fin (n + 3)) (q : coordinateSet ℝ (Fin (n + 2))),
      f i q = g ⟨coordinateMap i.succAbove q, ⟨i, map_succAbove_apply_pivot i q⟩⟩)
    (i : Fin (n + 3)) (j : Fin (n + 2)) (p : coordinateSet ℝ (Fin (n + 1))) :
    f i (coordinateMap j.succAbove p) =
      f (i.succAbove j) (coordinateMap (j.predAbove i).succAbove p) := by
  rw [hf, hf, boundary_face_point_eq]

end DifferentialGeometry.Simplex
end
-- ====== end DifferentialGeometry/Topology/Simplex/FaceCompatibility.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/TetrahedronOneSkeleton.lean ======
section


noncomputable section

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

open Set

def tetrahedronOneSkeleton : Set (coordinateSet ℝ (Fin 4)) :=
  {p | ∃ i j : Fin 4, i ≠ j ∧ p.val i = 0 ∧ p.val j = 0}

theorem map_succAbove_mem_tetrahedronOneSkeleton (i : Fin 4) (p : boundary (Fin 3)) :
    coordinateMap i.succAbove p.val ∈ tetrahedronOneSkeleton := by
  obtain ⟨j, hj⟩ := p.property
  refine ⟨i, i.succAbove j, (Fin.succAbove_ne i j).symm,
    map_succAbove_apply_pivot i p.val, ?_⟩
  rw [map_succAbove_apply_image]
  exact hj

def faceBoundaryIntoTetrahedronOneSkeleton (i : Fin 4) : C(boundary (Fin 3), tetrahedronOneSkeleton) :=
  ⟨fun p => ⟨coordinateMap i.succAbove p.val, map_succAbove_mem_tetrahedronOneSkeleton i p⟩,
    ((continuous_coordinateMap i.succAbove).comp continuous_subtype_val).subtype_mk _⟩

@[simp] theorem faceBoundaryIntoTetrahedronOneSkeleton_val (i : Fin 4) (p : boundary (Fin 3)) :
    (faceBoundaryIntoTetrahedronOneSkeleton i p).val = coordinateMap i.succAbove p.val := rfl

theorem faceBoundaryIntoTetrahedronOneSkeleton_edge (i : Fin 4) (j : Fin 3)
    (p : coordinateSet ℝ (Fin 2)) :
    faceBoundaryIntoTetrahedronOneSkeleton i
        ⟨coordinateMap j.succAbove p, ⟨j, map_succAbove_apply_pivot j p⟩⟩ =
      faceBoundaryIntoTetrahedronOneSkeleton (i.succAbove j)
        ⟨coordinateMap (j.predAbove i).succAbove p,
          ⟨j.predAbove i, map_succAbove_apply_pivot (j.predAbove i) p⟩⟩ :=
  Subtype.ext (Convexity.StdSimplex.map_succAbove_map_succAbove i j p)

theorem tetrahedronOneSkeleton_restriction_compatibility {X : Type*}
    (f : Fin 4 → coordinateSet ℝ (Fin 3) → X) (g : tetrahedronOneSkeleton → X)
    (hf : ∀ (i : Fin 4) (q : boundary (Fin 3)),
      f i q.val = g (faceBoundaryIntoTetrahedronOneSkeleton i q))
    (i : Fin 4) (j : Fin 3) (p : coordinateSet ℝ (Fin 2)) :
    f i (coordinateMap j.succAbove p) =
      f (i.succAbove j) (coordinateMap (j.predAbove i).succAbove p) := by
  have hl := hf i ⟨coordinateMap j.succAbove p, ⟨j, map_succAbove_apply_pivot j p⟩⟩
  have hr := hf (i.succAbove j)
    ⟨coordinateMap (j.predAbove i).succAbove p,
      ⟨j.predAbove i, map_succAbove_apply_pivot (j.predAbove i) p⟩⟩
  exact hl.trans ((congrArg g (faceBoundaryIntoTetrahedronOneSkeleton_edge i j p)).trans hr.symm)

theorem exists_faceBoundaryIntoTetrahedronOneSkeleton_eq (p : tetrahedronOneSkeleton) :
    ∃ (i : Fin 4) (q : boundary (Fin 3)), faceBoundaryIntoTetrahedronOneSkeleton i q = p := by
  obtain ⟨i, j, hij, hi, hj⟩ := p.property
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let q := faceDelete i ⟨p.val, hi⟩
  have hq : q ∈ boundary (Fin 3) := ⟨j, hj⟩
  refine ⟨i, ⟨q, hq⟩, ?_⟩
  apply Subtype.ext
  change coordinateMap i.succAbove q = p.val
  exact congrArg (fun z : face i => z.val) (faceInsert_faceDelete i ⟨p.val, hi⟩)

theorem tetrahedronOneSkeleton_subset_boundary : tetrahedronOneSkeleton ⊆ boundary (Fin 4) := by
  rintro p ⟨i, j, hij, hi, hj⟩
  exact ⟨i, hi⟩

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/TetrahedronOneSkeleton.lean ======
