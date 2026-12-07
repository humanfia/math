import Submission.PolygonFaces

namespace Submission.PolygonSymmetries

open LeanEval.Geometry.PlatonicClassification
open Submission.PolygonModels

open scoped Topology

noncomputable def rootCircle {m : ℕ} [NeZero m]
    (z : rootsOfUnity m ℂ) : Circle :=
  (⟨((z.val : ℂˣ) : ℂ),
    mem_sphere_zero_iff_norm.mpr
      (Complex.norm_eq_one_of_mem_rootsOfUnity z.property)⟩ : Submonoid.unitSphere ℂ)

/-- Rotation through a cyclic polygon vertex, transported to `E 2`. -/
noncomputable def cyclicRotation (k : ℕ)
    (i : ZMod (4 * (k + 1))) : E 2 ≃ₗᵢ[ℝ] E 2 :=
  complexToEuclidean.symm |>.trans
    (rotation (rootCircle (cyclicRoot k i))) |>.trans
      complexToEuclidean

@[simp]
theorem cyclicRotation_cyclicVertex (k : ℕ)
    (i j : ZMod (4 * (k + 1))) :
    cyclicRotation k i (cyclicVertex k j) =
      cyclicVertex k (i + j) := by
  rw [cyclicRotation, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, cyclicVertex, rootVertex,
    LinearIsometryEquiv.symm_apply_apply, rotation_apply]
  change
    complexToEuclidean
        (((cyclicRoot k i * cyclicRoot k j).val : ℂˣ) : ℂ) =
      rootVertex (cyclicRoot k (i + j))
  rw [← cyclicRoot_add]
  rfl

theorem cyclicRoot_neg (k : ℕ)
    (j : ZMod (4 * (k + 1))) :
    cyclicRoot k (-j) = (cyclicRoot k j)⁻¹ := by
  letI : NeZero (4 * (k + 1)) := ⟨by omega⟩
  simp only [cyclicRoot]
  rw [AddChar.map_neg_eq_inv, map_inv]

theorem conj_cyclicRoot_val (k : ℕ)
    (j : ZMod (4 * (k + 1))) :
    (starRingEnd ℂ) ((cyclicRoot k j).val : ℂ) =
      ((cyclicRoot k (-j)).val : ℂ) := by
  rw [cyclicRoot_neg]
  symm
  simpa using
    (Complex.inv_eq_conj
      (Complex.norm_eq_one_of_mem_rootsOfUnity
        (cyclicRoot k j).property))

/-- Reflection `j ↦ i - j` of the cyclic vertex indices. -/
noncomputable def cyclicReflection (k : ℕ)
    (i : ZMod (4 * (k + 1))) : E 2 ≃ₗᵢ[ℝ] E 2 :=
  complexToEuclidean.symm |>.trans Complex.conjLIE |>.trans
    (rotation (rootCircle (cyclicRoot k i))) |>.trans
      complexToEuclidean

@[simp]
theorem cyclicReflection_cyclicVertex (k : ℕ)
    (i j : ZMod (4 * (k + 1))) :
    cyclicReflection k i (cyclicVertex k j) =
      cyclicVertex k (i - j) := by
  rw [cyclicReflection, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, cyclicVertex, rootVertex,
    LinearIsometryEquiv.symm_apply_apply, Complex.conjLIE_apply,
    rotation_apply, conj_cyclicRoot_val]
  change
    complexToEuclidean
        (((cyclicRoot k i * cyclicRoot k (-j)).val : ℂˣ) : ℂ) =
      rootVertex (cyclicRoot k (i - j))
  rw [← cyclicRoot_add, ← sub_eq_add_neg]
  rfl

theorem cyclicRotation_image_polygonVertices (k : ℕ)
    (i : ZMod (4 * (k + 1))) :
    (cyclicRotation k i : E 2 → E 2) ''
        (polygonVertices k : Set (E 2)) =
      (polygonVertices k : Set (E 2)) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases polygonVertex_eq_cyclicVertex hy with ⟨j, rfl⟩
    rw [cyclicRotation_cyclicVertex]
    exact cyclicVertex_mem_polygonVertices k (i + j)
  · intro hx
    rcases polygonVertex_eq_cyclicVertex hx with ⟨j, rfl⟩
    refine
      ⟨cyclicVertex k (-i + j),
        cyclicVertex_mem_polygonVertices k (-i + j), ?_⟩
    rw [cyclicRotation_cyclicVertex]
    congr 2
    abel

theorem cyclicReflection_image_polygonVertices (k : ℕ)
    (i : ZMod (4 * (k + 1))) :
    (cyclicReflection k i : E 2 → E 2) ''
        (polygonVertices k : Set (E 2)) =
      (polygonVertices k : Set (E 2)) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases polygonVertex_eq_cyclicVertex hy with ⟨j, rfl⟩
    rw [cyclicReflection_cyclicVertex]
    exact cyclicVertex_mem_polygonVertices k (i - j)
  · intro hx
    rcases polygonVertex_eq_cyclicVertex hx with ⟨j, rfl⟩
    refine
      ⟨cyclicVertex k (i - j),
        cyclicVertex_mem_polygonVertices k (i - j), ?_⟩
    rw [cyclicReflection_cyclicVertex]
    congr 2
    abel

private theorem image_convexHull_polygonVertices
    (k : ℕ) (f : E 2 ≃ₗᵢ[ℝ] E 2)
    (hf : (f : E 2 → E 2) ''
        (polygonVertices k : Set (E 2)) =
      (polygonVertices k : Set (E 2))) :
    (f : E 2 → E 2) '' (polygon k).toSet =
      (polygon k).toSet := by
  rw [polygon_toSet]
  calc
    (f : E 2 → E 2) ''
        convexHull ℝ (polygonVertices k : Set (E 2)) =
        f.toAffineEquiv.toAffineMap ''
          convexHull ℝ (polygonVertices k : Set (E 2)) := rfl
    _ = convexHull ℝ
        ((f : E 2 → E 2) ''
          (polygonVertices k : Set (E 2))) :=
      AffineMap.image_convexHull _ _
    _ = convexHull ℝ
        (polygonVertices k : Set (E 2)) := by rw [hf]

theorem cyclicRotation_isSymmetry (k : ℕ)
    (i : ZMod (4 * (k + 1))) :
    (polygon k).isSymmetry
      (cyclicRotation k i).toAffineIsometryEquiv :=
  image_convexHull_polygonVertices k (cyclicRotation k i)
    (cyclicRotation_image_polygonVertices k i)

theorem cyclicReflection_isSymmetry (k : ℕ)
    (i : ZMod (4 * (k + 1))) :
    (polygon k).isSymmetry
      (cyclicReflection k i).toAffineIsometryEquiv :=
  image_convexHull_polygonVertices k (cyclicReflection k i)
    (cyclicReflection_image_polygonVertices k i)

end Submission.PolygonSymmetries
