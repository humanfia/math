-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/MeshOrientation.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/MeshOrientation.lean.
-- Adapted from LOT o011, branch x0328, 712cc4e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/MeshOrientation.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.PlanarOrientation
import LeanPool.ClassificationOfSurfaces.Moise.FreeTriangle

/-! The cyclic orders used to orient intersection segments exist on the actual finite disk mesh. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function Matrix
open LeanEval.Topology.ClassificationOfSurfaces.Moise (TriangleMesh)

noncomputable section

theorem area_ne_zero {p : Fin 3 → Plane} (h : AffineIndependent ℝ p) : area (p 0) (p 1) (p 2) ≠ 0 := by
  let Q := (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv
  let f := Q ∘ p
  have hf : AffineIndependent ℝ f := h.map' Q.toAffineEquiv.toAffineMap Q.injective
  let rest (k : Fin 2) : {j : Fin 3 // j ≠ 0} := ⟨k.succ,Fin.succ_ne_zero _⟩
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![f 1-f 0,f 2-f 0]
  have eq : M.row = (fun j : {k : Fin 3 // k ≠ 0} => (f j -ᵥ f 0 : Fin 2 → ℝ)) ∘ rest := by
    funext i
    fin_cases i <;> rfl
  have independent : LinearIndependent ℝ M.row := eq ▸
    ((affineIndependent_iff_linearIndependent_vsub ℝ f 0).mp hf).comp rest
      (fun a b h => Fin.succ_injective _ (congrArg Subtype.val h))
  have ne := (M.isUnit_iff_isUnit_det.mp (linearIndependent_row_iff_isUnit.mp independent)).ne_zero
  rw [det_fin_two] at ne
  exact ne

private theorem positive_order (M : TriangleMesh) (s : M.triangles) :
    ∃ e : Fin 3 ≃ s.val, 0 < area (M.position (e 0)) (M.position (e 1)) (M.position (e 2)) := by
  classical
  let e : Fin 3 ≃ s.val := (Fintype.equivFinOfCardEq (by simpa using M.card_triangle s.val s.2)).symm
  let p (k : Fin 3) := M.position (e k)
  have ne := area_ne_zero (p := p) ((M.affineIndependent_triangle s.val s.2).comp_embedding e.toEmbedding)
  rcases lt_or_gt_of_ne ne with neg|pos
  · refine ⟨(Equiv.swap 0 1).trans e,?_⟩
    have h : 0 < area (p 1) (p 0) (p 2) := by rwa [area_swap,neg_pos]
    simpa [p,Equiv.swap_apply_def] using h
  · exact ⟨e,pos⟩

/-- Counterclockwise vertex numbering of one triangular face. -/
def meshOrder (M : TriangleMesh) (s : M.triangles) : Fin 3 ≃ s.val := (positive_order M s).choose

def meshVertex (M : TriangleMesh) (s : M.triangles) (i : Fin 3) : M.Vertex := meshOrder M s i

theorem mesh_positive (M : TriangleMesh) (s : M.triangles) :
    0 < area (M.position (meshVertex M s 0)) (M.position (meshVertex M s 1)) (M.position (meshVertex M s 2)) :=
  (positive_order M s).choose_spec

theorem triangle_labels (M : TriangleMesh) (s : M.triangles) (i : Fin 3) :
    (s.val : Set M.Vertex) = insert (meshVertex M s i) {meshVertex M s (i+1),meshVertex M s (i+2)} := by
  ext v
  constructor
  · intro hv
    obtain ⟨k,hk⟩ := (meshOrder M s).surjective ⟨v,hv⟩
    have eq : meshVertex M s k = v := congrArg Subtype.val hk
    rw [← eq]
    fin_cases i <;> fin_cases k <;> simp
  · simp only [mem_insert_iff,mem_singleton_iff]
    rintro (rfl|rfl|rfl) <;> exact (meshOrder M s _).2

/-- A consistent orientation on every edge of every distinct pair of faces of a
planar triangle mesh, in its original vertex labels. -/
theorem mesh_edges_reverse (M : TriangleMesh) (s t : M.triangles) (different : s ≠ t) (i j : Fin 3)
    (shared : ({meshVertex M s (i+1),meshVertex M s (i+2)} : Set M.Vertex) =
      {meshVertex M t (j+1),meshVertex M t (j+2)}) :
    meshVertex M t (j+1) = meshVertex M s (i+2) ∧ meshVertex M t (j+2) = meshVertex M s (i+1) := by
  have apex : meshVertex M s i ≠ meshVertex M t j := by
    intro equal
    apply different
    apply Subtype.ext
    apply Finset.coe_injective
    rw [triangle_labels M s i,triangle_labels M t j,equal,shared]
  have common : ((s.val ∩ t.val : Finset M.Vertex) : Set M.Vertex) ⊆
      {meshVertex M s (i+1),meshVertex M s (i+2)} := by
    rw [Finset.coe_inter,triangle_labels M s i,triangle_labels M t j,← shared]
    intro z hz
    obtain ⟨hl,hr⟩ := hz
    rcases hl with (hl|hl)
    · rcases hr with (hr|hr)
      · exact (apex (hl.symm.trans hr)).elim
      · exact hr
    · exact hl
  let p (k : Fin 3) := M.position (meshVertex M s k)
  let q (k : Fin 3) := M.position (meshVertex M t k)
  have image (s : M.triangles) (i : Fin 3) :
      M.position '' (s.val : Set M.Vertex) =
        {M.position (meshVertex M s (i+1)),M.position (meshVertex M s (i+2)),M.position (meshVertex M s i)} := by
    rw [triangle_labels M s i]
    simp only [image_insert_eq,image_singleton]
    ext z
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  have mapped : ({p (i+1),p (i+2)} : Set Plane) = {q (j+1),q (j+2)} := by
    simpa only [image_insert_eq,image_singleton] using congrArg (M.position '' ·) shared
  have both := (M.triangle_inter s.val s.2 t.val t.2).le.trans <|
    convexHull_mono (𝕜 := ℝ) (image_mono common)
  rw [image s i,image t j,image_insert_eq,image_singleton,convexHull_pair] at both
  obtain ⟨left,right⟩ := consistent_edge_order (p := p) (q := q) (mesh_positive M s) (mesh_positive M t)
    i j mapped both
  exact ⟨M.position_injective left,M.position_injective right⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets
