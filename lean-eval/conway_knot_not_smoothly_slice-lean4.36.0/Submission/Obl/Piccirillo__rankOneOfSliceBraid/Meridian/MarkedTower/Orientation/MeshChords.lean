-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/MeshChords.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/MeshChords.lean.
-- Adapted from LOT o011, branch x0328, 712cc4e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/MeshChords.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.MeshOrientation
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.ChordOrientation

/-! The physical orientation test in the original face and vertex labels of a disk mesh. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Moise (TriangleMesh)

noncomputable section
variable (M : TriangleMesh) (p : M.Vertex → R3)

def physicalFace (s : M.triangles) (i : Fin 3) : R3 := p (meshVertex M s i)

abbrev faceHull (s : Finset M.Vertex) := convexHull ℝ (p '' (s : Set M.Vertex))

private theorem meshVertex_injective (s : M.triangles) : Injective (meshVertex M s) :=
  fun _ _ h => (meshOrder M s).injective (Subtype.ext h)

theorem physicalFace_hull (s : M.triangles) : triangleHull (physicalFace M p s) = faceHull M p s.val := by
  apply congrArg (convexHull ℝ)
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,(meshOrder M s i).2,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨k,hk⟩ := (meshOrder M s).surjective ⟨v,hv⟩
    exact ⟨k,congrArg p (congrArg Subtype.val hk)⟩

theorem physicalFace_edge (s : M.triangles) (i : Fin 3) :
    oppositeEdge (physicalFace M p s) i = faceHull M p (s.val.erase (meshVertex M s i)) := by
  apply congrArg (convexHull ℝ)
  ext z
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨_,Finset.mem_erase.mpr ⟨fun eq => (Finset.mem_erase.mp hk).1 (meshVertex_injective M s eq),
      (meshOrder M s k).2⟩,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hv
    obtain ⟨k,hk⟩ := (meshOrder M s).surjective ⟨v,mem⟩
    have eq : meshVertex M s k = v := congrArg Subtype.val hk
    exact ⟨k,Finset.mem_erase.mpr ⟨fun h => ne (h ▸ eq.symm),Finset.mem_univ k⟩,congrArg p eq⟩

/-- The precise independence output of a relative vertex perturbation for a colliding face pair. -/
def TransversePair (s t : M.triangles) : Prop :=
  Disjoint s.val t.val ∧ ∀ u : Finset M.Vertex, u ⊆ s.val ∪ t.val → u.card ≤ 4 →
    AffineIndependent ℝ (fun k : u => p k.val)

theorem physicalFace_general {s t : M.triangles} (h : TransversePair M p s t) :
    GeneralPosition (physicalFace M p s) (physicalFace M p t) := by
  classical
  let f := Sum.elim (meshVertex M s) (meshVertex M t)
  have dis (a b : Fin 3) : meshVertex M s a ≠ meshVertex M t b := by
    intro eq
    have ht : meshVertex M s a ∈ t.val := eq ▸ (show meshVertex M t b ∈ t.val from (meshOrder M t b).2)
    exact Finset.disjoint_left.mp h.1 (meshOrder M s a).2 ht
  let e : Fin 3 ⊕ Fin 3 ↪ M.Vertex := ⟨f,by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (meshVertex_injective M s eq)
    · exact (dis _ _ eq).elim
    · exact (dis _ _ eq.symm).elim
    · exact congrArg Sum.inr (meshVertex_injective M t eq)⟩
  intro S card
  let U := S.map e
  have sub : U ⊆ s.val ∪ t.val := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
    cases i with
    | inl k => exact Finset.mem_union_left _ (meshOrder M s k).2
    | inr k => exact Finset.mem_union_right _ (meshOrder M t k).2
  let g : S ↪ U := ⟨fun k => ⟨e k.val,Finset.mem_map_of_mem _ k.2⟩,
    fun a b eq => Subtype.ext (e.injective (congrArg Subtype.val eq))⟩
  have ind := (h.2 U sub (by simpa [U] using card)).comp_embedding g
  convert ind using 1
  funext k
  rcases k with ⟨(a|b),hk⟩ <;> rfl

def meshChordSign (s t : M.triangles) (x y : R3) := chordSign (physicalFace M p s) (physicalFace M p t) x y

def OppositeSigns (r s : ℝ) : Prop := (0 < r ∧ s < 0) ∨ (r < 0 ∧ 0 < s)

/-- The two segments incident at a crossing of a first-sheet edge have strictly opposite
signs, with no choice of signs or normal vectors at the crossing. -/
theorem mesh_chords_opposite {s t s' : M.triangles} (different : s ≠ s')
    (trans : TransversePair M p s t) (trans' : TransversePair M p s' t)
    {x y y' : R3} (hx : x ∈ faceHull M p s.val ∩ faceHull M p t.val)
    (hy : y ∈ faceHull M p s.val ∩ faceHull M p t.val)
    (hx' : x ∈ faceHull M p s'.val ∩ faceHull M p t.val)
    (hy' : y' ∈ faceHull M p s'.val ∩ faceHull M p t.val)
    (i j : Fin 3) (shared : ({meshVertex M s (i+1),meshVertex M s (i+2)} : Set M.Vertex) =
      {meshVertex M s' (j+1),meshVertex M s' (j+2)})
    (edge : x ∈ faceHull M p (s.val.erase (meshVertex M s i)))
    (inside : y ∉ faceHull M p (s.val.erase (meshVertex M s i)))
    (edge' : x ∈ faceHull M p (s'.val.erase (meshVertex M s' j)))
    (inside' : y' ∉ faceHull M p (s'.val.erase (meshVertex M s' j))) :
    OppositeSigns (meshChordSign M p s t x y) (meshChordSign M p s' t x y') := by
  obtain ⟨left,right⟩ := mesh_edges_reverse M s s' different i j shared
  apply opposite_chord_signs (physicalFace_general M p trans) (physicalFace_general M p trans')
      (i := i) (i' := j)
  all_goals first
    | simpa only [physicalFace_hull,physicalFace_edge] using hx
    | simpa only [physicalFace_hull,physicalFace_edge] using hy
    | simpa only [physicalFace_hull,physicalFace_edge] using hx'
    | simpa only [physicalFace_hull,physicalFace_edge] using hy'
    | simpa only [physicalFace_edge] using edge
    | simpa only [physicalFace_edge] using inside
    | simpa only [physicalFace_edge] using edge'
    | simpa only [physicalFace_edge] using inside'
    | exact congrArg p left
    | exact congrArg p right

/-- No closed convex subface containing an end can contain the other end
if the open chord misses it. -/
theorem other_end_outside {E : Type*} [AddCommGroup E] [Module ℝ E] {D : Set E}
    (cv : Convex ℝ D) {x y : E} (hx : x ∈ D) (miss : Disjoint (openSegment ℝ x y) D) : y ∉ D :=
  fun hy => Set.disjoint_left.mp miss (midpoint_mem_openSegment (𝕜 := ℝ) x y) (cv.midpoint_mem hx hy)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets
