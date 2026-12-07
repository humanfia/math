-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/FoldFrames.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/FoldFrames.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/FoldFrames.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.OrientedDiagram
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.FoldWings
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.FoldDirections

/-! Transverse axes that agree on the two incident pieces of a folded physical sheet. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function Matrix LeanEval.KnotTheory
open scoped Matrix
open LeanEval.Topology.ClassificationOfSurfaces.Moise (TriangleMesh)
open PolygonClocks.Meridian (SheetDirections directions_of_separated_wings)

noncomputable section
variable {M : TriangleMesh} {p : M.Vertex → R3}

def FaithfulEdges (M : TriangleMesh) (p : M.Vertex → R3) : Prop :=
  ∀ s t : M.triangles, (s.val ∩ t.val).Nonempty →
    faceHull M p s.val ∩ faceHull M p t.val = faceHull M p (s.val ∩ t.val)

abbrev faceNormal (M : TriangleMesh) (p : M.Vertex → R3) (s : M.triangles) := orientedNormal (physicalFace M p s)

private theorem reverse_crease (e v : Vec) : v ⨯₃ e = (-e) ⨯₃ (v-e) := by
  rw [map_neg,LinearMap.neg_apply,map_sub,cross_self,sub_zero,cross_anticomm]

private theorem normal_ne_left {P Q : Fin 3 → R3} (gen : GeneralPosition P Q) : orientedNormal P ≠ 0 := by
  intro z
  have h := vertex_off_plane gen.swap 0
  rw [z,dotProduct_zero] at h
  exact h rfl

theorem inter_eq_edge {s t : M.triangles} {u : Finset M.Vertex} (different : s ≠ t)
    (card : u.card = 2) (hs : u ⊆ s.val) (ht : u ⊆ t.val) : s.val ∩ t.val = u := by
  have small : (s.val ∩ t.val).card < 3 := by
    by_contra! large
    have same (v : M.triangles) (sub : s.val ∩ t.val ⊆ v.val) : s.val ∩ t.val = v.val :=
      Finset.eq_of_subset_of_card_le sub ((M.card_triangle _ v.2).le.trans large)
    exact different (Subtype.ext ((same s Finset.inter_subset_left).symm.trans (same t Finset.inter_subset_right)))
  exact (Finset.eq_of_subset_of_card_le (Finset.subset_inter hs ht) (by omega)).symm

private theorem triple_hull (M : TriangleMesh) (p : M.Vertex → R3) (s : M.triangles) (i : Fin 3) :
    faceHull M p s.val = convexHull ℝ ({physicalFace M p s (i+1),physicalFace M p s (i+2),physicalFace M p s i} : Set R3) := by
  apply congrArg (convexHull ℝ)
  rw [triangle_labels M s i]
  simp only [image_insert_eq,image_singleton]
  ext
  simp only [physicalFace,mem_insert_iff,mem_singleton_iff]
  tauto

/-- One transverse axis lies along the actual crease, and the two axes obey
both pairs of sheet-normal tests. The original finite edge is returned. -/
theorem first_fold_frame {F G : M.triangles × M.triangles} {x y z : R3}
    (faithful : FaithfulEdges M p) (tf : TransversePair M p F.1 F.2) (tg : TransversePair M p G.1 G.2)
    (hx : x ∈ pairHull M p F) (hy : y ∈ pairHull M p F) (turn : FirstSheetTurn M p F G x y z) :
    ∃ a b : Vec, SheetDirections (faceNormal M p F.1) (faceNormal M p F.2) a b ∧
      SheetDirections (faceNormal M p G.1) (faceNormal M p G.2) a b ∧
      ∃ u v : M.Vertex, u ≠ v ∧ u ∈ F.1.val ∩ G.1.val ∧ v ∈ F.1.val ∩ G.1.val ∧
        ∃ scale : ℝ, scale ≠ 0 ∧ a = scale • (physicalCoordinates (p v) - physicalCoordinates (p u)) := by
  rcases F with ⟨s,t⟩
  rcases G with ⟨s',t'⟩
  obtain ⟨same,ne,h,card,sub,sub',edge,inside,_⟩ := turn
  change t = t' at same
  subst t'
  obtain ⟨i,ei⟩ := missing_vertex M sub card
  obtain ⟨j,ej⟩ := missing_vertex M sub' card
  have shared : ({meshVertex M s (i+1),meshVertex M s (i+2)} : Set M.Vertex) =
      {meshVertex M s' (j+1),meshVertex M s' (j+2)} := by rw [← erased_labels,← erased_labels,ei,ej]
  obtain ⟨start,finish⟩ := mesh_edges_reverse M s s' ne i j shared
  let P := physicalFace M p s
  let R := physicalFace M p s'
  let Q := physicalFace M p t
  have start' : R (j+1) = P (i+2) := congrArg p start
  have finish' : R (j+2) = P (i+1) := congrArg p finish
  let e := orientedSide P i
  let w := oppositeRay P i
  let v := physicalCoordinates (R j) - physicalCoordinates (P (i+1))
  have first : e ⨯₃ w = orientedNormal P := side_cross_ray _ _
  have second : v ⨯₃ e = orientedNormal R := by
    rw [← side_cross_ray R j]
    have er : orientedSide R j = -e := by simp only [orientedSide,e,start',finish',neg_sub]
    have ray : oppositeRay R j = v-e := by
      simp only [oppositeRay,v,e,orientedSide,start']
      abel
    rw [er,ray]
    exact reverse_crease e v
  have gf := physicalFace_general M p tf
  have gg := physicalFace_general M p tg
  have hx' : x ∈ triangleHull P ∩ triangleHull Q := by simpa only [P,Q,physicalFace_hull] using hx
  have hy' : y ∈ triangleHull P ∩ triangleHull Q := by simpa only [P,Q,physicalFace_hull] using hy
  have eh : x ∈ oppositeEdge P i := by simpa only [P,physicalFace_edge,ei] using edge
  have yh : y ∉ oppositeEdge P i := by simpa only [P,physicalFace_edge,ei] using inside
  have trans : e ⬝ᵥ orientedNormal Q ≠ 0 := (physical_chord_sign gf hx' hy' i eh yh).2.1
  have eq := inter_eq_edge ne card sub sub'
  have ha : h.Nonempty := Finset.card_pos.mp (by omega)
  have result := faithful s s' (eq ▸ ha)
  rw [eq,triple_hull M p s i,triple_hull M p s' j] at result
  change convexHull ℝ ({P (i+1),P (i+2),P i} : Set R3) ∩
    convexHull ℝ ({R (j+1),R (j+2),R j} : Set R3) = faceHull M p h at result
  rw [start',finish',Set.insert_comm (P (i+2)) (P (i+1))] at result
  have base : faceHull M p h = segment ℝ (P (i+1)) (P (i+2)) := by
    change convexHull ℝ (p '' (h : Set M.Vertex)) = _
    rw [← ei,erased_labels,image_insert_eq,image_singleton,convexHull_pair]
    rfl
  obtain ⟨scale,axis,nz,d₁,d₂⟩ := directions_of_separated_wings e w v (orientedNormal Q) trans
    (first ▸ normal_ne_left gf) (second ▸ normal_ne_left gg)
    (separated_wings _ _ _ _ (first ▸ normal_ne_left gf) (result.trans base).le)
  have dis : meshVertex M s (i+1) ≠ meshVertex M s (i+2) := fun h => (by fin_cases i <;> decide : i+1 ≠ i+2)
    ((meshOrder M s).injective (Subtype.ext h))
  rw [first] at d₁
  rw [second] at d₂
  refine ⟨scale • e,axis,d₁,d₂,meshVertex M s (i+1),meshVertex M s (i+2),dis,?_,?_,scale,nz,rfl⟩
  · exact Finset.mem_inter.mpr ⟨(meshOrder M s _).2,finish ▸ (show meshVertex M s' (j+2) ∈ s'.val from (meshOrder M s' _).2)⟩
  · exact Finset.mem_inter.mpr ⟨(meshOrder M s _).2,start ▸ (show meshVertex M s' (j+1) ∈ s'.val from (meshOrder M s' _).2)⟩

namespace MeshDiagram
variable {V E : Type*} (D : MeshDiagram M p V E)

/-- A transverse axis pointing along a shared physical edge. -/
def AlongEdge (M : TriangleMesh) (p : M.Vertex → R3) (s t : M.triangles) (a : Vec) : Prop :=
  ∃ u v : M.Vertex, u ≠ v ∧ u ∈ s.val ∩ t.val ∧ v ∈ s.val ∩ t.val ∧
    ∃ r : ℝ, r ≠ 0 ∧ a = r • (physicalCoordinates (p v)-physicalCoordinates (p u))

structure Frames where
  a : V → Vec
  b : V → Vec
  directions : ∀ x e, D.AtEnd e x →
    SheetDirections (faceNormal M p (D.faces e).1) (faceNormal M p (D.faces e).2) (a x) (b x)
  crease : ∀ x, ∃ e k : E, e ≠ k ∧ D.AtEnd e x ∧ D.AtEnd k x ∧
    (((D.faces e).2 = (D.faces k).2 ∧ AlongEdge M p (D.faces e).1 (D.faces k).1 (a x)) ∨
      ((D.faces e).1 = (D.faces k).1 ∧ AlongEdge M p (D.faces e).2 (D.faces k).2 (b x)))

/-- The actual two-sided stars have compatible frames on every endpoint of every
segment. At a fold the relevant axis lies on the observed edge of that sheet. -/
theorem frames_at_nodes (faithful : FaithfulEdges M p) (stars : ∀ x, D.TwoAt x) : Nonempty D.Frames := by
  have axes (x : V) : ∃ a b : Vec,
      (∀ j, D.AtEnd j x → SheetDirections (faceNormal M p (D.faces j).1) (faceNormal M p (D.faces j).2) a b) ∧
      ∃ e k : E, e ≠ k ∧ D.AtEnd e x ∧ D.AtEnd k x ∧
        (((D.faces e).2 = (D.faces k).2 ∧ AlongEdge M p (D.faces e).1 (D.faces k).1 a) ∨
          ((D.faces e).1 = (D.faces k).1 ∧ AlongEdge M p (D.faces e).2 (D.faces k).2 b)) := by
    obtain ⟨e,k,ne,he,hk,all,turn⟩ := stars x
    have hy := D.mem_face (D.across_iff.mp (D.flip (D.across_iff.mpr (And.intro he (rfl : D.other e x = _))))).1
    rcases turn with left|right
    · obtain ⟨a,b,first,last,along⟩ := first_fold_frame faithful (D.transverse e) (D.transverse k) (D.mem_face he) hy left
      refine ⟨a,b,fun j hj => ?_,e,k,ne,he,hk,Or.inl ⟨left.1,along⟩⟩
      rcases all j hj with rfl|rfl <;> assumption
    · have hx := D.mem_face he
      obtain ⟨a,b,first,last,along⟩ := first_fold_frame (F := (D.faces e).swap) (G := (D.faces k).swap)
        faithful (D.transverse e).swap (D.transverse k).swap ⟨hx.2,hx.1⟩ ⟨hy.2,hy.1⟩ right
      refine ⟨b,a,fun j hj => ?_,e,k,ne,he,hk,Or.inr ⟨right.1,along⟩⟩
      rcases all j hj with rfl|rfl
      · exact first.swap
      · exact last.swap
  choose a b directions crease using axes
  exact ⟨⟨a,b,directions,crease⟩⟩

end MeshDiagram

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets
