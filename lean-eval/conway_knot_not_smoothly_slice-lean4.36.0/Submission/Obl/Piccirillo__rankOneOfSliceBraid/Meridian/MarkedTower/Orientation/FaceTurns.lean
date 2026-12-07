-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/FaceTurns.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/FaceTurns.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/FaceTurns.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.MeshChords

/-! The signed continuation test depends only on the common edge and the three active faces. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Moise (TriangleMesh)

noncomputable section
variable {M : TriangleMesh} {p : M.Vertex → R3}

theorem TransversePair.swap {s t : M.triangles} (h : TransversePair M p s t) : TransversePair M p t s :=
  ⟨h.1.symm,fun u sub => h.2 u (Finset.union_comm s.val t.val ▸ sub)⟩

theorem OppositeSigns.neg {a b : ℝ} (h : OppositeSigns a b) : OppositeSigns (-a) (-b) := by
  rcases h with ⟨pa,nb⟩|⟨na,pb⟩
  · exact Or.inr ⟨neg_neg_of_pos pa,neg_pos.mpr nb⟩
  · exact Or.inl ⟨neg_pos.mpr na,neg_neg_of_pos pb⟩

theorem erased_labels (M : TriangleMesh) (s : M.triangles) (i : Fin 3) :
    ((s.val.erase (meshVertex M s i) : Finset M.Vertex) : Set M.Vertex) =
      {meshVertex M s (i+1),meshVertex M s (i+2)} := by
  have inj : Injective (meshVertex M s) := fun a b eq => (meshOrder M s).injective (Subtype.ext eq)
  have one : meshVertex M s (i+1) ≠ meshVertex M s i := fun eq => (by fin_cases i <;> decide : i+1 ≠ i) (inj eq)
  have two : meshVertex M s (i+2) ≠ meshVertex M s i := fun eq => (by fin_cases i <;> decide : i+2 ≠ i) (inj eq)
  ext z
  change (z ∈ s.val.erase (meshVertex M s i)) ↔ _
  rw [Finset.mem_erase]
  change (_ ∧ z ∈ (s.val : Set M.Vertex)) ↔ _
  rw [triangle_labels M s i]
  simp only [mem_insert_iff,mem_singleton_iff]
  grind

theorem missing_vertex (M : TriangleMesh) {s : M.triangles} {e : Finset M.Vertex}
    (sub : e ⊆ s.val) (two : e.card = 2) : ∃ i : Fin 3, s.val.erase (meshVertex M s i) = e := by
  have one : (s.val \ e).card = 1 := by rw [Finset.card_sdiff_of_subset sub,M.card_triangle _ s.2,two]
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp one
  have mem : a ∈ s.val \ e := ha ▸ Finset.mem_singleton_self _
  obtain ⟨i,eq⟩ := (meshOrder M s).surjective ⟨a,(Finset.mem_sdiff.mp mem).1⟩
  have val : meshVertex M s i = a := congrArg Subtype.val eq
  refine ⟨i,?_⟩
  rw [val]
  ext x
  rw [Finset.mem_erase]
  constructor
  · rintro ⟨ne,hx⟩
    by_contra he
    have outside : x ∈ s.val \ e := Finset.mem_sdiff.mpr ⟨hx,he⟩
    rw [ha,Finset.mem_singleton] at outside
    exact ne outside
  · intro hx
    exact ⟨fun eq => (Finset.mem_sdiff.mp mem).2 (eq ▸ hx),sub hx⟩

/-- Two consecutive segments meet on an edge of the first sheet and in the same
triangle on the second. The remote endpoints have left the common edge. -/
def FirstSheetTurn (M : TriangleMesh) (p : M.Vertex → R3) (F G : M.triangles × M.triangles)
    (x y z : R3) : Prop :=
  F.2 = G.2 ∧ F.1 ≠ G.1 ∧ ∃ e : Finset M.Vertex, e.card = 2 ∧ e ⊆ F.1.val ∧ e ⊆ G.1.val ∧
    x ∈ faceHull M p e ∧ y ∉ faceHull M p e ∧ z ∉ faceHull M p e

abbrev pairHull (M : TriangleMesh) (p : M.Vertex → R3) (F : M.triangles × M.triangles) :=
  faceHull M p F.1.val ∩ faceHull M p F.2.val

private theorem first_sheet_signs {F G : M.triangles × M.triangles} {x y z : R3}
    (tf : TransversePair M p F.1 F.2) (tg : TransversePair M p G.1 G.2)
    (hx : x ∈ pairHull M p F) (hy : y ∈ pairHull M p F)
    (hx' : x ∈ pairHull M p G) (hz : z ∈ pairHull M p G) (turn : FirstSheetTurn M p F G x y z) :
    OppositeSigns (meshChordSign M p F.1 F.2 x y) (meshChordSign M p G.1 G.2 x z) := by
  rcases F with ⟨s,t⟩
  rcases G with ⟨s',t'⟩
  obtain ⟨same,ne,e,two,sub,sub',he,away,away'⟩ := turn
  change t = t' at same
  subst t'
  obtain ⟨i,ei⟩ := missing_vertex M sub two
  obtain ⟨j,ej⟩ := missing_vertex M sub' two
  apply mesh_chords_opposite M p ne tf tg hx hy hx' hz i j
  · rw [← erased_labels,← erased_labels,ei,ej]
  · exact ei ▸ he
  · exact ei ▸ away
  · exact ej ▸ he
  · exact ej ▸ away'

theorem meshChordSign_swap (F : M.triangles × M.triangles) (x y : R3) :
    meshChordSign M p F.2 F.1 x y = -meshChordSign M p F.1 F.2 x y := chordSign_swap _ _ _ _

/-- A true edge crossing in either sheet has exactly opposite signs on its two incident segments. -/
theorem signs_at_turn {F G : M.triangles × M.triangles} {x y z : R3}
    (tf : TransversePair M p F.1 F.2) (tg : TransversePair M p G.1 G.2)
    (hx : x ∈ pairHull M p F) (hy : y ∈ pairHull M p F) (hx' : x ∈ pairHull M p G) (hz : z ∈ pairHull M p G)
    (turn : FirstSheetTurn M p F G x y z ∨ FirstSheetTurn M p F.swap G.swap x y z) :
    OppositeSigns (meshChordSign M p F.1 F.2 x y) (meshChordSign M p G.1 G.2 x z) := by
  rcases turn with left|right
  · exact first_sheet_signs tf tg hx hy hx' hz left
  · have h := first_sheet_signs (F := F.swap) (G := G.swap) tf.swap tg.swap
      ⟨hx.2,hx.1⟩ ⟨hy.2,hy.1⟩ ⟨hx'.2,hx'.1⟩ ⟨hz.2,hz.1⟩ right
    simpa only [Prod.fst_swap,Prod.snd_swap,meshChordSign_swap,neg_neg] using h.neg

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets
