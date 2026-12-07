-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CutGraph.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.EdgePages
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TriangleSection

/-! The finite graph of crossings in a regular section of a triangulated surface.
Its nodes are the crossing edges, and each incident triangle contributes one neighbor. -/

open Set Geometry LeanEval.KnotTheory Function
open Submission.Obl.Piccirillo__collarTriangulatedRegion (second_boundary_triangle)

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

abbrev Mesh := SimplicialComplex ℝ R3

def thirds (B : Mesh) (p q : R3) : Set R3 := {r | r ≠ p ∧ r ≠ q ∧ {p,q,r} ∈ B.faces}

/-- The incidence data needed for regular plane sections is intrinsic to the
triangulation. It does not require a three-dimensional filling. -/
structure SurfaceTriangles (B : Mesh) : Prop where
  cover : ∀ x ∈ B.space, ∃ s ∈ B.faces, s.card = 3 ∧ x ∈ convexHull ℝ (s : Set R3)
  second : ∀ {p q r : R3}, p ≠ q → r ∈ thirds B p q → ∃ s ∈ thirds B p q, s ≠ r

theorem surfaceTriangles_of_frontier {D : Set R3} (hr : closure (interior D) = D)
    (B : Mesh) (hb : B.faces.Finite) (hS : B.space = frontier D) : SurfaceTriangles B := by
  refine ⟨fun x hx => Submission.Lib.PolyhedralBoundaryTriangles.frontier_covered_by_triangles
    hr B hb hS x (hS ▸ hx),?_⟩
  intro p q r hpq hm
  obtain ⟨s,hs₁,hs₂,hsr,hs₃⟩ := second_boundary_triangle hr B hb hS hpq hm.1.symm hm.2.1.symm hm.2.2
  exact ⟨s,⟨hs₁,hs₂,hs₃⟩,hsr⟩

structure CutEdge (B : Mesh) (l : R3 →ᵃ[ℝ] ℝ) (c : ℝ) where
  lo : R3
  hi : R3
  below : l lo < c
  above : c < l hi
  incident : (thirds B lo hi).Nonempty

variable {B : Mesh} {l : R3 →ᵃ[ℝ] ℝ} {c : ℝ}

theorem CutEdge.ext' {e f : CutEdge B l c} (hlo : e.lo = f.lo) (hhi : e.hi = f.hi) : e = f := by
  cases e
  cases f
  congr

theorem CutEdge.ne (e : CutEdge B l c) : e.lo ≠ e.hi :=
  fun h => (e.below.trans e.above).ne (congrArg l h)

noncomputable def nodes (e : CutEdge B l c) : Finset R3 := {e.lo,e.hi}

theorem vertex_of_face {s : Finset R3} (hs : s ∈ B.faces) {x : R3} (hx : x ∈ s) : x ∈ B.vertices := by
  rw [B.vertices_eq]
  exact mem_iUnion₂.mpr ⟨s,hs,hx⟩

theorem CutEdge.edge_face (e : CutEdge B l c) : nodes e ∈ B.faces := by
  classical
  obtain ⟨r,_,_,hf⟩ := e.incident
  exact B.down_closed hf (by simp [nodes]) (by simp [nodes])

theorem finite_crossings (hB : B.faces.Finite) : Finite (CutEdge B l c) := by
  classical
  have hv : B.vertices.Finite := B.vertices_eq ▸ hB.biUnion (fun s _ => s.finite_toSet)
  let := hv.to_subtype
  let pair (e : CutEdge B l c) : B.vertices × B.vertices :=
    (⟨e.lo,vertex_of_face e.edge_face (by simp [nodes])⟩, ⟨e.hi,vertex_of_face e.edge_face (by simp [nodes])⟩)
  exact Finite.of_injective pair (fun _ _ he =>
    CutEdge.ext' (congrArg (fun z : B.vertices × B.vertices => z.1.val) he)
      (congrArg (fun z : B.vertices × B.vertices => z.2.val) he))

private theorem replace_lo {p q w : R3} (hpq : p ≠ q) (hw : w ∈ thirds B p q) : p ∈ thirds B w q := by
  refine ⟨hw.1.symm,hpq,?_⟩
  convert hw.2.2 using 1
  ext x
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

private theorem replace_hi {p q w : R3} (hpq : p ≠ q) (hw : w ∈ thirds B p q) : q ∈ thirds B p w := by
  refine ⟨hpq.symm,hw.2.1.symm,?_⟩
  simpa only [Finset.pair_comm] using hw.2.2

/-- Two crossing edges are adjacent if they are in the same triangle. -/
def cutGraph (B : Mesh) (l : R3 →ᵃ[ℝ] ℝ) (c : ℝ) : SimpleGraph (CutEdge B l c) where
  Adj e f := (f.lo = e.lo ∧ f.hi ∈ thirds B e.lo e.hi) ∨
    (f.hi = e.hi ∧ f.lo ∈ thirds B e.lo e.hi)
  symm := ⟨by
    intro e f h
    rcases h with ⟨hlo,hw⟩ | ⟨hhi,hw⟩
    · exact Or.inl ⟨hlo.symm,hlo ▸ replace_hi e.ne hw⟩
    · exact Or.inr ⟨hhi.symm,hhi ▸ replace_lo e.ne hw⟩⟩
  loopless := ⟨fun _ h => h.elim (fun v => v.2.2.1 rfl) (fun v => v.2.1 rfl)⟩

def Regular (B : Mesh) (l : R3 →ᵃ[ℝ] ℝ) (c : ℝ) := ∀ v ∈ B.vertices, l v ≠ c

/-- The other crossing edge of a triangle sharing e. -/
noncomputable def nextEdge (hreg : Regular B l c) (e : CutEdge B l c)
    (w : thirds B e.lo e.hi) : CutEdge B l c :=
  if h : l w.val < c then ⟨w.val,e.hi,h,e.above,⟨e.lo,replace_lo e.ne w.2⟩⟩
  else ⟨e.lo,w.val,e.below,lt_of_le_of_ne (not_lt.mp h)
    (hreg w.val (vertex_of_face w.2.2.2 (by simp))).symm,⟨e.hi,replace_hi e.ne w.2⟩⟩

theorem nextEdge_adj (hreg : Regular B l c) (e : CutEdge B l c) (w : thirds B e.lo e.hi) :
    (cutGraph B l c).Adj e (nextEdge hreg e w) := by
  unfold nextEdge
  split
  · exact Or.inr ⟨rfl,w.2⟩
  · exact Or.inl ⟨rfl,w.2⟩

theorem nextEdge_injective (hreg : Regular B l c) (e : CutEdge B l c) : Injective (nextEdge hreg e) := by
  intro r s he
  unfold nextEdge at he
  split_ifs at he with hr hs hs
  · exact Subtype.ext (congrArg CutEdge.lo he)
  · exact (r.2.1 (congrArg CutEdge.lo he)).elim
  · exact (s.2.1 (congrArg CutEdge.lo he).symm).elim
  · exact Subtype.ext (congrArg CutEdge.hi he)

theorem neighborSet_range (hreg : Regular B l c) (e : CutEdge B l c) :
    (cutGraph B l c).neighborSet e = range (nextEdge hreg e) := by
  ext f
  constructor
  · intro h
    rcases h with ⟨hlo,hw⟩ | ⟨hhi,hw⟩
    · exact ⟨⟨_,hw⟩,by simp only [nextEdge,dite_eq_right (not_lt.mpr f.above.le)]; exact CutEdge.ext' hlo.symm rfl⟩
    · exact ⟨⟨_,hw⟩,by simp only [nextEdge,dite_eq_left f.below]; exact CutEdge.ext' rfl hhi.symm⟩
  · rintro ⟨w,rfl⟩
    exact nextEdge_adj hreg e w

/-- Every connected component is a cycle, with neither an endpoint nor a branch. -/
theorem mesh_two_neighbors (hT : SurfaceTriangles B)
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B.space] (hreg : Regular B l c) (e : CutEdge B l c) :
    ∃ a b, a ≠ b ∧ (cutGraph B l c).neighborSet e = {a,b} := by
  classical
  obtain ⟨r,hr⟩ := e.incident
  obtain ⟨s,⟨hs₁,hs₂,hs₃⟩,hsr⟩ := hT.second e.ne hr
  let a : thirds B e.lo e.hi := ⟨r,hr⟩
  let b : thirds B e.lo e.hi := ⟨s,hs₁,hs₂,hs₃⟩
  have hab : a ≠ b := fun h => hsr (congrArg Subtype.val h).symm
  have hand (w : thirds B e.lo e.hi) : w = a ∨ w = b :=
    (only_two_pages B e.ne hr.1.symm hr.2.1.symm hs₁.symm hs₂.symm hsr.symm hr.2.2 hs₃
      w.2.1.symm w.2.2.1.symm w.2.2.2).imp Subtype.ext Subtype.ext
  refine ⟨_,_,(nextEdge_injective hreg e).ne hab,?_⟩
  rw [neighborSet_range hreg]
  ext f
  constructor
  · rintro ⟨w,rfl⟩
    rcases hand w with rfl | rfl <;> simp
  · rintro (rfl | h)
    · exact mem_range_self a
    · exact h.symm ▸ mem_range_self b

theorem cutGraph_two_neighbors {D : Set R3} (hD : closure (interior D) = D)
    (hB : B.faces.Finite) (hS : B.space = frontier D)
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B.space] (hreg : Regular B l c) (e : CutEdge B l c) :
    ∃ a b, a ≠ b ∧ (cutGraph B l c).neighborSet e = {a,b} := by
  exact mesh_two_neighbors (surfaceTriangles_of_frontier hD B hB hS) hreg e

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
