-- Adapted from this LOT tree, o154/efd26ca at efd26ca, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/FaceTiling.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.FaceCrosscuts

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Formulas)
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

/-- The actual arcs on the physical surface, with their ordered coarse
subdivisions. The relative interiors of the original coarse triangles carry
the open subarcs. -/
structure SurfaceCuts (K : Mesh) (n : ℕ) where
  path : Fin n → ℝ → R3
  gaps : ∀ i, FaceGaps K (path i)
  continuous : ∀ i, Continuous (path i)
  polygonal : ∀ i, Formulas (path i)
  injective : ∀ i, InjOn (path i) (Icc 0 1)
  start : ∀ i, path i 0 ∈ edgeSkeleton K
  finish : ∀ i, path i 1 ∈ edgeSkeleton K
  off_vertices : ∀ i t, t ∈ Icc (0:ℝ) 1 → path i t ∉ K.vertices
  disjoint : ∀ i j, i ≠ j → Disjoint (path i '' Icc 0 1) (path j '' Icc 0 1)

abbrev CoarseTriangle (K : Mesh) := {s : Finset R3 // s ∈ K.faces ∧ s.card = 3}

theorem finite_coarse_triangles {K : Mesh} (fin : K.faces.Finite) : Finite (CoarseTriangle K) :=
  (show {s ∈ K.faces | s.card = 3}.Finite from fin.subset fun _ hs => hs.1).to_subtype

namespace SurfaceCuts

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

abbrev Arc := Σ i, Fin ((D.gaps i).cuts.card+1)

def host (a : D.Arc) : CoarseTriangle K :=
  ⟨(D.gaps a.1).face a.2,(D.gaps a.1).member _,(D.gaps a.1).triangle _⟩

def trace (a : D.Arc) : Set R3 :=
  D.path a.1 '' (D.gaps a.1).order.closedGap a.2

theorem trace_in_face (a : D.Arc) : D.trace a ⊆ convexHull ℝ ((D.host a).val : Set R3) :=
  ((D.gaps a.1).closed_arc a.2).image_subset

theorem trace_nonempty (a : D.Arc) : (D.trace a).Nonempty :=
  (nonempty_Icc.mpr ((D.gaps a.1).order.increasing a.2).le).image _

abbrev InFace (t : CoarseTriangle K) := {a : D.Arc // D.host a = t}

noncomputable def faceChart (t : CoarseTriangle K) : TriangleSheet t.val :=
  (triangle_sheet t.property.2 (K.indep t.property.1)).some

noncomputable def planeArc (t : CoarseTriangle K) (a : D.InFace t) : Set Plane :=
  (faceChart t).project '' D.trace a.val

theorem proper (t : CoarseTriangle K) (a : D.InFace t) :
    ∃ p q, IsCrosscut (frontier (faceChart t).body) (D.planeArc t a) p q := by
  obtain ⟨⟨i,j⟩,rfl⟩ := a
  have h := (D.gaps i).proper_subarc (D.continuous i) (D.injective i) (D.polygonal i)
    (D.start i) (D.finish i) (D.off_vertices i) j (faceChart (D.host ⟨i,j⟩))
  exact ⟨_,_,(Set.image_comp _ _ _).symm ▸ h⟩

theorem trace_disjoint {a b : D.Arc} (ne : a ≠ b) (same : D.host a = D.host b) :
    Disjoint (D.trace a) (D.trace b) := by
  rcases a with ⟨i,u⟩
  rcases b with ⟨j,v⟩
  by_cases ij : i = j
  · subst j
    exact (D.gaps i).disjoint u v (fun e => ne (e ▸ rfl)) (congrArg Subtype.val same)
  · exact (D.disjoint i j ij).mono (image_mono ((D.gaps i).order.closedGap_subset u))
      (image_mono ((D.gaps j).order.closedGap_subset v))

theorem planeArc_disjoint (t : CoarseTriangle K) {a b : D.InFace t} (ne : a ≠ b) :
    Disjoint (D.planeArc t a) (D.planeArc t b) := by
  have away := D.trace_disjoint (fun eq => ne (Subtype.ext eq)) (a.property.trans b.property.symm)
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨y,hy,ey⟩ ⟨z,hz,ez⟩
  have sub (c : D.InFace t) := D.trace_in_face c.val
  have same := (faceChart t).project_inj (a.property ▸ sub a hy) (b.property ▸ sub b hz) (ey.trans ez.symm)
  exact Set.disjoint_left.mp away hy (same ▸ hz)

noncomputable def cutSet (t : CoarseTriangle K) : Finset (Set Plane) := by
  classical
  exact Finset.univ.image (D.planeArc t)

theorem cutSet_card (t : CoarseTriangle K) : (D.cutSet t).card = Nat.card (D.InFace t) := by
  classical
  have inj : Function.Injective (D.planeArc t) := by
    intro a b eq
    by_contra ne
    have dis := D.planeArc_disjoint t ne
    obtain ⟨x,hx⟩ := (D.trace_nonempty a.val).image (faceChart t).project
    exact Set.disjoint_left.mp dis hx (eq ▸ hx)
  simp [cutSet,Finset.card_image_of_injective _ inj,Nat.card_eq_fintype_card]

noncomputable def disks (t : CoarseTriangle K) : JordanPieces.Partition (frontier (faceChart t).body) (D.cutSet t) := by
  classical
  apply Nonempty.some
  apply JordanPieces.cut_jordan_disk _ (faceChart t).body_jordan.1
  · rintro P hp
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
    exact D.proper t a
  · intro P hp Q hq ne
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hq
    exact D.planeArc_disjoint t (fun eq => ne (congrArg _ eq))

abbrev Tile := Σ t : CoarseTriangle K, (D.disks t).rims

theorem tile_count (fin : K.faces.Finite) :
    Nat.card D.Tile = Nat.card (CoarseTriangle K) + n + ∑ i : Fin n, (D.gaps i).cuts.card := by
  classical
  let := finite_coarse_triangles fin
  let := Fintype.ofFinite (CoarseTriangle K)
  have fibers : (∑ t : CoarseTriangle K, Nat.card (D.InFace t)) = Nat.card D.Arc := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv D.host)
  have arc_count : Nat.card D.Arc = (∑ i : Fin n, (D.gaps i).cuts.card) + n := by
    rw [Nat.card_sigma]
    simp [Finset.sum_add_distrib]
  change Nat.card (Σ t : CoarseTriangle K, (D.disks t).rims) = _
  rw [Nat.card_sigma]
  have counts (t : CoarseTriangle K) : Nat.card (D.disks t).rims = Nat.card (D.InFace t) + 1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,(D.disks t).count,D.cutSet_card]
  simp_rw [counts]
  rw [Finset.sum_add_distrib,fibers,arc_count]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,← Nat.card_eq_fintype_card]
  omega

end SurfaceCuts
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
