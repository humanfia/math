-- Adapted from this LOT tree, o154/45e6b78 at 45e6b78, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/CompactMeshBand.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.MeasuredLevels
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PolarShell

open Set Metric Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
open Submission.Lib.RelativeDiskApproximation (polyhedral_neighborhood)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

theorem compact_finite_mesh (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite) : IsCompact K.space :=
  fin.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ

private theorem cuts_intersection {S T : Set R3} (s : HasCutPlanes S) (t : HasCutPlanes T) :
    HasCutPlanes (S ∩ T) := by
  classical
  obtain ⟨F,hF⟩ := s
  obtain ⟨G,hG⟩ := t
  exact ⟨F ∪ G,fun A h => (hF A (Finset.union_subset_iff.mp h).1).inter
    (hG A (Finset.union_subset_iff.mp h).2)⟩

/-- A compact part of the physical surface, retaining a whole neighborhood
of the prescribed inner shell. Every clipped coarse face is a subcomplex,
and the previous polar mark remains a subcomplex. -/
structure MeshBand (K J : SimplicialComplex ℝ R3) (inner outer : Set R3) where
  P : Set R3
  compact : IsCompact P
  cuts : HasCutPlanes P
  covers : inner ⊆ interior P
  inside : P ⊆ outer
  surface : SimplicialComplex ℝ R3
  polar : SimplicialComplex ℝ R3
  finite : surface.faces.Finite
  space : surface.space = K.space ∩ P
  polar_le : polar ≤ surface
  polar_space : polar.space = J.space ∩ P
  faces : K.faces → SimplicialComplex ℝ R3
  face_le : ∀ t, faces t ≤ surface
  face_space : ∀ t, (faces t).space = convexHull ℝ (t.val : Set R3) ∩ P
  refine : ∀ s ∈ surface.faces, ∃ t ∈ K.faces, convexHull ℝ (s : Set R3) ⊆ convexHull ℝ (t : Set R3)

theorem restrict_mesh_to_band (K J : SimplicialComplex ℝ R3) (fin : K.faces.Finite) (sub : J ≤ K)
    {inner outer : Set R3} (ci : IsCompact inner) (oo : IsOpen outer) (fit : inner ⊆ outer) :
    Nonempty (MeshBand K J inner outer) := by
  classical
  obtain ⟨P,cp,cut,contains,inside⟩ := polyhedral_neighborhood ci oo fit
  let D := K.space ∩ P
  have compactD := (compact_finite_mesh K fin).inter_right cp.isClosed
  let : Finite K.faces := fin.to_subtype
  let marks (i : Option K.faces) : Set R3 := i.elim J.space (fun t => convexHull ℝ (t.val : Set R3))
  have cm (i : Option K.faces) : HasCutPlanes (marks i) := by
    cases i with
    | none => exact cuts_complex J (fin.subset sub)
    | some t => exact cuts_convexHull t.val
  obtain ⟨B,M,fb,bs,marked,_,carry⟩ := triangulate_measured_with_carriers compactD
    (cuts_intersection (cuts_complex K fin) cut) (fun e : Empty => nomatch e)
    (fun e => nomatch e) (fun e => nomatch e) marks cm
  have region {S : Set R3} (ss : S ⊆ K.space) : D ∩ S = S ∩ P := by
    ext z
    exact ⟨fun hz => ⟨hz.2,hz.1.2⟩,fun hz => ⟨⟨ss hz.1,hz.2⟩,hz.1⟩⟩
  have jsub : J.space ⊆ K.space := by
    intro x hx
    obtain ⟨t,ht,xt⟩ := J.mem_space_iff.mp hx
    exact K.convexHull_subset_space (sub ht) xt
  refine ⟨⟨P,cp,cut,contains,inside,B,M none,fb,bs,(marked none).1,(marked none).2.trans (region jsub),
    fun t => M (some t),fun t => (marked (some t)).1,
    fun t => (marked (some t)).2.trans (region (K.convexHull_subset_space t.property)),?_⟩⟩
  intro s hs
  obtain ⟨x,hx,hit⟩ := carry s hs
  obtain ⟨t,ht,xt⟩ := K.mem_space_iff.mp hx.1
  exact ⟨t,ht,hit (some ⟨t,ht⟩) xt⟩

/-- The new boundary is outside a shell of half the original width. The entire
coarse surface to be cut by later levels lies within the original chart shell. -/
theorem restrict_radial_mesh (h : R3 ≃ₜ R3) (K J : SimplicialComplex ℝ R3)
    (fin : K.faces.Finite) (sub : J ≤ K) {d : ℝ} (hd : 0 < d) :
    Nonempty (MeshBand K J (h '' radialShell (d/2)) (h '' {x | ‖x‖ ∈ Ioo (1-d) (1+d)})) := by
  apply restrict_mesh_to_band K J fin sub ((radialShell_compact _).image h.continuous)
    (h.isOpenMap _ (isOpen_Ioo.preimage continuous_norm))
  apply image_mono
  intro x hx
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

/-- A fine face has one old face containing its entire closed hull. -/
theorem MeasuredLevels.refines_of_face_marks {κ : Type*} {marks : κ → Set R3} {D C : Set R3}
    {f g : R3 → ℝ} {old : Set ℝ} {a b : ℝ} {n : ℕ}
    (m : MeasuredLevels marks D C f g old a b n) (B : SimplicialComplex ℝ R3) (inside : D ⊆ B.space)
    (mark : ∀ t ∈ B.faces, ∃ j, marks j = convexHull ℝ (t : Set R3)) :
    ∀ s ∈ m.K.faces, ∃ t ∈ B.faces, convexHull ℝ (s : Set R3) ⊆ convexHull ℝ (t : Set R3) := by
  intro s hs
  obtain ⟨x,hx,carry⟩ := m.carrier s hs
  obtain ⟨t,ht,xt⟩ := B.mem_space_iff.mp (inside hx)
  obtain ⟨j,eq⟩ := mark t ht
  exact ⟨t,ht,eq ▸ carry j (eq.symm ▸ xt)⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
