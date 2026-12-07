-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/TriangulatedFaceTree.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.TreeDisks
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.FaceDisks
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.FlagPartition
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.SurfaceTrees

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology LeanEval.Topology.ClassificationOfSurfaces

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres

open MarkedWeights DiskRegions SurfaceCochains

/-- Regard a subset contained in a larger subspace as a subset of that subspace. -/
def in_subspace {X : Type} [TopologicalSpace X] {A S : Set X} (sub : A ⊆ S) :
    A ≃ₜ (Subtype.val ⁻¹' A : Set S) where
  toFun x := ⟨⟨x.val,sub x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

variable {X : Type} [TopologicalSpace X] (T : GeometricTriangulation X)

noncomputable def markedPairs (P : Finset T.Edge) := P.image Subtype.val

theorem markedPairs_iff (P : Finset T.Edge) (e : T.Edge) : e.val ∈ markedPairs T P ↔ e ∈ P := by
  classical
  constructor
  · intro h
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
    exact (Subtype.ext eq : j = e) ▸ hj
  · exact Finset.mem_image_of_mem _

private theorem mem_dualEnds (e : T.Edge) (s : T.Triangle) : s ∈ dualEnds T e ↔ e.val ⊆ s.val := by
  classical
  simp [dualEnds]

/-- For every complementary dual tree, the entire face side of its cut is
one disk, including all middle intervals on the paired geometric edges. -/
theorem upperRegion_disk [PlaneFacts] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) (body T.faces)]
    (two : ∀ e ∈ T.edges, (T.faces.filter (fun t => e ⊆ t)).card = 2)
    (P : Finset T.Edge) (tree : GrowingTree (dualEnds T) Finset.univ Pᶜ) :
    IsDiskRegion (upperRegion T.faces (markedPairs T P)) := by
  classical
  let M := markedPairs T P
  let D (s : T.Triangle) : Set (body T.faces) := Subtype.val ⁻¹' facePiece M s.val
  have sub (s : T.Triangle) : facePiece M s.val ⊆ body T.faces := fun _ hx =>
    mem_iUnion₂.mpr ⟨s.val,s.property,hx.1⟩
  have disk (s : T.Triangle) : IsDiskRegion (D s) := by
    obtain ⟨e⟩ := facePiece_disk M (T.faces_card _ s.property)
    exact ⟨e.trans (in_subspace (sub s))⟩
  have one (s t : T.Triangle) (ne : s ≠ t) (meet : (D s ∩ D t).Nonempty) :
      ∃ e ∈ Pᶜ, dualEnds T e = {s,t} := by
    obtain ⟨x,hx⟩ := meet
    obtain ⟨a,b,ab,eq,off⟩ := edge_of_facePiece_meeting M (T.faces_card _ s.property)
      (T.faces_card _ t.property) (fun h => ne (Subtype.ext h)) ⟨x.val,hx⟩
    have es : {a,b} ⊆ s.val := eq ▸ Finset.inter_subset_left
    have et : {a,b} ⊆ t.val := eq ▸ Finset.inter_subset_right
    let e : T.Edge := ⟨{a,b},Finset.mem_biUnion.mpr ⟨s.val,s.property,Finset.mem_powersetCard.mpr ⟨es,Finset.card_pair ab⟩⟩⟩
    refine ⟨e,Finset.mem_compl.mpr (fun he => off ((markedPairs_iff T P e).mpr he)),?_⟩
    exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset ((mem_dualEnds T e s).mpr es)
      (Finset.singleton_subset_iff.mpr ((mem_dualEnds T e t).mpr et)))
      (by rw [Finset.card_pair ne]; exact (dual_edge_card T two e).le)).symm
  have arcs (e : T.Edge) (he : e ∈ Pᶜ) (s t : T.Triangle) (ne : s ≠ t) (ends : dualEnds T e = {s,t}) :
      Nonempty (unitInterval ≃ₜ ↑(D s ∩ D t)) := by
    have es := (mem_dualEnds T e s).mp (ends.symm ▸ (by simp : s ∈ ({s,t} : Finset T.Triangle)))
    have et := (mem_dualEnds T e t).mp (ends.symm ▸ (by simp : t ∈ ({s,t} : Finset T.Triangle)))
    have eq : e.val = s.val ∩ t.val := Finset.eq_of_subset_of_card_le (Finset.subset_inter es et)
      (by
        rw [T.edge_card]
        exact distinct_triangle_inter_card (T.faces_card _ s.property) (T.faces_card _ t.property)
          (fun h => ne (Subtype.ext h)))
    obtain ⟨a,b,ab,pair⟩ := Finset.card_eq_two.mp (T.edge_card e)
    have off : {a,b} ∉ M := pair ▸ (fun hm => Finset.mem_compl.mp he ((markedPairs_iff T P e).mp hm))
    have law : facePiece M s.val ∩ facePiece M t.val = middleEdge a b := by
      rw [facePiece_cross M (T.faces_card _ s.property) (T.faces_card _ t.property) ab (eq.symm.trans pair),ite_eq_right off]
    obtain ⟨arc⟩ := middleEdge_arc ab
    have inside := (inter_subset_left : facePiece M s.val ∩ facePiece M t.val ⊆ facePiece M s.val).trans (sub s)
    exact ⟨(arc.trans (Homeomorph.setCongr law.symm)).trans (in_subspace inside)⟩
  have h := union_along_tree D tree (fun s _ => disk s) (fun s _ t _ => one s t) arcs
  have eq : upperRegion T.faces M = ⋃ s ∈ (Finset.univ : Finset T.Triangle), D s := by
    ext w
    constructor
    · rintro ⟨s,hs,hx⟩
      exact mem_iUnion₂.mpr ⟨⟨s,hs⟩,Finset.mem_univ _,hx⟩
    · intro hm
      obtain ⟨s,_,hs⟩ := mem_iUnion₂.mp hm
      exact ⟨s.val,s.property,hs⟩
  exact eq.symm ▸ h

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres
