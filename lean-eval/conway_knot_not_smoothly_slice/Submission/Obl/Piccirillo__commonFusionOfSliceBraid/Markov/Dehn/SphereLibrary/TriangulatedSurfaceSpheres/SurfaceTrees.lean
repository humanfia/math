-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/SurfaceTrees.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.GrowingTree
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.SurfaceIncidenceRank

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Matrix LeanEval.Topology.ClassificationOfSurfaces

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.SurfaceCochains

variable {X : Type} [TopologicalSpace X] (T : GeometricTriangulation X)

def usedEnd (e : T.Edge) (v : T.Vertex) (hv : v ∈ e.val) : ↥(used T) := ⟨v,by
  obtain ⟨t,ht,et⟩ := Finset.mem_biUnion.mp e.property
  exact Finset.mem_biUnion.mpr ⟨t,ht,(Finset.mem_powersetCard.mp et).1 hv⟩⟩

noncomputable def primalEnds (e : T.Edge) : Finset ↥(used T) :=
  {usedEnd T e _ (T.edgeSource_mem e),usedEnd T e _ (T.edgeTarget_mem e)}

theorem primal_sides (e : T.Edge) : (primalEnds T e).card = 2 :=
  Finset.card_pair (fun h => (T.edgeSource_ne_edgeTarget e) (congrArg Subtype.val h))

theorem primal_sum (b : ↥(used T) → ZMod 2) (e : T.Edge) :
    vertexCoboundary T b e = ∑ v ∈ primalEnds T e, b v := by
  rw [primalEnds,Finset.sum_pair (fun h => (T.edgeSource_ne_edgeTarget e) (congrArg Subtype.val h))]
  rfl

noncomputable def dualEnds (e : T.Edge) : Finset T.Triangle := by
  classical exact Finset.univ.filter (fun t : T.Triangle => e.val ⊆ t.val)

private theorem sum_of_two_equal {α : Type} [DecidableEq α] {F : Finset α} (two : F.card = 2)
    {b : α → ZMod 2} (eq : ∀ i ∈ F, ∀ j ∈ F, b i = b j) : ∑ i ∈ F, b i = 0 := by
  obtain ⟨i,j,ij,rfl⟩ := Finset.card_eq_two.mp two
  rw [Finset.sum_pair ij,eq i (by simp) j (by simp)]
  exact (congrArg (b j + ·) (ZMod.neg_eq_self_mod_two _).symm).trans (add_neg_cancel _)

private theorem orthogonal (u : T.Triangle → ZMod 2) (b : ↥(used T) → ZMod 2) :
    dotProduct ((incidentMatrix T).transpose.mulVecLin u) (vertexCoboundary T b) = 0 := by
  have z : faceCoboundary T (vertexCoboundary T b) = 0 :=
    LinearMap.mem_ker.mp (vertex_range_le_ker T (LinearMap.mem_range_self _ _))
  rw [face_as_matrix,Matrix.mulVecLin_apply] at z
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_transpose,← Matrix.dotProduct_mulVec,z,dotProduct_zero]

/-- Edges complementary to any primal spanning tree connect the triangles.
A binary cut supported on the tree pairs to zero with every vertex coboundary;
assigning one on a single tree edge detects every such cut. -/
theorem dual_connected_off_tree (dual : TriangleFamily.IsDualConnected T.faces)
    (two : ∀ e ∈ T.edges, (T.faces.filter (fun t => e ⊆ t)).card = 2)
    {P : Finset T.Edge} (tree : GrowingTree (primalEnds T) Finset.univ P)
    (b : T.Triangle → ZMod 2) (same : ∀ e ∈ Pᶜ, ∀ t ∈ dualEnds T e, ∀ s ∈ dualEnds T e, b t = b s) :
    b.IsConst := by
  classical
  let d := (incidentMatrix T).transpose.mulVecLin b
  have off (e : T.Edge) (he : e ∉ P) : d e = 0 :=
    (dual_sum T b e).trans (sum_of_two_equal (dual_edge_card T two e) (same e (Finset.mem_compl.mpr he)))
  apply face_kernel_constant T dual two b
  ext e
  change d e = 0
  by_cases he : e ∈ P
  · let u (j : T.Edge) : ZMod 2 := if j = e then 1 else 0
    obtain ⟨v,form⟩ := tree.realize_edges u
    have law {j} (hj : j ∈ P) : vertexCoboundary T v j = u j := (primal_sum T v j).trans (form j hj)
    have sum := orthogonal T b v
    change ∑ j, d j * vertexCoboundary T v j = 0 at sum
    rw [Finset.sum_eq_single e,law he,show u e = 1 by simp [u],mul_one] at sum
    · exact sum
    · intro j _ ne
      by_cases hj : j ∈ P
      · simp [law hj,u,ne]
      · simp [off j hj]
    · simp
  · exact off e he

/-- In Euler characteristic two the edges split into a spanning tree on the
used vertices and a complementary spanning tree on the triangles. Both come
with an assembly adding a single new vertex (or face) at every step. -/
theorem trees_of_euler [Nonempty X] (dual : TriangleFamily.IsDualConnected T.faces)
    (two : ∀ e ∈ T.edges, (T.faces.filter (fun t => e ⊆ t)).card = 2)
    (euler : T.edges.card + 2 = (used T).card + T.faces.card) :
    ∃ P : Finset T.Edge, GrowingTree (primalEnds T) Finset.univ P ∧ GrowingTree (dualEnds T) Finset.univ Pᶜ := by
  classical
  obtain ⟨s,hs⟩ := T.faces_nonempty
  let : Nonempty T.Triangle := ⟨⟨s,hs⟩⟩
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < s.card by rw [T.faces_card _ hs]; decide)
  let : Nonempty ↥(used T) := ⟨⟨v,Finset.mem_biUnion.mpr ⟨s,hs,hv⟩⟩⟩
  obtain ⟨P,_,tree⟩ := GrowingTree.exists_spanning (primalEnds T) Finset.univ (fun e _ => primal_sides T e)
    (fun b eq => vertex_kernel_constant T dual b (funext (fun e =>
      (primal_sum T b e).trans (sum_of_two_equal (primal_sides T e) (eq e (Finset.mem_univ _))))))
  obtain ⟨D,sub,twoTree⟩ := GrowingTree.exists_spanning (dualEnds T) Pᶜ (fun e _ => dual_edge_card T two e)
    (dual_connected_off_tree T dual two tree)
  have pc := tree.card
  have dc := twoTree.card
  simp only [Finset.card_univ,Fintype.card_coe] at pc dc
  have cover : D = Pᶜ := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_compl,Fintype.card_coe]
    omega)
  exact ⟨P,tree,cover ▸ twoTree⟩

theorem trees_of_double_cover_sections [PlaneFacts] [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    (split : DoubleCoverSections X) :
    ∃ P : Finset T.Edge, GrowingTree (primalEnds T) Finset.univ P ∧ GrowingTree (dualEnds T) Finset.univ Pᶜ := by
  obtain ⟨inc,_,two⟩ := closed_surface_incidence T
  exact trees_of_euler T inc.dual_connected two (euler_of_double_cover_sections T split)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.SurfaceCochains
