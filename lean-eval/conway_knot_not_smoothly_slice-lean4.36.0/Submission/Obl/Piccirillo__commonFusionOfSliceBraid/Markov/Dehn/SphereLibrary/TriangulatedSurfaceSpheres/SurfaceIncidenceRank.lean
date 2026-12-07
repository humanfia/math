-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/SurfaceIncidenceRank.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.SurfaceCochains

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function LeanEval.Topology.ClassificationOfSurfaces

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.SurfaceCochains

variable {X : Type} [TopologicalSpace X] (T : GeometricTriangulation X)

private theorem twice (r : ZMod 2) : r+r=0 :=
  (congrArg (r + ·) (ZMod.neg_eq_self_mod_two r).symm).trans (add_neg_cancel r)

private theorem eq_of_plus_zero {s t : ZMod 2} (h : s+t=0) : s=t :=
  (eq_neg_of_add_eq_zero_left h).trans (ZMod.neg_eq_self_mod_two t)

noncomputable def extLabel (b : ↥(used T) → ZMod 2) (v : T.Vertex) : ZMod 2 :=
  if h : v ∈ used T then b ⟨v,h⟩ else 0

theorem vertex_sum (b : ↥(used T) → ZMod 2) (e : T.Edge) :
    vertexCoboundary T b e = ∑ v ∈ e.val, extLabel T b v := by
  classical
  have use (v) (hv : v ∈ e.val) : v ∈ used T := by
    obtain ⟨t,ht,he⟩ := Finset.mem_biUnion.mp e.property
    exact Finset.mem_biUnion.mpr ⟨t,ht,(Finset.mem_powersetCard.mp he).1 hv⟩
  rw [T.edge_eq_pair e,Finset.sum_pair (T.edgeSource_ne_edgeTarget e)]
  simp only [extLabel,dite_eq_left (use _ (T.edgeSource_mem e)),dite_eq_left (use _ (T.edgeTarget_mem e))]
  rfl

theorem pair_gradient (b : ↥(used T) → ZMod 2) {i j : T.Vertex} (edge : {i,j} ∈ T.edges) :
    pairValue T (vertexCoboundary T b) i j = extLabel T b i + extLabel T b j := by
  classical
  have ij : i ≠ j := by rintro rfl; simpa using T.edge_card ⟨_,edge⟩
  simp only [pairValue,dite_eq_left edge,vertex_sum,Finset.sum_pair ij]

theorem vertex_range_le_ker : (vertexCoboundary T).range ≤ (faceCoboundary T).ker := by
  classical
  rintro _ ⟨b,rfl⟩
  apply LinearMap.mem_ker.mpr
  ext t
  obtain ⟨i,j,k,ij,ik,jk,tri⟩ := Finset.card_eq_three.mp (T.triangle_card t)
  have hi : i ∈ t.val := tri.symm ▸ (by simp)
  have hj : j ∈ t.val := tri.symm ▸ (by simp)
  have hk : k ∈ t.val := tri.symm ▸ (by simp)
  have edge {p q : T.Vertex} (pq : p ≠ q) (hp : p ∈ t.val) (hq : q ∈ t.val) : {p,q} ∈ T.edges :=
    T.mem_edges_of_subset_face t.property (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)) (by simp [pq])
  change faceCoboundary T (vertexCoboundary T b) t = 0
  rw [face_value_triple T _ t ij jk ik hi hj hk,pair_gradient T b (edge ij hi hj),pair_gradient T b (edge jk hj hk),
    pair_gradient T b (edge ik hi hk)]
  calc
    _ = (extLabel T b i+extLabel T b i) + (extLabel T b j+extLabel T b j) + (extLabel T b k+extLabel T b k) := by abel
    _ = 0 := by simp [twice]

/-- For a connected graph incidence map over the two-element field, its
kernel has dimension one as soon as the vanishing labels are exactly constant. -/
private theorem rank_of_const_kernel {V W : Type} [Fintype V] [Nonempty V] [Fintype W]
    (L : (V → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2)) (const : ∀ b, L b = 0 → Function.IsConst b)
    (all : ∀ r, L (fun _ => r) = 0) : Module.finrank (ZMod 2) L.range + 1 = Fintype.card V := by
  classical
  let v : V := Classical.arbitrary _
  let e : L.ker ≃ₗ[ZMod 2] ZMod 2 := {
    toFun := fun b => b.val v
    invFun := fun r => ⟨fun _ => r,LinearMap.mem_ker.mpr (all r)⟩
    left_inv := fun b => Subtype.ext (funext (fun i => const b.val (LinearMap.mem_ker.mp b.property) v i))
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have dim : Module.finrank (ZMod 2) L.ker = 1 := e.finrank_eq.trans (Module.finrank_self _)
  simpa [dim,Module.finrank_fintype_fun_eq_card] using L.finrank_range_add_finrank_ker

private theorem propagate {Idx R : Type} {rel : Idx → Idx → Prop} (f : Idx → R)
    (step : ∀ a b, rel a b → f a = f b) {a b : Idx} (h : Relation.ReflTransGen rel a b) : f a = f b := by
  induction h with
  | refl => rfl
  | tail _ link ih => exact ih.trans (step _ _ link)

theorem vertex_kernel_constant (dual : TriangleFamily.IsDualConnected T.faces) (b : ↥(used T) → ZMod 2)
    (vanish : vertexCoboundary T b = 0) : b.IsConst := by
  classical
  have nonempty (t : T.Triangle) : t.val.Nonempty := Finset.card_pos.mp (by rw [T.triangle_card t]; decide)
  choose v hv using nonempty
  have eq (t : T.Triangle) {i j : T.Vertex} (hi : i ∈ t.val) (hj : j ∈ t.val) :
      extLabel T b i = extLabel T b j := by
    by_cases ij : i = j
    · rw [ij]
    have list : {i,j} ∈ T.edges := T.mem_edges_of_subset_face t.property
      (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)) (by simp [ij])
    apply eq_of_plus_zero
    rw [← pair_gradient T b list,vanish]
    simp [pairValue,list]
  have step (s t : T.Triangle) (adj : TriangleFamily.FaceAdjacent T.faces s t) :
      extLabel T b (v s) = extLabel T b (v t) := by
    obtain ⟨e,card,es,et⟩ := adj
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (by rw [card]; decide)
    exact (eq s (hv s) (es hk)).trans (eq t (et hk) (hv t))
  intro i j
  obtain ⟨s,hs,hi⟩ := Finset.mem_biUnion.mp i.property
  obtain ⟨t,ht,hj⟩ := Finset.mem_biUnion.mp j.property
  let S : T.Triangle := ⟨s,hs⟩
  let U : T.Triangle := ⟨t,ht⟩
  have through := propagate (fun t => extLabel T b (v t)) step (dual S U)
  simpa only [extLabel,dite_eq_left i.property,dite_eq_left j.property] using!
    (eq S hi (hv S)).trans (through.trans (eq U (hv U) hj))

theorem vertex_rank (dual : TriangleFamily.IsDualConnected T.faces) [Nonempty X] :
    Module.finrank (ZMod 2) (vertexCoboundary T).range + 1 = (used T).card := by
  classical
  have usedAt (t : T.Triangle) {v} (hv : v ∈ t.val) : v ∈ used T := Finset.mem_biUnion.mpr ⟨_,t.property,hv⟩
  have nonempty (t : T.Triangle) : t.val.Nonempty := Finset.card_pos.mp (by rw [T.triangle_card t]; decide)
  choose v hv using nonempty
  obtain ⟨s,hs⟩ := T.faces_nonempty
  let t₀ : T.Triangle := ⟨s,hs⟩
  let : Nonempty ↥(used T) := ⟨⟨v t₀,usedAt t₀ (hv t₀)⟩⟩
  rw [← Fintype.card_coe]
  apply rank_of_const_kernel
  · exact vertex_kernel_constant T dual
  · intro r
    ext e
    change r+r = 0
    exact twice r

/-- The face-edge incidence matrix records each of the three sides. -/
noncomputable def incidentMatrix : Matrix T.Triangle T.Edge (ZMod 2) := by
  classical exact fun t e => if e.val ⊆ t.val then 1 else 0

theorem face_as_matrix : faceCoboundary T = (incidentMatrix T).mulVecLin := by
  classical
  apply LinearMap.ext
  intro u
  funext t
  rw [face_apply,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e.val ⊆ t.val <;> simp [incidentMatrix,h]

/-- The transposed matrix sums the two face labels on each edge. -/
theorem dual_sum (u : T.Triangle → ZMod 2) (e : T.Edge) :
    (incidentMatrix T).transpose.mulVecLin u e = ∑ t : T.Triangle with e.val ⊆ t.val, u t := by
  classical
  rw [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : e.val ⊆ t.val <;> simp [incidentMatrix,h]

theorem dual_edge_card (two : ∀ e ∈ T.edges, (T.faces.filter (fun t => e ⊆ t)).card = 2) (e : T.Edge) :
    (Finset.univ.filter (fun t : T.Triangle => e.val ⊆ t.val)).card = 2 := by
  classical
  change (T.faces.attach.filter (fun t => e.val ⊆ t.val)).card = 2
  rw [Finset.filter_attach,Finset.card_map,Finset.card_attach,two _ e.property]

theorem face_kernel_constant (dual : TriangleFamily.IsDualConnected T.faces)
    (two : ∀ e ∈ T.edges, (T.faces.filter (fun t => e ⊆ t)).card = 2) (b : T.Triangle → ZMod 2)
    (zero : (incidentMatrix T).transpose.mulVecLin b = 0) : b.IsConst := by
  classical
  intro f g
  apply propagate b _ (dual f g)
  intro s t adj
  by_cases st : s = t
  · rw [st]
  obtain ⟨e,card,es,et⟩ := adj
  let E : T.Edge := ⟨e,T.mem_edges_of_subset_face s.property es card⟩
  let inc := Finset.univ.filter (fun p : T.Triangle => E.val ⊆ p.val)
  have subset : {s,t} ⊆ inc := Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _,es⟩)
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,et⟩))
  have full : inc = {s,t} := (Finset.eq_of_subset_of_card_le subset (by
    rw [show inc.card = 2 from dual_edge_card T two E,Finset.card_pair st])).symm
  apply eq_of_plus_zero
  rw [← Finset.sum_pair st,← full]
  exact (dual_sum T b E).symm.trans (congrFun zero E)

theorem face_rank (dual : TriangleFamily.IsDualConnected T.faces)
    (two : ∀ e ∈ T.edges, (T.faces.filter (fun t => e ⊆ t)).card = 2) [Nonempty X] :
    Module.finrank (ZMod 2) (faceCoboundary T).range + 1 = T.faces.card := by
  classical
  obtain ⟨s,hs⟩ := T.faces_nonempty
  let : Nonempty T.Triangle := ⟨⟨s,hs⟩⟩
  rw [face_as_matrix,← Matrix.rank,← Matrix.rank_transpose,Matrix.rank,← Fintype.card_coe]
  apply rank_of_const_kernel
  · exact face_kernel_constant T dual two
  · intro r
    ext e
    obtain ⟨s,t,st,hit⟩ := Finset.card_eq_two.mp (dual_edge_card T two e)
    change (incidentMatrix T).transpose.mulVecLin (fun _ => r) e = 0
    rw [dual_sum,hit,Finset.sum_pair st,twice]

/-- A connected closed triangulated surface with split double covers has Euler
characteristic two. Unused labels in the vertex type do not enter the count. -/
theorem euler_of_double_cover_sections [PlaneFacts] [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    (split : DoubleCoverSections X) : T.edges.card + 2 = (used T).card + T.faces.card := by
  obtain ⟨inc,_,two⟩ := closed_surface_incidence T
  have primal := vertex_rank T inc.dual_connected
  have dual := face_rank T inc.dual_connected two
  have exactness : (faceCoboundary T).ker = (vertexCoboundary T).range :=
    le_antisymm (ker_le_vertex_range T split) (vertex_range_le_ker T)
  have dim := (faceCoboundary T).finrank_range_add_finrank_ker
  rw [exactness,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at dim
  omega

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.SurfaceCochains
