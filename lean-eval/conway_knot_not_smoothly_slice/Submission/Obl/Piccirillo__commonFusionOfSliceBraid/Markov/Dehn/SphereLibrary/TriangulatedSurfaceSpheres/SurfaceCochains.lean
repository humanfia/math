-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/SurfaceCochains.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.SurfaceComponents
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.SimplicialCocycles

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.TriangleFamily

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.SurfaceCochains

open MarkedWeights

variable {X : Type} [TopologicalSpace X] (T : GeometricTriangulation X)

def used := T.faces.biUnion id

noncomputable def vertexCoboundary : (↥(used T) → ZMod 2) →ₗ[ZMod 2] (T.Edge → ZMod 2) := by
  classical
  let endAt (e : T.Edge) (v : T.Vertex) (hv : v ∈ e.val) : ↥(used T) := ⟨v,by
    obtain ⟨s,hs,hse⟩ := Finset.mem_biUnion.mp e.property
    exact Finset.mem_biUnion.mpr ⟨s,hs,(Finset.mem_powersetCard.mp hse).1 hv⟩⟩
  let P (v : ↥(used T)) : (↥(used T) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj v
  exact LinearMap.pi (fun e =>
    P (endAt e (T.edgeSource e) (T.edgeSource_mem e)) +
    P (endAt e (T.edgeTarget e) (T.edgeTarget_mem e)))

noncomputable def faceCoboundary : (T.Edge → ZMod 2) →ₗ[ZMod 2] (T.Triangle → ZMod 2) := by
  classical
  exact LinearMap.pi (fun t => ∑ e : T.Edge, if e.val ⊆ t.val then LinearMap.proj e else 0)

theorem face_apply (u : T.Edge → ZMod 2) (t : T.Triangle) :
    faceCoboundary T u t = ∑ e : T.Edge, if e.val ⊆ t.val then u e else 0 := by
  classical
  simp only [faceCoboundary,LinearMap.pi_apply,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro e _
  split <;> rfl

noncomputable def pairValue (u : T.Edge → ZMod 2) (v w : T.Vertex) : ZMod 2 :=
  if h : {v,w} ∈ T.edges then u ⟨{v,w},h⟩ else 0

theorem value_self (u : T.Edge → ZMod 2) (v : T.Vertex) : pairValue T u v v = 0 := by
  classical
  have hn : ({v,v} : Finset T.Vertex) ∉ T.edges := fun h => by
    simpa using T.edge_card ⟨_,h⟩
  simp only [pairValue,dite_eq_right hn]

theorem value_symm (u : T.Edge → ZMod 2) (v w : T.Vertex) : pairValue T u v w = pairValue T u w v := by
  unfold pairValue
  rw [Finset.pair_comm]

private theorem self_add (x : ZMod 2) : x + x = 0 :=
  (congrArg (x + ·) (ZMod.neg_eq_self_mod_two x).symm).trans (add_neg_cancel x)

private theorem listed_edge {t : T.Triangle} {v w : T.Vertex} (vw : v ≠ w) (hv : v ∈ t.val) (hw : w ∈ t.val) :
    {v,w} ∈ T.edges := T.mem_edges_of_subset_face t.property
      (Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hw)) (by simp [vw])

/-- The boundary sum of one triangle is the sum of its three edge values. -/
theorem face_value_triple (u : T.Edge → ZMod 2) (t : T.Triangle) {i j k : T.Vertex}
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (hi : i ∈ t.val) (hj : j ∈ t.val) (hk : k ∈ t.val) :
    faceCoboundary T u t = pairValue T u i j + pairValue T u j k + pairValue T u i k := by
  classical
  let a : T.Edge := ⟨{i,j},listed_edge T ij hi hj⟩
  let b : T.Edge := ⟨{j,k},listed_edge T jk hj hk⟩
  let c : T.Edge := ⟨{i,k},listed_edge T ik hi hk⟩
  have tri : t.val = {i,j,k} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hi (Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hk)))
    (by simp [T.triangle_card,ij,jk,ik])).symm
  have ab : a ≠ b := fun eq => ij (by
    have mem : i ∈ b.val := eq ▸ (show i ∈ a.val by simp [a])
    simpa [b,ik] using mem)
  have ac : a ≠ c := fun eq => jk (by
    have mem : j ∈ c.val := eq ▸ (show j ∈ a.val by simp [a])
    simpa [c,Ne.symm ij] using mem)
  have bc : b ≠ c := fun eq => jk (by
    have mem : j ∈ c.val := eq ▸ (show j ∈ b.val by simp [b])
    simpa [c,Ne.symm ij] using mem)
  have eq : Finset.univ.filter (fun e : T.Edge => e.val ⊆ t.val) = {a,b,c} := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro sub
      obtain ⟨x,y,xy,hxy⟩ := Finset.card_eq_two.mp (T.edge_card e)
      have xx := sub (hxy.symm ▸ Finset.mem_insert_self x {y})
      have yy := sub (hxy.symm ▸ (show y ∈ ({x,y} : Finset T.Vertex) by simp))
      rw [tri] at xx yy
      simp only [Finset.mem_insert,Finset.mem_singleton] at xx yy
      rcases xx with hx | hx | hx <;> rcases yy with hy | hy | hy <;>
        first | exact (xy (hx.trans hy.symm)).elim
              | exact Or.inl (Subtype.ext (by simpa [a,hx,hy,Finset.pair_comm] using hxy))
              | exact Or.inr (Or.inl (Subtype.ext (by simpa [b,hx,hy,Finset.pair_comm] using hxy)))
              | exact Or.inr (Or.inr (Subtype.ext (by simpa [c,hx,hy,Finset.pair_comm] using hxy)))
    · rintro (rfl | rfl | rfl) <;> simp [a,b,c,Finset.insert_subset_iff,Finset.singleton_subset_iff,hi,hj,hk]
  rw [face_apply,← Finset.sum_filter,eq]
  simp [pairValue,show {i,j} ∈ T.edges from a.property,show {j,k} ∈ T.edges from b.property,
    show {i,k} ∈ T.edges from c.property,ab,ac,bc,a,b,c,add_assoc]

/-- On a realization with sections for all double covers, every closed edge
cochain is the coboundary of a function on the actual used vertices. -/
theorem ker_le_vertex_range (split : DoubleCoverSections X) :
    (faceCoboundary T).ker ≤ (vertexCoboundary T).range := by
  classical
  intro u hu
  have closed (t : T.Triangle) : faceCoboundary T u t = 0 :=
    congrFun (LinearMap.mem_ker.mp hu) t
  have coc (s : Finset T.Vertex) (hs : s ∈ T.faces) (i : T.Vertex) (hi : i ∈ s) (j : T.Vertex)
      (hj : j ∈ s) (k : T.Vertex) (hk : k ∈ s) :
      pairValue T u i j + pairValue T u j k = pairValue T u i k := by
    by_cases ij : i = j
    · rw [ij,value_self,zero_add]
    by_cases jk : j = k
    · rw [jk,value_self,add_zero]
    by_cases ik : i = k
    · rw [ik,value_self,value_symm T u k j,self_add]
    have z := (face_value_triple T u ⟨s,hs⟩ ij jk ik hi hj hk).symm.trans (closed ⟨s,hs⟩)
    exact (eq_neg_of_add_eq_zero_left z).trans (ZMod.neg_eq_self_mod_two _)
  obtain ⟨b,law⟩ := simplex_cocycle_is_difference T.faces (surface_realization T) split (pairValue T u) coc
  refine ⟨fun v => b v.val,funext fun e => ?_⟩
  obtain ⟨t,ht,et⟩ := Finset.mem_biUnion.mp e.property
  have st := (Finset.mem_powersetCard.mp et).1
  have h := law t ht _ (st (T.edgeSource_mem e)) _ (st (T.edgeTarget_mem e))
  have ev : pairValue T u (T.edgeSource e) (T.edgeTarget e) = u e := by
    simp [pairValue,← T.edge_eq_pair e,e.property]
  change b (T.edgeSource e) + b (T.edgeTarget e) = u e
  rw [← h,ev,← add_assoc,self_add,zero_add]

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.SurfaceCochains
