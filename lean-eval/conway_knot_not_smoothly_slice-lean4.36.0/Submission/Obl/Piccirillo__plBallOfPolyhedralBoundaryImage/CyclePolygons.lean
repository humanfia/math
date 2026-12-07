-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CyclePolygons.lean.
import Mathlib
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PolygonalJordan

/-! A finite two-regular graph drawn by straight, noncrossing segments is a disjoint
family of polygonal circles, one for each graph component. -/

open Set Function
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

abbrev SlicePlane := EuclideanSpace ℝ (Fin 2)

def MeetsAtEndpoints {V : Type*} (G : SimpleGraph V) (p : V → SlicePlane) : Prop :=
  ∀ ⦃a b u v : V⦄, G.Adj a b → G.Adj u v → ({a,b} : Set V) ≠ {u,v} →
    ∀ ⦃x⦄, x ∈ segment ℝ (p a) (p b) → x ∈ segment ℝ (p u) (p v) →
      ∃ w, (w = a ∨ w = b) ∧ (w = u ∨ w = v) ∧ x = p w

-- The indexing of walk vertices by ZMod is adapted from
-- LeanPool.ClassificationOfSurfaces, Moise/PlaneCycle.lean.
private theorem vertex_successor {V : Type*} {G : SimpleGraph V} {a : V} (p : G.Walk a a)
    (hp : p.IsCycle) (i : ZMod p.length) :
    p.getVert (i+1).val = p.getVert (i.val + 1) := by
  have hn := hp.three_le_length
  have : NeZero p.length := ⟨by omega⟩
  have : Fact (1 < p.length) := ⟨by omega⟩
  rw [ZMod.val_add,ZMod.val_one]
  by_cases hi : i.val + 1 < p.length
  · rw [Nat.mod_eq_of_lt hi]
  · have hi' := i.val_lt
    rw [show i.val + 1 = p.length by omega,Nat.mod_self,p.getVert_zero,p.getVert_length]

private theorem component_polygon {V : Type*} [Finite V] {G : SimpleGraph V}
    (hdeg : ∀ v, ∃ a b, a ≠ b ∧ G.neighborSet v = {a,b})
    {p : V → SlicePlane} (hp : Injective p) (hcross : MeetsAtEndpoints G p)
    (C : G.ConnectedComponent) :
    ∃ J : PolygonalCircle, ∀ x, x ∈ J.carrier ↔
      ∃ a ∈ C.supp, ∃ b, G.Adj a b ∧ x ∈ segment ℝ (p a) (p b) := by
  classical
  let := Fintype.ofFinite V
  have hcycles : G.IsCycles := by
    intro v _
    obtain ⟨a,b,hn,he⟩ := hdeg v
    rw [he,ncard_pair hn]
  obtain ⟨z,hz⟩ := C.nonempty_supp
  obtain ⟨a,b,_,he⟩ := hdeg z
  have hnz : (G.neighborSet z).Nonempty := he ▸ insert_nonempty _ _
  obtain ⟨P,hP,hPC⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hz hnz
  have hn := hP.three_le_length
  have : NeZero P.length := ⟨by omega⟩
  let v (i : ZMod P.length) := P.getVert i.val
  have vi : Injective v := fun i j eq => ZMod.val_injective _ (hP.getVert_injOn'
    (by change i.val ≤ P.length - 1; have := i.val_lt; omega)
    (by change j.val ≤ P.length - 1; have := j.val_lt; omega) eq)
  have hAdj (i : ZMod P.length) : G.Adj (v i) (v (i+1)) := by
    dsimp only [v]
    rw [vertex_successor P hP]
    exact P.adj_getVert_succ i.val_lt
  have hskip (i : ZMod P.length) : v i ≠ v (i+2) := by
    intro h
    have hz₂ : (0 : ZMod P.length) = 2 := Eq.symm (by simpa using vi h)
    have hh := congrArg ZMod.val hz₂
    change (0 : ZMod P.length).val = ((2 : ℕ) : ZMod P.length).val at hh
    rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hh
    omega
  let J : PolygonalCircle := {
    n := P.length
    three_le := hn
    vertex := p ∘ v
    adjacent_ne := fun i => hp.ne (hAdj i).ne
    consecutive_inter := by
      intro i
      have hl := (hAdj i).ne
      have hr := hAdj (i+1)
      rw [show i+1+1 = i+2 by ring] at hr
      have hd : ({v i,v (i+1)} : Set V) ≠ {v (i+1),v (i+2)} := by
        intro heq
        have h := heq ▸ (mem_insert _ _ : v i ∈ ({v i,v (i+1)} : Set V))
        exact (show v i = v (i+1) ∨ v i = v (i+2) from h).elim hl (hskip i)
      apply Subset.antisymm
      · rintro x ⟨hx,hy⟩
        obtain ⟨w,hwa,hwb,hw⟩ := hcross (hAdj i) hr hd hx hy
        change x = p (v (i+1))
        have hn' := hskip i
        have hw' : w = v (i+1) := by grind
        exact hw.trans (congrArg p hw')
      · exact singleton_subset_iff.mpr ⟨right_mem_segment .., left_mem_segment ..⟩
    nonadjacent_disjoint := by
      intro i j hij hip hjp
      have hd : Disjoint ({v i,v (i+1)} : Set V) {v j,v (j+1)} := by
        apply disjoint_left.mpr
        rintro _ (h | h) (g | g) <;> try simp only [mem_singleton_iff] at h g
        · exact hij (vi (h.symm.trans g))
        · exact hip (vi (h.symm.trans g))
        · exact hjp (vi (g.symm.trans h))
        · exact hij (add_right_cancel (vi (h.symm.trans g)))
      have hne : ({v i,v (i+1)} : Set V) ≠ {v j,v (j+1)} := by
        intro h
        exact disjoint_left.mp hd (mem_insert _ _) (h ▸ (mem_insert _ _ : v i ∈ ({v i,v (i+1)} : Set V)))
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hy⟩
      obtain ⟨w,h₁,h₂,_⟩ := hcross (hAdj i) (hAdj j) hne hx hy
      exact disjoint_left.mp hd (show w ∈ _ from h₁) h₂ }
  refine ⟨J,fun x => ?_⟩
  change (x ∈ ⋃ i, segment ℝ (p (v i)) (p (v (i+1)))) ↔ _
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨v i,hPC ▸ P.mem_verts_toSubgraph.mpr (P.getVert_mem_support i.val),v (i+1),hAdj i,hi⟩
  · rintro ⟨u,hu,w,hw,hx⟩
    have ha := (hP.adj_toSubgraph_iff_of_isCycles hcycles (hPC.symm ▸ hu) w).mpr hw
    obtain ⟨k,he,hk⟩ := P.toSubgraph_adj_iff.mp ha
    let i : ZMod P.length := k
    have hki : i.val = k := (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt hk)
    have hu' : v i = P.getVert k := congrArg P.getVert hki
    have hw' : v (i+1) = P.getVert (k+1) := (vertex_successor P hP i).trans (by rw [hki])
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    rw [hu',hw']
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rwa [h₁,h₂]
    · rwa [h₁,h₂,segment_symm]

/-- Each component of a straight-line embedding of a two-regular graph has one
polygonal carrier, and carriers of distinct components are disjoint. -/
theorem cycle_polygons {V : Type*} [Finite V] {G : SimpleGraph V}
    (hdeg : ∀ v, ∃ a b, a ≠ b ∧ G.neighborSet v = {a,b})
    {p : V → SlicePlane} (hp : Injective p) (hcross : MeetsAtEndpoints G p) :
    ∃ C : G.ConnectedComponent → PolygonalCircle,
      Pairwise (fun i j => Disjoint (C i).carrier (C j).carrier) ∧
      ∀ x, (∃ a b, G.Adj a b ∧ x ∈ segment ℝ (p a) (p b)) ↔ x ∈ ⋃ i, (C i).carrier := by
  classical
  choose C hC using component_polygon hdeg hp hcross
  refine ⟨C,?_,fun x => ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨a,ha,b,hab,hx⟩ := (hC i x).mp hi
    obtain ⟨u,hu,v,huv,hy⟩ := (hC j x).mp hj
    have hdis : Disjoint ({a,b} : Set V) {u,v} := by
      have ha' : ({a,b} : Set V) ⊆ i.supp := by
        rintro k (rfl|hk)
        · exact ha
        · exact (show k = b from hk).symm ▸ (i.mem_supp_congr_adj hab).mp ha
      have hu' : ({u,v} : Set V) ⊆ j.supp := by
        rintro k (rfl|hk)
        · exact hu
        · exact (show k = v from hk).symm ▸ (j.mem_supp_congr_adj huv).mp hu
      exact disjoint_left.mpr fun k hk hk' =>
        hij (((i.mem_supp_iff k).mp (ha' hk)).symm.trans ((j.mem_supp_iff k).mp (hu' hk')))
    have hne : ({a,b} : Set V) ≠ {u,v} := fun he =>
      disjoint_left.mp hdis (mem_insert _ _) (he ▸ (mem_insert _ _ : a ∈ ({a,b} : Set V)))
    obtain ⟨w,h₁,h₂,_⟩ := hcross hab huv hne hx hy
    exact disjoint_left.mp hdis (show w ∈ _ from h₁) h₂
  · constructor
    · rintro ⟨a,b,hab,hx⟩
      let i := G.connectedComponentMk a
      exact mem_iUnion.mpr ⟨i,(hC i x).mpr ⟨a,(i.mem_supp_iff a).mpr rfl,b,hab,hx⟩⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨a,_,b,hab,hx'⟩ := (hC i x).mp hi
      exact ⟨a,b,hab,hx'⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
