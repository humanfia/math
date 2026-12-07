-- Adapted from this LOT tree, o154/x0374 at 4081ede, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TreeTiles.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TileSides

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TileExchange

open Set LeanEval.KnotTheory

/-- Patches in space, glued along arcs of their boundaries. Every adjacent
pair records the common arc with its two endpoints removed. -/
structure Assembly (V : Type*) where
  graph : SimpleGraph V
  tile : V → Tile
  opening : V → V → Set R3
  swap : ∀ i j, opening i j = opening j i
  sides : ∀ {i j}, graph.Adj i j → (tile i).HasSide ((tile i).body ∩ (tile j).body) (opening i j)
  separate : ∀ {i j}, i ≠ j → ¬graph.Adj i j → Disjoint (tile i).body (tile j).body

namespace Assembly

variable {V : Type*} (A : Assembly V)

def exposedAt (i : V) (s : Set V) : Set R3 :=
  {x | x ∈ (A.tile i).rim ∧ ∀ j ∈ s, A.graph.Adj i j → x ∉ A.opening i j}

def rim (s : Set V) : Set R3 := ⋃ i ∈ s, A.exposedAt i s

theorem exposed_closed (i : V) (s : Set V) : IsClosed (A.exposedAt i s) := by
  have eq : A.exposedAt i s = (A.tile i).rim ∩
      ⋂ j ∈ s, ⋂ (_ : A.graph.Adj i j), ((A.tile i).rim \ A.opening i j) := by
    ext x
    simp only [exposedAt,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,fun j hj adj => ⟨h.1,h.2 j hj adj⟩⟩,
      fun h => ⟨h.1,fun j hj adj => (h.2 j hj adj).2⟩⟩
  rw [eq]
  exact (A.tile i).rim_closed.inter (isClosed_iInter (fun j => isClosed_iInter (fun _ =>
    isClosed_iInter (fun adj => (Tile.side_geometry (A.sides adj)).2.2.1))))

private theorem rim_single (i : V) : A.rim {i} = (A.tile i).rim := by
  ext x
  simp [rim,exposedAt]

/-- Attaching a single leaf changes only its shared boundary arc. The
ambient homeomorphism can fix any closed set disjoint from the new tile. -/
theorem attach_leaf {s : Set V} (fin : s.Finite) {i j : V} (fresh : i ∉ s) (parent : j ∈ s)
    (joined : A.graph.Adj i j) (only : ∀ k ∈ s, A.graph.Adj i k → k = j)
    {Q : Set R3} (closed : IsClosed Q) (away : Disjoint Q (A.tile i).body) :
    ∃ e : R3 ≃ₜ R3, EqOn e id Q ∧ e '' A.rim s = A.rim (insert i s) := by
  let S := (A.tile i).body ∩ (A.tile j).body
  let O := A.opening i j
  let rest := ⋃ k ∈ s, A.exposedAt k (insert i s)
  have rest_closed : IsClosed rest := fin.isClosed_biUnion (fun k _ => A.exposed_closed k _)
  have forced {k : V} (hk : k ∈ s) {x : R3} (xi : x ∈ (A.tile i).body) (xk : x ∈ (A.tile k).body) :
      k = j := by
    apply only k hk
    by_contra miss
    exact Set.disjoint_left.mp (A.separate (i := i) (j := k) (fun e => fresh (e ▸ hk)) miss) xi xk
  have old : A.rim s = rest ∪ S := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk,xk⟩ := mem_iUnion₂.mp hx
      by_cases hxS : x ∈ S
      · exact Or.inr hxS
      · left
        refine mem_iUnion₂.mpr ⟨k,hk,?_⟩
        refine ⟨xk.1,?_⟩
        rintro l (rfl | hl) adj opening
        · have kJ := only k hk adj.symm
          have xS := (Tile.side_geometry (A.sides adj)).2.1 opening
          exact hxS ⟨xS.2,kJ ▸ xS.1⟩
        · exact xk.2 l hl adj opening
    · rintro (h | h)
      · obtain ⟨k,hk,xk⟩ := mem_iUnion₂.mp h
        exact mem_iUnion₂.mpr ⟨k,hk,xk.1,fun l hl => xk.2 l (Or.inr hl)⟩
      · have xj := (Tile.side_geometry (A.sides joined.symm)).1 (show x ∈ (A.tile j).body ∩ (A.tile i).body from ⟨h.2,h.1⟩)
        refine mem_iUnion₂.mpr ⟨j,parent,xj,?_⟩
        intro k hk adj opening
        have bodies := (Tile.side_geometry (A.sides adj)).2.1 opening
        exact adj.ne (forced hk h.1 bodies.2).symm
  have newRim : A.rim (insert i s) = rest ∪ ((A.tile i).rim \ O) := by
    have leaf : A.exposedAt i (insert i s) = (A.tile i).rim \ O := by
      ext x
      constructor
      · intro hx
        exact ⟨hx.1,hx.2 _ (Or.inr parent) joined⟩
      · rintro ⟨hx,hO⟩
        refine ⟨hx,?_⟩
        rintro k (rfl | hk) adj
        · exact (adj.ne rfl).elim
        · exact only k hk adj ▸ hO
    rw [rim,biUnion_insert,leaf,union_comm]
  have clearance : (Q ∪ rest) ∩ (A.tile i).body ⊆ S \ O := by
    rintro x ⟨Qx | hr,xi⟩
    · exact (Set.disjoint_left.mp away Qx xi).elim
    · obtain ⟨k,hk,xk⟩ := mem_iUnion₂.mp hr
      have inbody := (A.tile k).rim_subset xk.1
      obtain rfl := forced hk xi inbody
      refine ⟨⟨xi,inbody⟩,?_⟩
      rw [show O = A.opening k i from A.swap i k]
      exact xk.2 i (mem_insert i s) joined.symm
  obtain ⟨e,fix,ex⟩ := (Tile.side_geometry (A.sides joined)).2.2.2 (closed.union rest_closed) clearance
  have keep : e '' rest = rest := by
    rw [show e '' rest = id '' rest from image_congr (fix.mono subset_union_right),image_id]
  exact ⟨e,fix.mono subset_union_left,by rw [old,image_union,keep,newRim]; exact congrArg (rest ∪ ·) ex⟩

private def eraseIso (s : Set V) (v : s) :
    (A.graph.induce s).induce ({v}ᶜ : Set s) ≃g A.graph.induce (s \ {v.val}) where
  toFun x := ⟨x.val.val,x.val.property,fun eq => x.property (Subtype.ext eq)⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,fun eq => x.property.2 (congrArg Subtype.val eq)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The exposed boundary of a finite tree of planar Jordan disks is ambiently
homeomorphic to the boundary of any chosen root disk. The homeomorphism may
fix a closed set disjoint from the other disks, including the outside of a
ball containing all the tiles. -/
theorem rim_from_root {s : Set V} (fin : s.Finite) (tree : (A.graph.induce s).IsTree)
    (root : V) (hr : root ∈ s) {Q : Set R3} (closed : IsClosed Q)
    (free : ∀ i ∈ s, i ≠ root → Disjoint Q (A.tile i).body) :
    ∃ e : R3 ≃ₜ R3, EqOn e id Q ∧ e '' (A.tile root).rim = A.rim s := by
  classical
  let r : s := ⟨root,hr⟩
  by_cases single : Subsingleton s
  · have eq : s = {root} := by
      ext x
      exact ⟨fun h => congrArg Subtype.val (single.elim (⟨x,h⟩ : s) r),fun h => h ▸ hr⟩
    refine ⟨Homeomorph.refl _,fun _ _ => rfl,?_⟩
    rw [eq,A.rim_single]
    exact image_id _
  let : Fintype s := fin.fintype
  let : Nontrivial s := not_subsingleton_iff_nontrivial.mp single
  obtain ⟨a,b,ne,da,db⟩ := tree.exists_ne_and_degree_eq_one
  have leaf : ∃ v : s, v ≠ r ∧ (A.graph.induce s).degree v = 1 := by
    by_cases ar : a = r
    · exact ⟨b,ar ▸ ne.symm,db⟩
    · exact ⟨a,ar,da⟩
  obtain ⟨v,vr,deg⟩ := leaf
  obtain ⟨j,vj,only⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp deg
  let t := s \ {v.val}
  have small : t.ncard < s.ncard := by
    apply Set.ncard_lt_ncard _ fin
    exact ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun e => by
      have hv : v.val ∈ t := e.symm.subset v.property
      exact hv.2 rfl⟩
  have tree' : (A.graph.induce t).IsTree := (A.eraseIso s v).isTree_iff.mp
    ⟨tree.connected.induce_compl_singleton_of_degree_eq_one deg,tree.isAcyclic.induce _⟩
  have rt : root ∈ t := ⟨hr,fun eq => vr (Subtype.ext eq.symm)⟩
  have ft : t.Finite := fin.subset sdiff_subset
  obtain ⟨u,fu,iu⟩ := rim_from_root ft tree' root rt closed (fun k hk => free k hk.1)
  have jt : j.val ∈ t := ⟨j.property,fun eq => vj.ne (Subtype.ext eq.symm)⟩
  have elt : ∀ k ∈ t, A.graph.Adj v.val k → k = j.val := fun k hk adj =>
    congrArg Subtype.val (only (⟨k,hk.1⟩ : s) adj)
  obtain ⟨w,fw,iw⟩ := A.attach_leaf ft (fun hv => hv.2 rfl) jt vj elt closed
    (free _ v.property (fun eq => vr (Subtype.ext eq)))
  have all' : insert v.val t = s := by
    ext x
    by_cases eq : x = v.val <;> simp [t,eq,v.property]
  refine ⟨u.trans w,fun x hx => (congrArg w (fu hx)).trans (fw hx),?_⟩
  change (w ∘ u) '' _ = _
  rw [image_comp,iu,iw,all']
termination_by s.ncard

open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

/-- One ambient product chart places the entire exposed loop on the standard
square in its horizontal plane. -/
theorem square_rim {s : Set V} (fin : s.Finite) (tree : (A.graph.induce s).IsTree) :
    ∃ chart : R3 ≃ₜ Plane × ℝ, sheet chart '' modelCurve = A.rim s := by
  obtain ⟨⟨r,hr⟩⟩ := tree.connected.nonempty
  obtain ⟨w,_,hw⟩ := A.rim_from_root fin tree r hr (Q := ∅) isClosed_empty (by simp)
  let D := A.tile r
  obtain ⟨f⟩ := D.jordan.modelCurve_homeomorph
  obtain ⟨j,hj⟩ := jordan_schoenflies_of_homeomorph isJordanCurve_modelCurve D.jordan f
  have image : j '' modelCurve = D.curve := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (hj ⟨x,hx⟩) ▸ (f ⟨x,hx⟩).property
    · intro y hy
      obtain ⟨x,hx⟩ := f.surjective ⟨y,hy⟩
      exact ⟨x,x.property,(hj x).trans (congrArg Subtype.val hx)⟩
  let chart := (w.symm.trans D.chart).trans (j.symm.prodCongr (Homeomorph.refl ℝ))
  refine ⟨chart,?_⟩
  rw [← hw]
  change sheet chart '' modelCurve = w '' (sheet D.chart '' D.curve)
  rw [← image,image_image,image_image]
  rfl

end Assembly
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TileExchange
