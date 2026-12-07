import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap.Patches
import Submission.Obl.Piccirillo__displacePolygonByTriangleMoves.Insert
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HeightChoices
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.Screen

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap
open Submission.Lib.PolygonMotion Submission.Lib.OrientedBraidClosure
open Submission.Lib.OrientedPolygonMoves Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap
open Submission.Obl.Piccirillo__displacePolygonByTriangleMoves

def vertexSet (L : Set PLKnot) : Set R3 := ⋃ P ∈ L, {x | x ∈ P.vertices}

/-- Move the inserted vertex along a straight segment in a fixed level plane,
keeping its two neighboring vertices on opposite sides of that plane. -/
inductive LevelSweep : Set PLKnot → Set PLKnot → Prop where
  | slide (S : Set PLKnot) (a b d c : R3) (l : List R3) (height : R3 →L[ℝ] ℝ)
      (ordered : height a < height c ∧ height c < height b) (level : height d = height c)
      (transverse : height depthAxis ≠ 0)
      (subdivision : d ∈ openSegment ℝ a b)
      (distinct : InjOn height (vertexSet (insert (expandedPolygon a b c l) S)))
      (regular : ∀ t : unitInterval, Adjoins S (expandedPolygon a b (lineMap d c t.val) l)) :
      LevelSweep (insert (expandedPolygon a b d l) S) (insert (expandedPolygon a b c l) S)

private theorem positive_heights {Q : PLKnot} {a b c : R3} {l : List R3}
    (hq : Q.vertices = a::c::b::l) (simple : Q.IsSimple) :
    ∃ h : R3 →L[ℝ] ℝ, h a < h c ∧ h c < h b := by
  obtain ⟨h,m,hm,hl,hr⟩ := positive_corner Q simple 1
  have vn (i : ℕ) (hi : i < Q.vertices.length) : vertex Q i = Q.vertices.getD i 0 := by
    simp only [vertex, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hi]
  have v0 : vertex Q 0 = a := by simpa [hq] using vn 0 (by simp [hq])
  have v1 : vertex Q 1 = c := by simpa [hq] using vn 1 (by simp [hq])
  have v2 : vertex Q 2 = b := by simpa [hq] using vn 2 (by simp [hq])
  norm_num [edgeVelocity,v0,v1,v2] at hl hr
  exact ⟨h,by linarith,by linarith⟩

private theorem equal_level {a b c : R3} {h : R3 →L[ℝ] ℝ}
    (lo : h a < h c) (hi : h c < h b) : ∃ d ∈ openSegment ℝ a b, h d = h c := by
  let u := (h c-h a)/(h b-h a)
  have hpos := sub_pos.mpr (lo.trans hi)
  have hu : u ∈ Ioo 0 1 := ⟨div_pos (sub_pos.mpr lo) hpos,(div_lt_one hpos).mpr (by linarith)⟩
  exact ⟨lineMap a b u, lineMap_mem_openSegment _ _ _ hu, by
    simp only [lineMap_apply_module, map_add, map_smul, smul_eq_mul, u]
    field_simp [hpos.ne']; ring⟩

private theorem image_intermediate {P : PLKnot} {a b c p : R3} {l : List R3}
    (hp : P.vertices = a::b::l) (hmem : p ∈ disk a b c) :
    (expandedPolygon a b p l).image ⊆ disk a b c ∪ P.image := by
  have ha := (disk_vertices a b c).1
  have hb := (disk_vertices a b c).2.1
  have hd : Convex ℝ (disk a b c) := convex_convexHull ..
  have hrest : trace (b::l) a ⊆ P.image := by
    rw [image_eq_trace,hp,List.headD_cons]
    change _ ⊆ trace ([a] ++ b::l) a
    rw [trace_append]
    exact subset_union_right
  rw [image_eq_trace]
  change trace ([a,p] ++ b::l) a ⊆ _
  rw [trace_append, List.headD_cons, trace_two]
  exact union_subset_union (union_subset (hd.segment_subset ha hmem) (hd.segment_subset hmem hb)) hrest

private theorem regular_apex {P : PLKnot} {S : Set PLKnot} {a b c p : R3} {l : List R3}
    (hp : P.vertices = a::b::l) (src : Adjoins S P)
    (miss : ∀ s ∈ Ioo 1 (P.vertices.length:ℝ), plCurve P.vertices s ∉ disk a b c)
    (clear : Clear S (disk a b c)) (inside : p ∈ disk a b c)
    (h : R3 →L[ℝ] ℝ) (left : h a < h p) (right : h p < h b) :
    Adjoins S (expandedPolygon a b p l) := by
  have hd : disk a b p ⊆ disk a b c :=
    disk_le (convex_convexHull ..) (disk_vertices a b c).1 (disk_vertices a b c).2.1 inside
  have positive : Convex ℝ (h ⁻¹' Ioi 0) := (convex_Ioi _).linear_preimage h.toLinearMap
  have vx : (p-a) ∈ h ⁻¹' Ioi 0 := by simpa using sub_pos.mpr left
  have vy : (b-p) ∈ h ⁻¹' Ioi 0 := by simpa using sub_pos.mpr right
  have hi : (expandedPolygon a b p l).IsSimple := simple_expansion src.simple hp rfl
    (fun s hs m => miss s hs (hd m))
    (fun m => (lt_irrefl (0:ℝ)) (by simpa using positive.segment_subset vx vy m))
  exact ⟨src.rest,hi,fun R hR => (disjoint_union_left.mpr ⟨clear R hR,src.clear R hR⟩).mono_left
    (image_intermediate hp inside)⟩

/-- A clear triangle expansion first subdivides its old edge with the same
orientation, then sweeps the inserted vertex at constant height. The whole
fixed-incidence family remains a disjoint union of simple polygons. -/
theorem expansion_level_sweep {S : Set PLKnot} {P Q : PLKnot} (old : P ∉ S)
    (source : IsLink (insert P S)) (target : IsLink (insert Q S)) (exp : TriangleExpansion P Q)
    (clear : ∀ R ∈ S, Disjoint (convexHull ℝ {v | v ∈ Q.vertices.take 3}) R.image) :
    ∃ L, CarriesLink id (insert P S) L ∧ LevelSweep L (insert Q S) := by
  obtain ⟨a,b,c,l,hp,hq,empty⟩ := exp
  have fin : (vertexSet (insert Q S)).Finite :=
    target.1.biUnion (fun R _ => R.vertices.finite_toSet)
  obtain ⟨height₀,lo₀,hi₀⟩ := positive_heights hq (target.2.1 _ (mem_insert ..))
  let V := vertexSet (insert Q S) ∪ {0,depthAxis}
  have finiteV : V.Finite := fin.union ((finite_singleton depthAxis).insert 0)
  obtain ⟨height,lo,hi,hsep⟩ := separating_heights_between finiteV.countable lo₀ hi₀
  have hv : InjOn height (vertexSet (insert Q S)) := hsep.mono subset_union_left
  have depth : height depthAxis ≠ 0 := fun e => depthAxis_ne (hsep
    (by simp [V]) (by simp [V]) (e.trans height.map_zero.symm))
  obtain ⟨d,hd,ed⟩ := equal_level lo hi
  have Qeq : Q = expandedPolygon a b c l := knot_ext hq
  rw [Qeq]
  let U := expandedPolygon a b d l
  have carr : Carries id (loop P) (loop U) := by
    apply WalkMap.closed
    rw [hp]
    exact (subdivideEdge hd).append (v' := b::l) (w' := b::l) (WalkMap.ident _ a)
  refine ⟨insert U S,carries_insert S carr,LevelSweep.slide S a b d c l height ⟨lo,hi⟩ ed depth hd (Qeq ▸ hv) ?_⟩
  intro t
  let p := lineMap d c t.val
  have flat : height p = height c := by
    simp only [p,lineMap_apply_module,map_add,map_smul,smul_eq_mul,ed]
    ring
  have inside : p ∈ disk a b c :=
    (convex_convexHull ℝ _).segment_subset ((disk_sides a b c).1 (openSegment_subset_segment _ _ _ hd))
      (disk_vertices a b c).2.2 (lineMap_mem_segment ℝ d c t.property)
  apply regular_apex hp (Adjoins.of_insert source old) empty _ inside height (flat ▸ lo) (flat ▸ hi)
  have tri : {v | v ∈ Q.vertices.take 3} = ({a,b,c} : Set R3) := by
    ext x
    simp [hq,List.take_succ_cons,or_comm]
  simpa only [Clear,tri,disk] using clear

/-- A polygonal link movie may be taken to consist of directed changes of
parametrization and straight constant-height motions of single vertices. -/
theorem level_sweeps_of_steps {L M : Set PLKnot} (h : Relation.EqvGen Step L M) :
    Relation.EqvGen (fun A B => CarriesLink id A B ∨ LevelSweep A B) L M := by
  refine Relation.EqvGen.eqvGen_le (r' := Relation.EqvGen _) ?_ _ _ h
  intro A B step
  cases step with
  | reparam _ _ h => exact .rel _ _ (.inl h)
  | expand S P Q old _ src tgt exp clear =>
    obtain ⟨U,hr,hm⟩ := expansion_level_sweep old src tgt exp clear
    exact .trans _ U _ (.rel _ _ (.inl hr)) (.rel _ _ (.inr hm))

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
