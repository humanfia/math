import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.TriangleSlide
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.SweepMesh

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function AffineMap LeanEval.KnotTheory
open Lib.PolygonalMoves Lib.PolyhedralRegions Lib.OrientedPolygonMoves Lib.OrientedBraidClosure Lib.PolygonMotion
open Piccirillo__mapTriangleMoveThroughFinitePL
open Piccirillo__triangleMovesOfFinitePLLinkMap (WalkMap subdivideEdge WalkMap.closed WalkMap.append WalkMap.comp)

/-- A polygonal trace, including the empty constant trace, is compact and cut
out by finitely many affine planes. -/
theorem compact_cut_segments {D : Set R3} (segmentCover : ∃ E : Finset (R3 × R3), D = ⋃ e ∈ E, side e.1 e.2) :
    IsCompact D ∧ HasCutPlanes D := by
  obtain ⟨E,rfl⟩ := segmentCover
  rw [← iUnion_subtype (· ∈ E) (fun e => side e.val.1 e.val.2)]
  constructor
  · apply isCompact_iUnion
    intro e
    rw [side,segment_eq_image_lineMap]
    exact isCompact_Icc.image (lineMap (k := ℝ) _ _).continuous_of_finiteDimensional
  · apply HasCutPlanes.iUnion
    intro e
    simpa only [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using cuts_convexHull ({e.val.1,e.val.2} : Finset R3)

/-- Recover the three ordered positions of the new corner directly from the
simple expanded polygon. This also treats collinear subdivisions. -/
private theorem inserted_corner_order {Q : PLKnot} (simple : Q.IsSimple) {a b c : R3} {l : List R3}
    (eq : Q.vertices = a::c::b::l) : ∃ L : R3 →ᵃ[ℝ] ℝ, L a < 0 ∧ 0 < L b ∧ L c = 0 := by
  obtain ⟨H,m,pos,left,right⟩ := positive_corner Q simple 1
  have nv : ∀ k : ℤ, k ∈ Icc 0 2 → vertex Q k = Q.vertices.getD k.toNat 0 := by
    intro k hk
    have bound : k < (Q.vertices.length:ℤ) := by have := Q.three_le; have := hk.2; omega
    simp [vertex,Int.emod_eq_of_lt hk.1 bound]
  have e0 : vertex Q 0 = a := by rw [nv 0 (by norm_num),eq]; rfl
  have e1 : vertex Q 1 = c := by rw [nv 1 (by norm_num),eq]; rfl
  have e2 : vertex Q 2 = b := by rw [nv 2 (by norm_num),eq]; rfl
  norm_num only [edgeVelocity,Int.reduceSub,Int.reduceAdd,e0,e1,e2,map_sub] at left right
  refine ⟨H.toLinearMap.toAffineMap - AffineMap.const ℝ R3 (H c),?_,?_,?_⟩
  · change H a-H c < 0
    linarith
  · change 0 < H b-H c
    linarith
  · exact sub_self _

/-- The complementary open arc in the expansion test can meet the closed disk
only at its two fixed endpoints. -/
theorem complement_meets_ends {P : PLKnot} {a b c : R3} {l : List R3}
    (eq : P.vertices = a::b::l) (clear : ∀ s ∈ Ioo 1 (P.vertices.length:ℝ), plCurve P.vertices s ∉ disk a b c) :
    trace (b::l) a ∩ disk a b c ⊆ {a,b} := by
  rintro _ ⟨⟨u,hu,rfl⟩,hx⟩
  rcases hu.1.lt_or_eq with h0 | h0
  · rcases hu.2.lt_or_eq with h1 | rfl
    · have len : (P.vertices.length:ℝ) = (b::l).length+1 := by simp [eq]
      have ht : (1+u) ∈ Ioo 1 (P.vertices.length:ℝ) := ⟨by linarith,by linarith⟩
      exfalso
      apply clear _ ht
      rw [← walk_eq_plCurve P ⟨by linarith [ht.1],ht.2⟩,eq,List.headD_cons]
      change walk ([a]++b::l) a (1+u) ∈ _
      simpa only [← show ([a].length:ℝ) = 1 from by simp,walk_append_right _ _ _ hu.1] using hx
    · exact Or.inl (walk_end ..)
  · rw [←h0,walk_zero]
    exact Or.inr rfl

private theorem bend_clock {g : R3 ≃ₜ R3} {P Q : PLKnot} {a b c m : R3} {l : List R3}
    (hp : P.vertices = a::b::l) (hq : Q.vertices = a::c::b::l) (hm : m ∈ openSegment ℝ a b)
    (fix : EqOn g id (trace (b::l) a))
    (legs : ∀ p ∈ ({a,b} : Set R3), ∀ u ∈ Icc (0:ℝ) 1, g (lineMap p m u) = lineMap p c u) :
    Carries g (loop P) (loop Q) := by
  have ga : g a = a := by simpa using legs a (by simp) 0 (by simp)
  have gb : g b = b := by simpa using legs b (by simp) 0 (by simp)
  have gm : g m = c := by simpa using legs a (by simp) 1 (by simp)
  have left : WalkMap g [a] m [a] := by
    refine ⟨OrderIso.refl _,rfl,rfl,fun t ht => ?_⟩
    have ht' : t ∈ Icc (0:ℝ) 1 := by simpa using ht
    change g (walk [a] m t) = walk [a] (g m) t
    rw [walk_single ht'.2,walk_single ht'.2,gm]
    exact legs a (by simp) t ht'
  have right : WalkMap g [m] b [c] := by
    refine ⟨OrderIso.refl _,rfl,rfl,fun t ht => ?_⟩
    have ht' : t ∈ Icc (0:ℝ) 1 := by simpa using ht
    change g (walk [m] b t) = walk [c] (g b) t
    rw [walk_single ht'.2,walk_single ht'.2,gb]
    simpa only [lineMap_apply_one_sub] using legs b (by simp) (1-t) ⟨by linarith [ht'.2],by linarith [ht'.1]⟩
  have front : WalkMap g [a] b [a,c] := (subdivideEdge hm).comp (WalkMap.append (v' := [m]) (w' := [c]) left right)
  have rest : WalkMap g (b::l) a (b::l) := by
    refine ⟨OrderIso.refl _,rfl,rfl,fun t ht => ?_⟩
    change g (walk (b::l) a t) = walk (b::l) (g a) t
    rw [ga]
    exact fix ⟨t,ht,rfl⟩
  apply WalkMap.closed
  rw [hp,hq,List.headD_cons]
  exact WalkMap.append (v' := b::l) (w' := b::l) front rest

/-- Transport one literal expansion with its prescribed orientation while
fixing all other polygonal obstacles pointwise. -/
theorem finitePL_expansion_clock {P Q : PLKnot} (simple : Q.IsSimple) (tri : TriangleExpansion P Q)
    {C : Set R3} (compact : IsCompact C) (poly : HasCutPlanes C)
    (clear : Disjoint (convexHull ℝ {v | v ∈ Q.vertices.take 3}) C) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ EqOn g id C ∧ Carries g (loop P) (loop Q) := by
  obtain ⟨a,b,c,l,hp,hq,avoid⟩ := tri
  obtain ⟨L,ha,hb,hc⟩ := inserted_corner_order simple hq
  obtain ⟨u,hu,eq⟩ := intermediate_value_Ioo (f := L.comp (lineMap a b)) zero_le_one
    (L.comp (lineMap a b)).continuous_of_finiteDimensional.continuousOn (show (0:ℝ) ∈ Ioo _ _ by simpa using And.intro ha hb)
  let m := lineMap a b u
  have hm : m ∈ openSegment ℝ a b := lineMap_mem_openSegment ℝ a b hu
  let R := trace (b::l) a
  obtain ⟨cr,pr⟩ := compact_cut_segments (walk_segments (b::l) a)
  have input : {v | v ∈ Q.vertices.take 3} = ({a,b,c} : Set R3) := by
    ext x
    simp [hq,List.take_succ_cons,or_comm]
  have away : (C ∪ R) ∩ disk a b c ⊆ {a,b} := by
    rintro x ⟨hx,hD⟩
    rcases hx with hC | hR
    · exact (disjoint_left.mp clear (input ▸ hD) hC).elim
    · exact complement_meets_ends hp avoid ⟨hR,hD⟩
  obtain ⟨g,pl,fix,legs⟩ := finitePL_triangle_bend_at hm L ha hb eq hc (compact.union cr) (poly.union pr) away
  exact ⟨g,pl,fix.mono subset_union_left,bend_clock hp hq hm (fix.mono subset_union_right) legs⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
