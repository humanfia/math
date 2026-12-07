import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweepTriangles
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AmbientSweep

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.PolygonSubdivision Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep

def boundaryEdges (S : Set R3) : Set R3 := {x | ∃ u ∈ S, ∃ v ∈ S, x ∈ side u v}

theorem boundaryEdges_three (a b c : R3) :
    boundaryEdges {a,b,c} = (side a b ∪ side b c) ∪ side c a := by
  have reverse {u v x : R3} (h : x ∈ side u v) : x ∈ side v u := by
    simpa only [side,segment_symm ℝ v u] using h
  ext x
  constructor
  · rintro ⟨u,hu,v,hv,mem⟩
    rcases hu with (rfl|rfl|rfl) <;> rcases hv with (rfl|rfl|rfl)
    all_goals first
      | exact Or.inl (Or.inl mem)
      | exact Or.inl (Or.inr mem)
      | exact Or.inr mem
      | exact Or.inl (Or.inl (reverse mem))
      | exact Or.inl (Or.inr (reverse mem))
      | exact Or.inr (reverse mem)
      | rw [side,segment_same] at mem; subst x; first
        | exact Or.inl (Or.inl (left_mem_segment ..))
        | exact Or.inl (Or.inl (right_mem_segment ..))
        | exact Or.inr (left_mem_segment ..)
  · rintro ((ab|bc)|ca)
    · exact ⟨a,by simp,b,by simp,ab⟩
    · exact ⟨b,by simp,c,by simp,bc⟩
    · exact ⟨c,by simp,a,by simp,ca⟩

private theorem misses_opposite {a b c : R3} (hi : Independent a b c) :
    c ∉ side a b := by
  obtain ⟨A,aa,ab,ac⟩ := hi 0 0 1
  intro h
  have hz := ((convex_singleton (𝕜 := ℝ) (0:ℝ)).affine_preimage A).segment_subset
    (show a ∈ A ⁻¹' {0} from aa) (show b ∈ A ⁻¹' {0} from ab) h
  exact one_ne_zero (ac.symm.trans hz)

private theorem noncollinear_of_opposite {a b c : R3} (A : a ∉ side b c)
    (B : b ∉ side c a) (C : c ∉ side a b) : ¬ Collinear ℝ ({a,b,c} : Set R3) := by
  intro col
  rcases col.wbtw_or_wbtw_or_wbtw with e|e|e
  all_goals first | exact A e.symm.mem_segment | exact B e.symm.mem_segment | exact C e.symm.mem_segment

private theorem independent_noncollinear {a b c : R3} (hi : Independent a b c) :
    ¬ Collinear ℝ ({a,b,c} : Set R3) :=
  noncollinear_of_opposite (misses_opposite hi.rotate) (misses_opposite hi.rotate.rotate) (misses_opposite hi)

private theorem independent_of_noncollinear {a b c : R3} (nc : ¬ Collinear ℝ ({a,b,c} : Set R3)) :
    Independent a b c := by
  have ne : a ≠ b := by rintro rfl; exact nc (by simpa using (collinear_pair ℝ a c))
  exact (independent_or_collinear ne).resolve_right nc

/-- Sweeping the triangle on the far side of a chord contracts the boundary
of an embedded PL triangle to the boundary of either chosen subtriangle. -/
theorem trim_boundary {f : R3 → R3} {U : Set R3} (conv : Convex ℝ U)
    (cf : ContinuousOn f U) (inj : InjOn f U) (F : Finset (R3 →ᵃ[ℝ] R3))
    (sel : ∀ x ∈ U, ∃ A ∈ F, f x = A x) {a b c p : R3} (au : a ∈ U) (bu : b ∈ U) (cu : c ∈ U)
    (hi : Independent a b c) (hp : p ∈ openSegment ℝ a b) :
    Relation.EqvGen TriangleMove (f '' boundaryEdges {a,b,c}) (f '' boundaryEdges {a,p,c}) := by
  let C := (f '' side c a) ∪ (f '' side a p)
  have pu := conv.segment_subset au bu (openSegment_subset_segment ℝ a b hp)
  have il := hi.split_left hp
  have ir := (hi.swap.split_left (openSegment_symm ℝ a b ▸ hp)).rotate
  have g := cut_images hi hp (inj.mono (disk_le conv au bu cu))
  have arc : PolyArc (f c) (f p) C := by
    apply (arc_of_formula_selection cf inj F sel hi.rotate.rotate.ne (conv.segment_subset cu au)).join
      (arc_of_formula_selection cf inj F sel il.ne (conv.segment_subset au pu))
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,ev⟩
    have vu := inj (conv.segment_subset au pu hv) (conv.segment_subset cu au hu) ev
    exact congrArg f (il.rotate.swap.corner u hu (vu ▸ hv))
  have move := sweep_chart conv cf inj F sel pu cu bu ir C arc (by
    intro z hz hd
    have right : z ∈ f '' disk p b c := by simpa only [disk,pair_comm c b] using hd
    rcases hz with onCA|onAP
    · exact Or.inr (g.sideAC z (by simpa only [side,segment_symm ℝ c a] using onCA) right)
    · exact Or.inl (g.sideAP z onAP right))
  rw [boundaryEdges_three,boundaryEdges_three,← split_side (openSegment_subset_segment ℝ a b hp)]
  simpa only [C,image_union,union_assoc,union_comm,union_left_comm] using Relation.EqvGen.symm _ _ move

/-- The physical boundary of any embedded disk parametrized by finitely
many affine formulas is related by triangle moves to a single flat
triangle. The proof follows one child at each cut of the parameter disk. -/
theorem moves_to_triangle {f : R3 → R3} {U : Set R3} (conv : Convex ℝ U)
    (cf : ContinuousOn f U) (inj : InjOn f U) (F : Finset (R3 →ᵃ[ℝ] R3))
    (sel : ∀ x ∈ U, ∃ A ∈ F, f x = A x) {a b c : R3} (au : a ∈ U) (bu : b ∈ U)
    (cu : c ∈ U) (hi : Independent a b c) :
    ∃ u v w : R3, Independent u v w ∧ Relation.EqvGen TriangleMove
      (f '' boundaryEdges {a,b,c}) (boundaryEdges {u,v,w}) := by
  let P (S : Set R3) := S ⊆ U → ¬ Collinear ℝ S →
    ∃ u v w : R3, Independent u v w ∧ Relation.EqvGen TriangleMove (f '' boundaryEdges S) (boundaryEdges {u,v,w})
  apply (triangle_cut_induction P _ (traceCuts F) conv _ a b c au bu cu)
    (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro au ⟨bu,cu⟩) (independent_noncollinear hi)
  · intro x y z p hp left _ sub nc
    have ix := independent_of_noncollinear nc
    have xu := sub (show x ∈ ({x,y,z} : Set R3) by simp)
    have yu := sub (show y ∈ ({x,y,z} : Set R3) by simp)
    have zu := sub (show z ∈ ({x,y,z} : Set R3) by simp)
    have pu := conv.segment_subset xu yu (openSegment_subset_segment ℝ x y hp)
    obtain ⟨u,v,w,ind,tail⟩ := left
      (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro xu ⟨pu,zu⟩)
      (independent_noncollinear (ix.split_left hp))
    exact ⟨u,v,w,ind,.trans _ _ _ (trim_boundary conv cf inj F sel xu yu zu ix hp) tail⟩
  · intro x xu y yu z zu cuts sub nc
    let D := disk x y z
    have inside := disk_le conv xu yu zu
    obtain ⟨xd,yd,zd⟩ := disk_vertices x y z
    have chord {p q : R3} (hp : p ∈ D) (hq : q ∈ D) : f '' side p q = side (f p) (f q) := by
      have sd := (convex_convexHull ℝ _).segment_subset hp hq
      have area := sd.trans inside
      obtain ⟨A,hA⟩ := formula_on_uncut_segment (cf.mono area) F (fun t ht => sel t (area ht))
        (fun L hl => (OnOneSide.hull (cuts L hl)).mono sd)
      change f '' segment ℝ p q = segment ℝ (f p) (f q)
      rw [image_congr hA,image_segment,← hA (left_mem_segment ..),← hA (right_mem_segment ..)]
    have away {p q r : R3} (pd : p ∈ D) (qd : q ∈ D) (rd : r ∈ D) (off : r ∉ side p q) :
        f r ∉ side (f p) (f q) := by
      rw [← chord pd qd]
      rintro ⟨t,ht,eq⟩
      have td := (convex_convexHull ℝ _).segment_subset pd qd ht
      exact off (inj (inside td) (inside rd) eq ▸ ht)
    have i := independent_of_noncollinear nc
    have ih := noncollinear_of_opposite (away yd zd xd (misses_opposite i.rotate))
      (away zd xd yd (misses_opposite i.rotate.rotate)) (away xd yd zd (misses_opposite i))
    refine ⟨f x,f y,f z,independent_of_noncollinear ih,?_⟩
    rw [boundaryEdges_three,boundaryEdges_three,image_union,image_union,chord xd yd,chord yd zd,chord zd xd]
    exact .refl _

/-- A compactly supported finite PL ambient change puts the boundary of the
spatial disk onto the three sides of a nondegenerate affine triangle. -/
theorem ambient_unknot_of_disk {f : R3 → R3} {a b c : R3} (hi : Independent a b c)
    (cf : ContinuousOn f (disk a b c)) (inj : InjOn f (disk a b c))
    (F : Finset (R3 →ᵃ[ℝ] R3)) (sel : ∀ x ∈ disk a b c, ∃ A ∈ F, f x = A x) :
    ∃ (g : R3 ≃ₜ R3) (u v w : R3), FinitePL g ∧ Independent u v w ∧
      g '' (f '' boundaryEdges {a,b,c}) = boundaryEdges {u,v,w} := by
  obtain ⟨aa,bb,cc⟩ := disk_vertices a b c
  obtain ⟨u,v,w,ind,chain⟩ := moves_to_triangle (convex_convexHull ℝ _) cf inj F sel aa bb cc hi
  obtain ⟨g,pl,eg⟩ := ambient_of_sweep chain
  exact ⟨g,u,v,w,pl,ind,eg⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep
