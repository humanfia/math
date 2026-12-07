import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.FiniteGraphComparison
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.MarkedArcClocks
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.SubdividedDisk

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function LeanEval.KnotTheory
open Lib.PolygonalMoves Lib.PolyhedralRegions Lib.OrientedPolygonMoves Lib.OrientedBraidClosure
open Piccirillo__mapTriangleMoveThroughFinitePL
open Piccirillo__triangleMovesOfFinitePLLinkMap (carrier component_subset loop_range WalkMap WalkMap.append WalkMap.closed)

def diskBoundary (a b c : R3) := side a b ∪ (side a c ∪ side c b)

/-- Find a piecewise affine embedded disk spanning the three marked arcs.
Only the boundary and avoidance of the given polyhedron are prescribed. -/
abbrev RelativeDiskFilling :=
  ∀ (h : R3 ≃ₜ R3) (a b c : R3) (C : Set R3), Independent a b c →
    (∀ x ∈ diskBoundary a b c, AffineGerm h x) → IsCompact C → HasCutPlanes C →
    (∀ x ∈ disk a b c, h x ∈ C → x = a ∨ x = b) →
    ∃ f : R3 → R3, ScaledDisplacementOn f (disk a b c) ∧ InjOn f (disk a b c) ∧
      EqOn f h (diskBoundary a b c) ∧ ∀ x ∈ disk a b c, f x ∈ C → x = a ∨ x = b

private theorem disk_slide_of_filling (fill : RelativeDiskFilling) (h : R3 ≃ₜ R3) {a b c : R3}
    (ind : Independent a b c) (germs : ∀ x ∈ diskBoundary a b c, AffineGerm h x) :
    SweepsMarkedDisk h a b c := by
  intro C comp poly clear
  obtain ⟨f,disp,inj,eq,clear'⟩ := fill h a b c C ind germs comp poly clear
  have slide := sweep_embedded_disk ind inj disp C comp poly clear'
  rwa [(eq.mono subset_union_left).image_eq,(eq.mono (subset_union_left.trans subset_union_right)).image_eq,
    (eq.mono (subset_union_right.trans subset_union_right)).image_eq] at slide

private theorem prefix_embedded {P : PLKnot} {v l : List R3} {b : R3} (simple : P.IsSimple)
    (eq : P.vertices = v ++ b::l) : Embedded v b := by
  have inj := (simple_iff_walk P).mp simple
  rw [eq] at inj
  have inside {t : ℝ} (ht : t ∈ Icc 0 (v.length:ℝ)) : t ∈ Ico 0 ((v++b::l).length:ℝ) := by
    simp only [List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact ⟨ht.1,by linarith [ht.2,Nat.cast_nonneg (α := ℝ) l.length]⟩
  intro s hs t ht st
  apply inj (inside hs) (inside ht)
  simpa only [walk_append_left _ _ _ hs,walk_append_left _ _ _ ht,List.headD_cons] using st

private theorem collinear_subdivision {a b c : R3} (emb : Embedded [a,c] b)
    (col : Collinear ℝ ({a,b,c} : Set R3)) : side a c ∪ side c b = side a b := by
  obtain ⟨left,right,avoid⟩ := (embedded_append [a] [c] b).mp emb
  have hac := embedded_ne left
  have hcb := embedded_ne right
  simp only [List.headD_cons,trace_single] at avoid
  apply split_side
  rcases col.wbtw_or_wbtw_or_wbtw with h|h|h
  · exact (hcb ((avoid b h.mem_segment (right_mem_segment ..)).symm)).elim
  · exact h.symm.mem_segment
  · exact (hac (avoid a (left_mem_segment ..) h.mem_segment)).elim

private theorem clock_of_based_slide {k : R3 ≃ₜ R3} {P Q : PLKnot} {a b c : R3} {l : List R3}
    (hp : P.vertices = a::b::l) (hq : Q.vertices = a::c::b::l) (ep : Embedded [a] b) (eq : Embedded [a,c] b)
    (fix : EqOn k id (trace (b::l) a)) (im : k '' side a b = side a c ∪ side c b) :
    Carries k (loop P) (loop Q) := by
  have ka : k a = a := fix (end_mem_trace ..)
  have kb : k b = b := fix (head_mem_trace (b::l) a)
  have front : WalkMap k [a] b [a,c] := walkMap_of_marked_trace (by norm_num) (by norm_num) ep
    (kb.symm ▸ eq) ka (by rw [kb,trace_single,trace_two]; exact im)
  have rest : WalkMap k (b::l) a (b::l) := by
    refine ⟨OrderIso.refl _,rfl,rfl,fun t ht => ?_⟩
    change k (walk (b::l) a t) = walk (b::l) (k a) t
    rw [ka]
    exact fix ⟨t,ht,rfl⟩
  apply WalkMap.closed
  rw [hp,hq,List.headD_cons]
  exact front.append (v' := b::l) (w' := b::l) rest

/-- The embedded disk alone supplies the oriented comparison for a step.
The complementary polygon edges are fixed, so an endpoint-preserving slide
across the disk induces the correct positive circuit reparametrization. -/
theorem triangle_step_of_disk_filling (fill : RelativeDiskFilling) : TriangleStepComparison := by
  intro L M X Y h step reg _ _ hx hy
  cases step with
  | reparam _ _ c =>
    exact same_polygonal_reading hx (show CarriesLink h _ _ from compose_carries_link (f := id) (g := h) c hy)
  | expand S P Q _ _ hP hQ tri avoid =>
    obtain ⟨a,b,c,l,hp,hq,clear⟩ := tri
    let R := trace (b::l) a
    let E := carrier S ∪ R
    let D := carrier (insert P S) ∪ carrier (insert Q S)
    have pim : P.image = side a b ∪ R := by
      rw [image_eq_trace,hp,List.headD_cons]
      exact (trace_append [a] (b::l) a).trans (by simp [R,trace_single])
    have qim : Q.image = (side a c ∪ side c b) ∪ R := by
      rw [image_eq_trace,hq,List.headD_cons]
      exact (trace_append [a,c] (b::l) a).trans (by simp [R,trace_two])
    have incP : P.image ⊆ D := (component_subset (mem_insert P S)).trans subset_union_left
    have incQ : Q.image ⊆ D := (component_subset (mem_insert Q S)).trans subset_union_right
    have incS : carrier S ⊆ D := by
      intro x hS
      obtain ⟨Z,hZ,hx⟩ := mem_iUnion₂.mp hS
      exact Or.inl (component_subset (mem_insert_of_mem P hZ) hx)
    have incR : R ⊆ D := subset_union_right.trans (pim ▸ incP)
    have rim : diskBoundary a b c ⊆ D := union_subset (subset_union_left.trans (pim ▸ incP))
      (subset_union_left.trans (qim ▸ incQ))
    have disp := scaled_displacement_of_germs h h.continuous ((carrier_isCompact hP.1).union (carrier_isCompact hQ.1)) reg
    obtain ⟨cs,ps⟩ := cuts_image_of_segments disp incS (carrier_segments (hP.1.subset (subset_insert ..)))
    obtain ⟨cr,pr⟩ := cuts_image_of_segments disp incR (walk_segments (b::l) a)
    let C := h '' E
    have comp : IsCompact C := by simpa only [C,E,image_union] using cs.union cr
    have poly : HasCutPlanes C := by simpa only [C,E,image_union] using ps.union pr
    have target : {v | v ∈ Q.vertices.take 3} = ({a,b,c} : Set R3) := by
      ext x; simp [hq,List.take_succ_cons,or_comm]
    have off (x : R3) (hd : x ∈ disk a b c) (hc : h x ∈ C) : x = a ∨ x = b := by
      rcases h.injective.mem_set_image.mp hc with hs|hr
      · obtain ⟨Z,hZ,hz⟩ := mem_iUnion₂.mp hs
        exact (disjoint_left.mp (avoid _ hZ) (target ▸ hd) hz).elim
      · exact complement_meets_ends hp clear ⟨hr,hd⟩
    have ep : Embedded [a] b := prefix_embedded (hP.2.1 P (mem_insert ..)) hp
    have eq : Embedded [a,c] b := prefix_embedded (hQ.2.1 Q (mem_insert ..)) hq
    have slide : RelativeSlide C (h '' side a b) (h '' side a c ∪ h '' side c b) := by
      rcases independent_or_collinear (c := c) (embedded_ne ep) with ind|col
      · exact disk_slide_of_filling fill h ind (fun x p => reg x (rim p)) C comp poly off
      · rw [←image_union,collinear_subdivision eq col]
        exact RelativeSlide.refl ..
    obtain ⟨g,pl,hold,move⟩ := slide
    let k := h.trans (g.trans h.symm)
    have fix : EqOn k id E := fun x he =>
      h.symm_apply_eq.mpr (hold (mem_image_of_mem h he))
    have kim : k '' side a b = side a c ∪ side c b := by
      change (h.symm ∘ g ∘ h) '' _ = _
      rw [image_comp,image_comp,move,←image_union,image_image]
      simp
    have kk := clock_of_based_slide hp hq ep eq (fix.mono subset_union_right) kim
    have still (p : PLKnot) (mem : p ∈ S) : Carries k (loop p) (loop p) :=
      ⟨OrderIso.refl _,fun _ => rfl,fun t => fix (Or.inl (component_subset mem ((loop_range p) ▸ mem_range_self t)))⟩
    have carr : CarriesLink k (insert P S) (insert Q S) := by
      constructor
      · rintro _ (rfl|hp)
        · exact ⟨Q,mem_insert ..,kk⟩
        · exact ⟨_,mem_insert_of_mem Q hp,still _ hp⟩
      · rintro _ (rfl|hq)
        · exact ⟨P,mem_insert ..,kk⟩
        · exact ⟨_,mem_insert_of_mem P hq,still _ hq⟩
    have all := compose_carries_link (f := k ∘ h.symm) (g := h)
      (compose_carries_link (f := h.symm) (g := k) (inverse_carries_link hx) carr) hy
    exact ⟨g,pl,by simpa only [k,comp_def,Homeomorph.trans_apply,Homeomorph.apply_symm_apply] using all⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
