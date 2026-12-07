-- Adapted from: here:o004
import Submission.Lib.RelativeGraphBraiding.GenericShadow
import Submission.Lib.RelativeGraphBraiding.GraphPerturbation
import Submission.Lib.RelativeGraphBraiding.EdgeAmbient

namespace Submission.Lib.RelativeGraphBraiding

open LeanEval.KnotTheory Set Function AffineMap
open Submission.Lib.KnotTrace (Plane)
open GraphPerturbation GenericShadow

noncomputable section

abbrev projection : R3 →ᵃ[ℝ] Plane := horizontal.toLinearMap.toAffineMap

def vertices {ι : Type*} (first last : ι → R3) : Set R3 := range first ∪ range last

def marks {ι : Type*} (first last : ι → R3) : Set Plane := insert 0 (horizontal '' vertices first last)

/-- A regular edge projection records the axis as an additional marked point. -/
structure RegularDiagram {ι : Type*} (first last : ι → R3) : Prop where
  injective : InjOn horizontal (vertices first last)
  offAxis : (0 : Plane) ∉ horizontal '' vertices first last
  arrangement : Regular (marks first last)

variable {ι : Type*} {first last : ι → R3}

theorem first_vertex (i : ι) : first i ∈ vertices first last := Or.inl (mem_range_self i)
theorem last_vertex (i : ι) : last i ∈ vertices first last := Or.inr (mem_range_self i)

theorem vertex_mark {v : R3} (hv : v ∈ vertices first last) : horizontal v ∈ marks first last :=
  Or.inr (mem_image_of_mem _ hv)

def supportingLine (first last : ι → R3) (i : ι) : Flat := line[ℝ,horizontal (first i),horizontal (last i)]

theorem supportingLine_mem (i : ι) : supportingLine first last i ∈ secants (marks first last) :=
  mem_secants.mpr ⟨_,vertex_mark (first_vertex i),_,vertex_mark (last_vertex i),rfl⟩

theorem segment_in_line {a b : Plane} : segment ℝ a b ⊆ line[ℝ,a,b] := by
  rintro x hx
  obtain ⟨t,_,rfl⟩ := segment_eq_image_lineMap ℝ a b ▸ hx
  exact lineMap_mem_affineSpan_pair ..

theorem projected_in_line {i : ι} {x : R3} (hx : x ∈ segment ℝ (first i) (last i)) :
    horizontal x ∈ supportingLine first last i := by
  apply segment_in_line
  change projection x ∈ segment ℝ (projection (first i)) (projection (last i))
  rw [← image_segment ℝ projection]
  exact ⟨x,hx,rfl⟩

theorem RegularDiagram.distinct_ends (R : RegularDiagram first last) (E : EmbeddedEdges first last) (i : ι) :
    horizontal (first i) ≠ horizontal (last i) := fun h =>
  E.nondegenerate i (R.injective (first_vertex i) (last_vertex i) h)

theorem RegularDiagram.ends_only (R : RegularDiagram first last) (E : EmbeddedEdges first last)
    {i : ι} {p : Plane} (hp : p ∈ marks first last) (hline : p ∈ supportingLine first last i) :
    p = horizontal (first i) ∨ p = horizontal (last i) :=
  R.arrangement.vertices _ (vertex_mark (first_vertex i)) _ (vertex_mark (last_vertex i))
    (R.distinct_ends E i) _ hp hline

theorem RegularDiagram.line_injective (R : RegularDiagram first last) (E : EmbeddedEdges first last) :
    Injective (supportingLine first last) := by
  intro i j eq
  by_contra ne
  have endpt {x : R3} (hv : x ∈ vertices first last) (hl : horizontal x ∈ supportingLine first last j) :
      x ∈ segment ℝ (first i) (last i) := by
    rcases R.ends_only E (vertex_mark hv) (eq ▸ hl) with h | h
    · rw [R.injective hv (first_vertex i) h]
      exact left_mem_segment ..
    · rw [R.injective hv (last_vertex i) h]
      exact right_mem_segment ..
  exact E.nondegenerate j (E.distinct i j ne
    ⟨endpt (first_vertex j) (left_mem_affineSpan_pair ..),left_mem_segment ..⟩
    ⟨endpt (last_vertex j) (right_mem_affineSpan_pair ..),right_mem_segment ..⟩)

theorem RegularDiagram.segment_injective (R : RegularDiagram first last) (E : EmbeddedEdges first last)
    (i : ι) : InjOn horizontal (segment ℝ (first i) (last i)) := by
  rintro x hx y hy eq
  obtain ⟨s,_,rfl⟩ := segment_eq_image_lineMap ℝ (first i) (last i) ▸ hx
  obtain ⟨t,_,rfl⟩ := segment_eq_image_lineMap ℝ (first i) (last i) ▸ hy
  change projection _ = projection _ at eq
  simp only [projection.apply_lineMap] at eq
  rw [lineMap_injective (k := ℝ) (R.distinct_ends E i) eq]

theorem RegularDiagram.at_mark (R : RegularDiagram first last) (E : EmbeddedEdges first last)
    {i : ι} {x : R3} (hx : x ∈ segment ℝ (first i) (last i)) (hm : horizontal x ∈ marks first last) :
    x ∈ vertices first last := by
  rcases R.ends_only E hm (projected_in_line hx) with h | h
  · exact (R.segment_injective E i hx (left_mem_segment ..) h) ▸ first_vertex i
  · exact (R.segment_injective E i hx (right_mem_segment ..) h) ▸ last_vertex i

theorem axis_on_line_of_turn_zero {a b : Plane} (ne : a ≠ b) (h : turn a b = 0) :
    (0 : Plane) ∈ line[ℝ,a,b] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  rw [turn_apply] at h
  by_cases hx : b.1 = a.1
  · have hy : b.2-a.2 ≠ 0 := sub_ne_zero.mpr (fun eq => ne (Prod.ext hx.symm eq.symm))
    refine ⟨-a.2/(b.2-a.2),?_⟩
    ext <;> simp [lineMap_apply_module,smul_eq_mul] <;> field_simp <;> nlinarith [h]
  · have hx' := sub_ne_zero.mpr hx
    refine ⟨-a.1/(b.1-a.1),?_⟩
    ext <;> simp [lineMap_apply_module,smul_eq_mul] <;> field_simp <;> nlinarith [h]

theorem RegularDiagram.turn_ne_zero (R : RegularDiagram first last) (E : EmbeddedEdges first last)
    (i : ι) : turn (horizontal (first i)) (horizontal (last i)) ≠ 0 := by
  intro zero
  rcases R.ends_only E (show (0 : Plane) ∈ marks first last from Or.inl rfl)
      (axis_on_line_of_turn_zero (R.distinct_ends E i) zero) with h | h
  · exact R.offAxis ⟨_,first_vertex i,h.symm⟩
  · exact R.offAxis ⟨_,last_vertex i,h.symm⟩

/-- In a regular projected graph the strict obstacle fiber of any edge has at
most one point. Shared vertices contribute no strict crossings. -/
theorem RegularDiagram.strict_fiber (R : RegularDiagram first last) (E : EmbeddedEdges first last)
    (i : ι) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    {x | atPagePoint (fun j : {j // j ≠ i} => first j) (fun j => last j) (first i) (last i) t x ∧
      x 2 ≠ (lineMap (first i) (last i) t) 2}.Subsingleton := by
  let z := lineMap (first i) (last i) t
  have hz : z ∈ segment ℝ (first i) (last i) := lineMap_mem_segment ℝ _ _ ht
  rintro x ⟨⟨⟨j,hx⟩,px⟩,nx⟩ y ⟨⟨⟨k,hy⟩,py⟩,_⟩
  change horizontal x = horizontal z at px
  change horizontal y = horizontal z at py
  have outside : horizontal z ∉ marks first last := by
    intro hm
    have eq := R.injective (R.at_mark E hx (px ▸ hm)) (R.at_mark E hz hm) px
    exact nx (congrArg (fun u : R3 => u 2) eq)
  have lines := R.arrangement.crossings _ outside _ (supportingLine_mem i)
    _ (supportingLine_mem j.val) _ (supportingLine_mem k.val)
    (projected_in_line hz) (px ▸ projected_in_line hx) (py ▸ projected_in_line hy)
  rcases lines with e | e | e
  · exact (j.property (R.line_injective E e).symm).elim
  · have e' := R.line_injective E e
    exact R.segment_injective E j.val hx (e' ▸ hy) (px.trans py.symm)
  · exact (k.property (R.line_injective E e).symm).elim

/-- Every edge of an embedded regular diagram has admissible one-sided cuts
relative to every other edge of the graph. -/
theorem RegularDiagram.cuts [Finite ι] (R : RegularDiagram first last) (E : EmbeddedEdges first last)
    (i : ι) : Nonempty (EdgeCuts (fun j : {j // j ≠ i} => first j) (fun j => last j) (first i) (last i)) := by
  apply exists_edgeCuts
  · apply finite_crossingTimes _ _ (R.distinct_ends E i)
    intro j x hx y hy
    exact secants_inter_single (supportingLine_mem i) (supportingLine_mem j.val)
      (fun e => j.property (R.line_injective E e).symm) ⟨segment_in_line hx.1,segment_in_line hx.2⟩
      ⟨segment_in_line hy.1,segment_in_line hy.2⟩
  · exact fun t ht => oneSidedAt_of_subsingleton (R.strict_fiber E i t ht)

end
end Submission.Lib.RelativeGraphBraiding
