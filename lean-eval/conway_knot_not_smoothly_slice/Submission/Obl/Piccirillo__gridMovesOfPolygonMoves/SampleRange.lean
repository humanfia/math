import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SectionEquivalence
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.FirstReturn

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap
open Submission.Lib.OrientedPolygonMoves
open Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

namespace CycleMovie

/-- The union of all the half-open edges. -/
noncomputable def carrier {V : Type*} (M : CycleMovie V) (t : unitInterval) : Set R3 :=
  range fun p : V × Ico (0:ℝ) 1 => M.edge t p.1 p.2

end CycleMovie

namespace HeightRuler

variable {V : Type*} {M : CycleMovie V} (r : HeightRuler M)

theorem height_edge (t : unitInterval) (v : V) (s : ℝ) :
    M.height (M.edge t v s) = (1-s)*r.height (r.number v) + s*r.height (r.number (M.next v)) := by
  simp only [CycleMovie.edge,lineMap_apply_module,map_add,map_smul,smul_eq_mul,M.stationary t,
    ← r.vertex_height]

private theorem node_at {v : V} {j : ℕ} (h :
    (r.number v ≤ j ∧ j < r.number (M.next v)) ∨
    (r.number (M.next v) < j ∧ j ≤ r.number v)) :
    ∃ p : r.cycle.Node, p.1=v ∧ r.ordinal p=j := by
  rcases h with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · have up := lo.trans_lt hi
    have bound : j-r.number v < r.cycle.width v := by
      simp [SlicedCycle.width,cycle,up]
      omega
    exact ⟨⟨v,j-r.number v,bound⟩,rfl,by simp [ordinal,up]; omega⟩
  · have down : ¬r.number v < r.number (M.next v) := (lo.trans_le hi).not_gt
    have bound : r.number v-j < r.cycle.width v := by
      simp [SlicedCycle.width,cycle,down]
      omega
    exact ⟨⟨v,r.number v-j,bound⟩,rfl,by simp [ordinal,down]; omega⟩

/-- The sampled points are precisely the physical crossings of the ruler
planes with the spatial link. Subdivision vertices are counted once. -/
theorem range_sample (t : unitInterval) :
    range (r.sample t) = M.carrier t ∩ M.height ⁻¹' range r.height := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨⟨(p.1,⟨r.fraction p,r.fraction_mem p⟩),rfl⟩,⟨r.ordinal p,(r.height_sample t p).symm⟩⟩
  · rintro ⟨⟨⟨v,⟨s,hs⟩⟩,rfl⟩,⟨j,hj⟩⟩
    change r.height j = M.height (M.edge t v s) at hj
    rw [r.height_edge] at hj
    have slope := r.next_number_ne v
    have hit : (r.number v ≤ j ∧ j < r.number (M.next v)) ∨
        (r.number (M.next v) < j ∧ j ≤ r.number v) := by
      rcases lt_or_gt_of_ne slope with lt | gt
      · have neg := sub_pos.mpr (r.increasing lt)
        refine .inr ⟨r.increasing.lt_iff_lt.mp ?_,r.increasing.le_iff_le.mp ?_⟩
        · nlinarith [mul_pos (sub_pos.mpr hs.2) neg]
        · nlinarith [mul_nonneg hs.1 neg.le]
      · have pos := sub_pos.mpr (r.increasing gt)
        refine .inl ⟨r.increasing.le_iff_le.mp ?_,r.increasing.lt_iff_lt.mp ?_⟩
        · nlinarith [mul_nonneg hs.1 pos.le]
        · nlinarith [mul_pos (sub_pos.mpr hs.2) pos]
    obtain ⟨p,rfl,hp⟩ := r.node_at hit
    have ne := sub_ne_zero.mpr (r.increasing.injective.ne (r.next_number_ne p.1))
    have event : r.fraction p = s := by
      rw [fraction,hp,div_eq_iff ne,hj]
      ring
    exact ⟨p,congrArg (M.edge t p.1) event⟩

end HeightRuler

namespace PolygonStages

variable {I : Type*} (M : PolygonStages I)

/-- The edge presentation has the same underlying point set as the polygons. -/
theorem carrier (t : unitInterval) :
    M.cycles.carrier t = ⋃ i, (M.poly t i).image := by
  ext x
  constructor
  · rintro ⟨⟨v,⟨s,hs⟩⟩,rfl⟩
    exact mem_iUnion.mpr ⟨v.1,_,M.time_mem t v hs,(M.edge_poly t v (Ico_subset_Icc_self hs)).symm⟩
  · intro h
    obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp h
    have floor : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu.1
    have bound : ⌊u⌋.toNat < M.arity i := by
      apply (Int.toNat_lt floor).mpr
      apply Int.floor_lt.mpr
      simpa [M.length] using hu.2
    let v : M.Vertex := ⟨i,⌊u⌋.toNat,bound⟩
    let s : Ico (0:ℝ) 1 := ⟨Int.fract u,Int.fract_nonneg _,Int.fract_lt_one _⟩
    refine ⟨(v,s),?_⟩
    change M.edge t v s.val = _
    rw [M.edge_poly t v (Ico_subset_Icc_self s.property)]
    have clk : (v.2.val:ℝ)+s.val=u := by
      change (⌊u⌋.toNat:ℝ)+Int.fract u=u
      have ci : (⌊u⌋.toNat:ℝ)=(⌊u⌋:ℝ) := by exact_mod_cast Int.toNat_of_nonneg floor
      rw [ci,Int.floor_add_fract]
    rw [clk]

end PolygonStages

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
