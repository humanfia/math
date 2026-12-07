-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/ShiftInTube.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/ShiftInTube.lean.
-- Adapted from LOT o011, branch x0254, d94b553, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/ShiftInTube.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.ProjectedTube
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.SquareShift
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.TubeInterior

/-! Extending the two corner shifts by the identity outside a physical tube. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.ProjectedTube

open Set Function
open Piccirillo__collarTriangulatedRegion (Formulas)
open SpatialPrism (square)

noncomputable section

variable {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : Y → E} {K P : Set Y} {ε r : ℝ} (T : ProjectedTube q K P ε)

def alterMark (small : r ≤ ε) (s : Bool) (z : K ×ˢ square ε) : K ×ˢ square ε :=
  ⟨(z.val.1,shiftCorner r s z.val.2),z.property.1,shift_maps_square small s z.property.2⟩

def shiftWithin (small : r ≤ ε) (s : Bool) (y : P) : P := T.chart (alterMark small s (T.chart.symm y))

theorem continuous_shiftWithin (small : r ≤ ε) (s : Bool) : Continuous (T.shiftWithin small s) := by
  have mark : Continuous (alterMark (K := K) small s) := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_shiftCorner r s).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  exact T.chart.continuous.comp (mark.comp T.chart.symm.continuous)

def shift (small : r ≤ ε) (s : Bool) (y : Y) : Y := by
  classical
  exact if hy : y ∈ P then (T.shiftWithin small s ⟨y,hy⟩).val else y

theorem shift_in (small : r ≤ ε) (s : Bool) (y : P) : T.shift small s y.val = (T.shiftWithin small s y).val :=
  dite_eq_left y.property

theorem shift_out (small : r ≤ ε) (s : Bool) {y : Y} (out : y ∉ P) : T.shift small s y = y :=
  dite_eq_right out

theorem shift_mem_iff (small : r ≤ ε) (s : Bool) (y : Y) : T.shift small s y ∈ P ↔ y ∈ P := by
  by_cases hy : y ∈ P
  · have e := T.shift_in small s ⟨y,hy⟩
    exact ⟨fun _ => hy,fun _ => e ▸ (T.shiftWithin small s ⟨y,hy⟩).property⟩
  · rw [T.shift_out small s hy]

theorem shift_fixed_at (small : r ≤ ε) (s : Bool) (y : P)
    (far : r ≤ radial (T.chart.symm y).val.2) : T.shift small s y.val = y.val := by
  have same : alterMark small s (T.chart.symm y) = T.chart.symm y :=
    Subtype.ext (Prod.ext rfl (shift_fixed s far))
  rw [T.shift_in]
  change (T.chart (alterMark small s (T.chart.symm y))).val = _
  rw [same,T.chart.apply_symm_apply]

theorem shift_continuous (small : r ≤ ε) (s : Bool) (closed : IsClosed P)
    (wall : ∀ y : P, y.val ∈ frontier P → r ≤ radial (T.chart.symm y).val.2) : Continuous (T.shift small s) := by
  have onP : ContinuousOn (T.shift small s) P := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp (T.continuous_shiftWithin small s)).congr (fun y => (T.shift_in small s y).symm))
  have off : ContinuousOn (T.shift small s) (interior P)ᶜ := continuous_id.continuousOn.congr (by
    intro y hy
    by_cases inside : y ∈ P
    · exact T.shift_fixed_at small s ⟨y,inside⟩ (wall ⟨y,inside⟩ ⟨subset_closure inside,hy⟩)
    · exact T.shift_out small s inside)
  have cover : P ∪ (interior P)ᶜ = univ := eq_univ_of_forall fun x =>
    (em (x ∈ interior P)).elim (fun hx => Or.inl (interior_subset hx)) Or.inr
  exact continuousOn_univ.mp (cover ▸ onP.union_of_isClosed off closed isOpen_interior.isClosed_compl)

theorem shift_physical_formulas (small : r ≤ ε) (s : Bool) :
    ∃ F : Finset (E →ᵃ[ℝ] E), ∀ y, ∃ M ∈ F, q (T.shift small s y) = M (q y) := by
  classical
  obtain ⟨B,inverse⟩ := T.backward
  obtain ⟨F,forward⟩ := T.forward
  have midpoint : Formulas (fun x : E × (ℝ × ℝ) => (x.1,shiftCorner r s x.2)) :=
    Formulas.id.fst.pair ((formulas_shiftCorner r s).comp Formulas.id.snd)
  obtain ⟨M,middle⟩ := midpoint
  let S := Finset.image₂ AffineMap.comp F (Finset.image₂ AffineMap.comp M B)
  refine ⟨insert (AffineMap.id ℝ E) S,fun y => ?_⟩
  by_cases inside : y ∈ P
  · let v : P := ⟨y,inside⟩
    let z := T.chart.symm v
    obtain ⟨b,hb,ib⟩ := inverse v
    obtain ⟨m,hm,im⟩ := middle (projectMark q z.val)
    obtain ⟨f,hf,ov⟩ := forward (alterMark small s z)
    refine ⟨f.comp (m.comp b),Finset.mem_insert_of_mem (Finset.mem_image₂.mpr
      ⟨f,hf,m.comp b,Finset.mem_image₂.mpr ⟨m,hm,b,hb,rfl⟩,rfl⟩),?_⟩
    rw [show y = v.val from rfl,T.shift_in]
    exact ov.trans (congrArg f (im.trans (congrArg m ib)))
  · exact ⟨AffineMap.id ℝ E,Finset.mem_insert_self ..,congrArg q (T.shift_out small s inside)⟩

/-- An ambient local coordinate projection and an arc through each marked
point imply that the smaller square misses the frontier of the full tube. -/
theorem wall_radial {position : Y → LeanEval.KnotTheory.R3} (hp : IsLocalHomeomorph position)
    (arcs : HasCoreArcs K) (y : P) (atWall : y.val ∈ frontier P) : ε ≤ radial (T.chart.symm y).val.2 := by
  by_contra! hi
  let z := T.chart.symm y
  have interiorSquare : z.val.2 ∈ interior (square ε) := by
    change z.val.2 ∈ interior (Icc (-ε) ε ×ˢ Icc (-ε) ε)
    rw [interior_prod_eq,interior_Icc]
    exact ⟨abs_lt.mp (lt_of_le_of_lt (le_max_left ..) hi),abs_lt.mp (lt_of_le_of_lt (le_max_right ..) hi)⟩
  have h := tube_inner_mem hp arcs T.chart z interiorSquare
  rw [show T.chart z = y from T.chart.apply_symm_apply y] at h
  exact atWall.2 h

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.ProjectedTube
