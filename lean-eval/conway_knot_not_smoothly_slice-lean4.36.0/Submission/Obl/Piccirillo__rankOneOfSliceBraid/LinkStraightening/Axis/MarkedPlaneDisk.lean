-- Adapted from this LOT tree, o154/x0374 at 4081ede, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/MarkedPlaneDisk.lean.
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Annular.SphereGraph.Theta

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.MarkedPlaneDisk

open Set
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Annular.SphereGraph
  (exists_homeomorph_two_arcs image_inside)

/-- A plane chart for a Jordan disk with two specified, oriented boundary arcs. -/
theorem marked_square {A B : Set Plane} {p q : Plane} (hA : IsArcBetween A p q)
    (hB : IsArcBetween B q p) (meet : ∀ z ∈ A, z ∈ B → z = p ∨ z = q) :
    ∃ e : Plane ≃ₜ Plane, e cornerNE = p ∧ e cornerSW = q ∧
      e '' (sideTop ∪ sideLeft) = A ∧ e '' (sideBottom ∪ sideRight) = B ∧
      e '' (_root_.Schoenflies.Plane.closedSquare 0 1) = (A ∪ B) ∪ inside (A ∪ B) := by
  let U := sideTop ∪ sideLeft
  let V := sideBottom ∪ sideRight
  have hU : IsArcBetween U cornerNE cornerSW := isArcBetween_upperSides
  have hV : IsArcBetween V cornerSW cornerNE := isArcBetween_lowerSides
  have J : IsJordanCurve (U ∪ V) := IsJordanCurve.of_two_arcs hU hV upperSides_meet_lowerSides
  obtain ⟨g,first,ends⟩ := exists_homeomorph_two_arcs hU hV upperSides_meet_lowerSides hA hB meet
  obtain ⟨e,agree⟩ := jordan_schoenflies_of_homeomorph J (IsJordanCurve.of_two_arcs hA hB meet) g
  have ne : cornerNE ∈ U ∪ V := Or.inl hU.left_mem
  have sw : cornerSW ∈ U ∪ V := Or.inl hU.right_mem
  have hp := (agree ⟨cornerNE,ne⟩).trans (ends ne sw).1
  have hq := (agree ⟨cornerSW,sw⟩).trans (ends ne sw).2
  have on {x : Plane} (hx : x ∈ U ∪ V) : e x ∈ A ∪ B := by
    rw [show e x = (g ⟨x,hx⟩ : Plane) from agree ⟨x,hx⟩]
    exact (g ⟨x,hx⟩).property
  have onto {y : Plane} (hy : y ∈ A ∪ B) : ∃ x ∈ U ∪ V, e x = y := by
    obtain ⟨x,hx⟩ := g.surjective ⟨y,hy⟩
    exact ⟨x,x.property,(agree x).trans (congrArg Subtype.val hx)⟩
  have upper {x : Plane} (hx : x ∈ U ∪ V) : x ∈ U ↔ e x ∈ A := by
    rw [show e x = (g ⟨x,hx⟩ : Plane) from agree ⟨x,hx⟩]
    exact first ⟨x,hx⟩
  have lower {x : Plane} (hx : x ∈ U ∪ V) : x ∈ V ↔ e x ∈ B := by
    constructor
    · intro hVx
      rcases on hx with hAx | hBx
      · rcases upperSides_meet_lowerSides x ((upper hx).mpr hAx) hVx with rfl | rfl
        · exact hp ▸ hB.right_mem
        · exact hq ▸ hB.left_mem
      · exact hBx
    · intro hBex
      rcases hx with hUx | hVx
      · rcases meet _ ((upper (Or.inl hUx)).mp hUx) hBex with he | he
        · exact (e.injective (he.trans hp.symm)) ▸ hV.right_mem
        · exact (e.injective (he.trans hq.symm)) ▸ hV.left_mem
      · exact hVx
  have total : e '' (U ∪ V) = A ∪ B := Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact on hx) (fun _ hy => onto hy)
  refine ⟨e,hp,hq,Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact (upper (Or.inl hx)).mp hx) ?_,
    Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact (lower (Or.inr hx)).mp hx) ?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := onto (Or.inl hy)
    exact ⟨x,(upper hx).mpr hy,rfl⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := onto (Or.inr hy)
    exact ⟨x,(lower hx).mpr hy,rfl⟩
  · rw [← modelCurve_union_inside, image_union, image_inside, modelCurve_eq_sides, total]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.MarkedPlaneDisk
