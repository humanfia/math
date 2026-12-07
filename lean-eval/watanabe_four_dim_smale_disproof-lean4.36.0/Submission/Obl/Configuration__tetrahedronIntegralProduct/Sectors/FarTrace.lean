import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarCylinder

/-! # The radial traces in a one-point end -/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarSector

open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.DiskGraphForms Submission.Lib.GraphCutoffFlux
open CylinderSector Set Filter Topology
open scoped ContDiff

noncomputable section
variable (c : FarSector) {p q : SmoothLoop} (H : SmoothFamily p q)

private theorem incident_edges (i j k : Fin 4) (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j) :
    ∃ e f : Fin 6, e ≠ f ∧
      ((firstVertex e = k ∧ lastVertex e = i) ∨ (firstVertex e = i ∧ lastVertex e = k)) ∧
      ((firstVertex f = k ∧ lastVertex f = j) ∨ (firstVertex f = j ∧ lastVertex f = k)) := by
  decide +revert

private theorem edge_of_incident (A : ThreeForm (ℝ × PolarChart)) {e : Fin 6} {i : Fin 4}
    (hi : i ≠ c.far) (he : (firstVertex e = c.far ∧ lastVertex e = i) ∨
      (firstVertex e = i ∧ lastVertex e = c.far)) : c.endEdge H A e = c.crossForm H i := by
  rcases he with h|h <;> simp only [endEdge,h.1,h.2,hi,ite_true,ite_false]

/-- Agreement of two directions incident to the escaping vertex on an
entire face gives agreement of the corresponding tangential forms. -/
theorem normal_zero_of_cross_eq (A : ThreeForm (ℝ × PolarChart)) {x : Coord 19} (hx : c.sector.valid x)
    {l : Fin 19} (hz : x l = 0) {i j : Fin 4} (hi : i ≠ c.far) (hj : j ≠ c.far) (hij : i ≠ j)
    (heq : ∀ y, c.crossDirection H i (eraseCoordinate l y) = c.crossDirection H j (eraseCoordinate l y)) :
    normalCoefficients (c.endGraph H A) l x = 0 := by
  let L := eraseCoordinate l
  have hL : L x = x := eraseCoordinate_eq_self _ hz
  obtain ⟨e,f,hef,he,hf⟩ := incident_edges i j c.far hi hj hij
  have hcross (k) : (c.crossForm H k x).compContinuousLinearMap L =
      pull (c.crossDirection H k ∘ L) cutoffAngular x := by
    have h := pull_comp_at cutoffAngular (L.differentiableAt (x := x))
      ((c.smoothAt_crossDirection H k (hL.symm ▸ hx)).differentiableAt (by simp))
    simpa only [pull,L.fderiv,hL,Function.comp_apply,crossForm] using h
  have hzero : (c.endWedge H A x).compContinuousLinearMap L = 0 := by
    rw [endWedge,← edgeWedge_pullback]
    apply edgeWedge_zero_of_repeat hef
    simp only [c.edge_of_incident H A hi he,c.edge_of_incident H A hj hf,hcross]
    exact congrArg (fun g ↦ pull g cutoffAngular x) (funext heq)
  exact mul_eq_zero_of_right _ (tangential_coefficient_zero _ l hzero)

/-- The coordinates in the monomial scale of an auxiliary pair. -/
def slots {i j : Fin 4} (h : i ≠ j) : Finset (Fin 19) :=
  (scaleIndices c.ranks (chordGap c.ranks (c.order.symm.injective.ne h))).map cylinderRatioSlots

theorem erased_scale_zero {i j : Fin 4} (h : i ≠ j) {l : Fin 19} (hl : l ∈ c.slots h)
    (y : Coord 19) : c.sector.scale h (eraseCoordinate l y) = 0 := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hl
  apply sectorScale_zero_of_ratio _ (k := k) _ (Finset.mem_filter.mp hk).2
  rw [coordinateSector_ratios,eraseCoordinate_apply,ite_eq_left rfl]

theorem slot_lower_zero {i j : Fin 4} (h : i ≠ j) {l : Fin 19} (hl : l ∈ c.slots h) (D : ℝ) :
    cylinderLower D l = 0 := by
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hl
  exact cylinderLower_slot _ _

/-- On a finite chord's radial face, its two endpoints give the same far
direction including their derivatives tangent to the face. -/
theorem normal_zero_near (A : ThreeForm (ℝ × PolarChart)) {x : Coord 19} (hx : c.sector.valid x)
    {i j : Fin 4} (h : i ≠ j) (hi : i ≠ c.far) (hj : j ≠ c.far)
    {l : Fin 19} (hl : l ∈ c.slots h) (hz : x l = 0) :
    normalCoefficients (c.endGraph H A) l x = 0 := by
  apply c.normal_zero_of_cross_eq H A hx hz hi hj h
  intro y
  have he := c.sector.chord h (eraseCoordinate l y)
  rw [c.erased_scale_zero h hl,zero_smul,sub_eq_zero] at he
  simp only [crossDirection,transformed,he]

/-- The inverse radius vanishes on every face contributing a logarithmic
factor to its cutoff. All three incident directions then coincide. -/
theorem normal_zero_infinity (A : ThreeForm (ℝ × PolarChart)) {x : Coord 19} (hx : c.sector.valid x)
    {l : Fin 19} (hl : l ∈ c.slots c.distinct) (hz : x l = 0) :
    normalCoefficients (c.endGraph H A) l x = 0 := by
  have htwo (k : Fin 4) : ∃ i j : Fin 4, i ≠ k ∧ j ≠ k ∧ i ≠ j := by decide +revert
  obtain ⟨i,j,hi,hj,hij⟩ := htwo c.far
  apply c.normal_zero_of_cross_eq H A hx hz hi hj hij
  intro y
  simp only [crossDirection,invLength,c.erased_scale_zero c.distinct hl,zero_mul,zero_smul]

end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarSector
