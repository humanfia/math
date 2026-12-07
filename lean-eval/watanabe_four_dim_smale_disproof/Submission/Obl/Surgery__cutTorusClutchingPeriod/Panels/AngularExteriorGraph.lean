import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularEndEdges
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutoffLimit
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.ExteriorPositions

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, AngularExteriorGraph.lean. -/

/-!
# Two exterior vertices force a mixed angular graph to vanish

There are five exterior edges. Their fifteen slots factor through one
time coordinate and three relative four-vectors. If a transformed chord
is zero, its angular form vanishes pointwise.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder Submission.Lib.AngularPairBoundary
open Submission.Lib.DiskGraphForms Submission.Lib.DiskGraphCalculus Submission.Lib.CubicalGraphStokes
open CylinderSector Function
open scoped ContDiff

noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem angular_wedge_zero {m e : ℕ} (K : ThreeForm (ℝ × E)) (t : P → ℝ) (V : P → Fin (m+1) → E)
    (a b : Fin e → Fin (m+1)) {x : P} (ht : DifferentiableAt ℝ t x)
    (hv : ∀ i, DifferentiableAt ℝ (fun y ↦ V y i) x) (hd : 1+m*4 < e*3) :
    edgeWedge (AngularRank.edgeForms K t V a b x) = 0 := by
  by_cases hsep : ∀ j, V x (a j) ≠ V x (b j)
  · exact AngularRank.wedge_zero K a b ht hv hsep hd
  · push Not at hsep
    obtain ⟨j,hj⟩ := hsep
    change edgeWedgeMultilinear (AngularRank.edgeForms K t V a b x) = 0
    exact edgeWedgeMultilinear.map_coord_zero j (MixedAngular.at_zero K (a := t)
      (v := fun y ↦ V y (b j) - V y (a j)) (sub_eq_zero.mpr hj.symm))

theorem five_mixed_edges_zero (η : Fin 6 → P [⋀^Fin 3]→L[ℝ] ℝ) (l : Fin 6) (K : ThreeForm (ℝ × E))
    (t : P → ℝ) (V : P → Fin 4 → E) {x : P} (ht : DifferentiableAt ℝ t x) (hv : ∀ i, DifferentiableAt ℝ (fun y ↦ V y i) x)
    (he : ∀ e ≠ l, η e = AngularRank.edgeForms K t V firstVertex lastVertex x e) :
    numberedEdgeWedge (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18) η = 0 := by
  let a := firstVertex ∘ l.succAboveEmb
  let b := lastVertex ∘ l.succAboveEmb
  have hh : η ∘ l.succAboveEmb = AngularRank.edgeForms K t V a b x := funext (fun i ↦ he _ (Fin.succAbove_ne l i))
  have hw := edgeWedge_zero_of_subfamily η l.succAboveEmb (hh ▸ angular_wedge_zero K t V a b ht hv (by decide))
  exact (congrArg (reindexSlots (P := P) (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)) hw).trans (map_zero _)

theorem positionedGraph_zero_two_outside {M : ExteriorPosition} {A : ThreeForm (ℝ × PolarChart)}
    {K : ThreeForm (ℝ × E)} {R : ℝ} (hext : M.Exterior A K R) : ZeroAtTwoExteriorVertices A R := by
  intro x hx i j hij hi hj
  let η (e : Fin 6) := pull (cylinderEdge e) (pairForm A) x
  let t (z : Coord 19) := z 0
  let V (z : Coord 19) (k : Fin 4) := M.position (t z,parameter (cylinderSpace z),cylinderVertex k z)
  have ht : ContDiff ℝ ∞ t := contDiff_apply ℝ _ 0
  have hv (k : Fin 4) : ContDiff ℝ ∞ (fun z ↦ V z k) :=
    M.smooth.comp (ht.prodMk ((contDiff_parameter.comp smooth_cylinderSpace).prodMk (smooth_cylinderVertex k)))
  obtain ⟨l,hl⟩ := cover_five_edges hij
  change ∀ e ≠ l, firstVertex e = i ∨ firstVertex e = j ∨ lastVertex e = i ∨ lastVertex e = j at hl
  apply five_mixed_edges_zero η l K t V (ht.differentiable (by simp) _) (fun k ↦ (hv k).differentiable (by simp) _)
  intro e hel
  have hlarge : R < max ‖cylinderVertex (firstVertex e) x‖ ‖cylinderVertex (lastVertex e) x‖ := by
    rcases hl e hel with h|h|h|h
    · exact lt_max_of_lt_left (h ▸ hi)
    · exact lt_max_of_lt_left (h ▸ hj)
    · exact lt_max_of_lt_right (h ▸ hi)
    · exact lt_max_of_lt_right (h ▸ hj)
  have he := hext (cylinderEdge e x) hx.1 hx.2.1 (hx.2.2.ne (endpoints_distinct e)) hlarge
  change (pairForm A (cylinderEdge e x)).compContinuousLinearMap _ = _
  rw [he]
  exact MixedAngular.pull_angular K ((smooth_cylinderEdge e).differentiable (by simp) _) differentiableAt_fst
    (M.smooth_chord.differentiable (by simp) _)

theorem angularGraph_zero_two_outside {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)}
    {K : ThreeForm (ℝ × E)} {R : ℝ} (hext : AngularExterior p A K R) : ZeroAtTwoExteriorVertices A R :=
  positionedGraph_zero_two_outside (M := .ofFamily (fixedFamily p)) hext

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
