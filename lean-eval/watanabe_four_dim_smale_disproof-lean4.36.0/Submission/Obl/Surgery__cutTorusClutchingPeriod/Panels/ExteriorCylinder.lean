import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutoffIntegrable
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.Exterior

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, ExteriorCylinder.lean. -/

/-!
# Support of the Cartesian cylinder graph

If two vertices are beyond the exterior radius, five edge forms come from
the angular form on three relative four-vectors. Their exterior product
vanishes, including after contraction with a cutoff derivative.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder Submission.Lib.DiskAngular
open Submission.Lib.DiskGraphForms Submission.Lib.DiskGraphCalculus
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open CylinderSector Set Function
open scoped ContDiff

noncomputable section

variable {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {v : Propagator q}

theorem cylinderGraph_zero_two_outside (w : Extension H u v) {R : ℝ} (hext : cylinderExterior w R)
    {x : Coord 19} (hx : x ∈ closedCylinder) {i j : Fin 4} (hne : i ≠ j)
    (hi : R < ‖cylinderVertex i x‖) (hj : R < ‖cylinderVertex j x‖) :
    cylinderGraphForm w.form cylinderEdge x = 0 := by
  let η (e : Fin 6) := pull (cylinderEdge e) (pairForm w.form) x
  let V (z : Coord 19) (k : Fin 4) := familyPosition H (z 0) (parameter (cylinderSpace z)) (cylinderVertex k z)
  have hV (k : Fin 4) : ContDiff ℝ ∞ (fun z ↦ V z k) := smooth_familyPosition H (contDiff_apply ℝ _ 0)
    (contDiff_parameter.comp smooth_cylinderSpace) (smooth_cylinderVertex k)
  obtain ⟨l,hl⟩ := cover_five_edges hne
  change ∀ e ≠ l, firstVertex e = i ∨ firstVertex e = j ∨ lastVertex e = i ∨ lastVertex e = j at hl
  have heq (e : Fin 6) (hel : e ≠ l) : η e = internalEdgeForm firstVertex lastVertex V x e := by
    have hlrg : R < max ‖cylinderVertex (firstVertex e) x‖ ‖cylinderVertex (lastVertex e) x‖ := by
      rcases hl e hel with h|h|h|h
      · exact lt_max_of_lt_left (h ▸ hi)
      · exact lt_max_of_lt_left (h ▸ hj)
      · exact lt_max_of_lt_right (h ▸ hi)
      · exact lt_max_of_lt_right (h ▸ hj)
    have he := hext (cylinderEdge e x) hx.1 hx.2.1 (hx.2.2.ne (endpoints_distinct e)) hlrg
    change (pairForm w.form (cylinderEdge e x)).compContinuousLinearMap _ = _
    rw [he]
    exact pull_comp_at normalizedAngular ((smooth_cylinderEdge e).differentiable (by simp) _)
      ((smooth_familyDifference H).differentiable (by simp) _)
  exact numbered_five_angular_zero η l firstVertex lastVertex V x
    (fun k ↦ (hV k).differentiable (by simp) _) heq

theorem cutoffError_zero_two_outside (w : Extension H u v) {R : ℝ} (hext : cylinderExterior w R)
    {χ : ℕ → Coord 19 → ℝ} (hχ : CylinderCutoffSpec χ) (m : ℕ) {x : Coord 19} (hx : x ∈ openCylinder)
    {i j : Fin 4} (hne : i ≠ j) (hi : R < ‖cylinderVertex i x‖) (hj : R < ‖cylinderVertex j x‖) :
    cutoffErrorDensity (n := 18) (cylinderGraphForm w.form cylinderEdge) χ m x = 0 := by
  have hc := openCylinder_subset hx
  have hA := closed_cylinderGraph w hc
  exact cutoffErrorDensity_zero (n := 18) (A := cylinderGraphForm w.form cylinderEdge)
    (hχ.differentiable m x hx) hA.1 hA.2 (cylinderGraph_zero_two_outside w hext hc hne hi hj)

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
