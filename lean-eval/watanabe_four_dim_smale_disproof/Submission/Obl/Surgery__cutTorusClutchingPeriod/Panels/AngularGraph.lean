import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularRank
import Submission.Lib.OrderedGapStokes
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.LocalAngularData

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, AngularGraph.lean. -/

/-! # Angular graph restrictions to a side of the clutching square -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularGraph

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.DiskGraphForms
open Submission.Lib.CubicalGraphStokes Submission.Lib.DiskGraphCalculus
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open scoped ContDiff

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}

theorem numbered_pullback {e n : ℕ} (ν : Fin e × Fin 3 ≃ Fin n) (η : Fin e → Y [⋀^Fin 3]→L[ℝ] ℝ) (L : X →L[ℝ] Y) :
    numberedEdgeWedge ν (fun i ↦ (η i).compContinuousLinearMap L) = (numberedEdgeWedge ν η).compContinuousLinearMap L := by
  ext v
  change edgeWedge (fun i ↦ (η i).compContinuousLinearMap L) (v ∘ ν) = edgeWedge η (fun k ↦ L (v (ν k)))
  rw [edgeWedge_pullback]
  rfl

theorem pull_graph {f : X → Y} {j : Fin 6 → Y → ℝ × PairChart} (A : ThreeForm (ℝ × PolarChart)) {x : X}
    (hf : DifferentiableAt ℝ f x) (hj : ∀ e, DifferentiableAt ℝ (j e) (f x)) :
    Prism.pull f (cylinderGraphForm A j) x = cylinderGraphForm A (fun e ↦ j e ∘ f) x := by
  change (numberedEdgeWedge _ _).compContinuousLinearMap _ = numberedEdgeWedge _ _
  rw [← numbered_pullback]
  apply congrArg (numberedEdgeWedge _)
  funext e
  exact Prism.pull_comp (ClutchingCylinder.pairForm A) hf (hj e)

theorem side_trace (h : AngularPairBoundary.Traces p A K) (i : Fin 4) :
    AngularPairBoundary.Side A K (ExteriorModel.sideCurve i) (ExteriorModel.sideMotion p i) := by
  fin_cases i
  · exact h.bottom
  · exact h.top
  · exact h.left
  · exact h.right

theorem smooth_side_motion (p : SmoothLoop) (i : Fin 4) : ContDiff ℝ ∞ (ExteriorModel.sideMotion p i) := by
  unfold ExteriorModel.sideMotion
  split
  · exact p.smooth_motion
  · exact contDiff_snd

def moved (p : SmoothLoop) (i : Fin 4) (t : X → ℝ) (v : X → Fin 4 → E) (y : X) (j : Fin 4) :=
  ExteriorModel.sideMotion p i (t y,v y j)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem different_moved (p : SmoothLoop) (i : Fin 4) {t : X → ℝ} {v : X → Fin 4 → E} {x : X}
    {u w : Fin 4} (ht : t x ∈ Icc 0 1) (hs : v x u ≠ v x w) : moved p i t v x u ≠ moved p i t v x w := by
  have h := RayExtension.ne_seam p i (z := (t x,v x u,v x w)) ht hs
  rw [RayExtension.seam,ExteriorModel.exterior_side] at h
  exact Ne.symm (sub_ne_zero.mp h)

theorem side_edge_of_local (h : LocalAngularTraces p A K) (i : Fin 4) (u w : Fin 4)
    {r t : X → ℝ} {v : X → Fin 4 → E} {x : X} (hr : DifferentiableAt ℝ r x) (ht : DifferentiableAt ℝ t x)
    (hv : ∀ j, DifferentiableAt ℝ (fun y ↦ v y j) x) (hr' : r x ∈ Icc 0 1) (ht' : t x ∈ Icc 0 1)
    (hs : v x u ≠ v x w) :
    pull (fun y ↦ (r y,ExteriorModel.sideCurve i (t y),v y u,v y w)) (ClutchingCylinder.pairForm A) x =
      AngularPairBoundary.angular K r (fun y ↦ moved p i t v y w-moved p i t v y u) x := by
  let f (y : X) := (r y,t y,v y u,v y w)
  let j := CylinderExchange.sideMap i
  have hf : DifferentiableAt ℝ f x := hr.prodMk (ht.prodMk ((hv _).prodMk (hv _)))
  have hface := h.side i (f x) hr' ht' hs
  have h₁ : Prism.pull j (ClutchingCylinder.pairForm A) (f x) =
      AngularPairBoundary.angular K Prod.fst (RayExtension.seam p i ∘ Prod.snd) (f x) := by
    unfold RayExtension.seam
    rw [ExteriorModel.exterior_side]
    exact hface
  have hd := (RayExtension.smooth_seam p i).differentiable (by simp) (f x).2
  have h₂ := AngularRank.pull_angular K (f := f) (t := Prod.fst) (v := RayExtension.seam p i ∘ Prod.snd)
    hf differentiableAt_fst (hd.comp _ differentiableAt_snd) (RayExtension.ne_seam p i ht' hs)
  have hv' : (RayExtension.seam p i ∘ Prod.snd) ∘ f = (fun y ↦ moved p i t v y w-moved p i t v y u) := by
    unfold RayExtension.seam
    rw [ExteriorModel.exterior_side]
    rfl
  rw [hv'] at h₂
  exact (Prism.pull_comp (f := f) (g := j) _ hf ((CylinderExchange.smooth_sideMap i).differentiable (by simp) _)).symm.trans
    ((RayForms.pull_value f h₁).trans h₂)

theorem numbered_zero {k n : ℕ} (num : Fin k × Fin 3 ≃ Fin n) {η θ : Fin k → X [⋀^Fin 3]→L[ℝ] ℝ}
    (he : ∀ i, η i = θ i) (h : edgeWedge θ = 0) : numberedEdgeWedge num η = 0 :=
  (congrArg (numberedEdgeWedge num) (funext he)).trans
    ((congrArg (reindexSlots num) h).trans ((reindexSlots num).map_zero))

theorem side_zero_of_local (h : LocalAngularTraces p A K) (i : Fin 4) (a b : Fin 6 → Fin 4)
    {r t : X → ℝ} {v : X → Fin 4 → E} {x : X} (hr : DifferentiableAt ℝ r x) (ht : DifferentiableAt ℝ t x)
    (hv : ∀ j, DifferentiableAt ℝ (fun y ↦ v y j) x) (hr' : r x ∈ Icc 0 1) (ht' : t x ∈ Icc 0 1)
    (hsep : ∀ e, v x (a e) ≠ v x (b e)) :
    cylinderGraphForm A (fun e y ↦ (r y,ExteriorModel.sideCurve i (t y),v y (a e),v y (b e))) x = 0 := by
  have hm (j : Fin 4) : DifferentiableAt ℝ (fun y ↦ moved p i t v y j) x :=
    ((smooth_side_motion p i).differentiable (by simp) _).comp x (ht.prodMk (hv j))
  exact numbered_zero finProdFinEquiv (θ := AngularRank.edgeForms K r (moved p i t v) a b x)
    (fun e ↦ side_edge_of_local h i (a e) (b e) hr ht hv hr' ht' (hsep e))
    (AngularRank.wedge_zero K a b hr hm (fun e ↦ different_moved p i ht' (hsep e)) (by decide))

theorem side_edge (h : AngularPairBoundary.Traces p A K) (i : Fin 4) (u w : Fin 4)
    {r t : X → ℝ} {v : X → Fin 4 → E} {x : X} (hr : DifferentiableAt ℝ r x) (ht : DifferentiableAt ℝ t x)
    (hv : ∀ j, DifferentiableAt ℝ (fun y ↦ v y j) x) (hr' : r x ∈ Icc 0 1) (ht' : t x ∈ Icc 0 1)
    (hs : v x u ≠ v x w) :
    pull (fun y ↦ (r y,ExteriorModel.sideCurve i (t y),v y u,v y w)) (ClutchingCylinder.pairForm A) x =
      AngularPairBoundary.angular K r (fun y ↦ moved p i t v y w-moved p i t v y u) x :=
  side_edge_of_local (LocalAngularTraces.ofTraces h) i u w hr ht hv hr' ht' hs

theorem side_zero (h : AngularPairBoundary.Traces p A K) (i : Fin 4) (a b : Fin 6 → Fin 4)
    {r t : X → ℝ} {v : X → Fin 4 → E} {x : X} (hr : DifferentiableAt ℝ r x) (ht : DifferentiableAt ℝ t x)
    (hv : ∀ j, DifferentiableAt ℝ (fun y ↦ v y j) x) (hr' : r x ∈ Icc 0 1) (ht' : t x ∈ Icc 0 1)
    (hsep : ∀ e, v x (a e) ≠ v x (b e)) :
    cylinderGraphForm A (fun e y ↦ (r y,ExteriorModel.sideCurve i (t y),v y (a e),v y (b e))) x = 0 :=
  side_zero_of_local (LocalAngularTraces.ofTraces h) i a b hr ht hv hr' ht' hsep

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularGraph
