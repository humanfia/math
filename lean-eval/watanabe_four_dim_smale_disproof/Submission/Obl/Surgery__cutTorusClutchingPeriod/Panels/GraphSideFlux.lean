import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularGraph

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, GraphSideFlux.lean. -/

/-! # The four physical side coefficients in the ordered-gap Stokes formula -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.GraphSideFlux

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.CubicalGraphStokes
open Submission.Lib.OrderedGapStokes (graph total ZeroSides)
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open scoped ContDiff

noncomputable section

def component {n : ℕ} (i : Fin n) : Coord n →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

def freeze {n : ℕ} (i : Fin n) (a : ℝ) (x : Coord n) (j : Fin n) : ℝ := if j = i then a else x j

def tangent {n : ℕ} (i : Fin n) : Coord n →L[ℝ] Coord n := ContinuousLinearMap.pi fun j ↦ if j = i then 0 else component j

theorem derivative_freeze {n : ℕ} (i : Fin n) (a : ℝ) (x : Coord n) : HasFDerivAt (freeze i a) (tangent i) x := by
  apply hasFDerivAt_pi.mpr
  intro j
  by_cases h : j = i
  · simpa only [freeze,ite_eq_left h] using hasFDerivAt_const a x
  · simp only [freeze,ite_eq_right h]
    exact (component j).hasFDerivAt

theorem freeze_self {n : ℕ} (i : Fin n) (a : ℝ) {x : Coord n} (h : x i = a) : freeze i a x = x := by
  funext j
  by_cases hj : j = i <;> simp [freeze,hj,h]

theorem tangent_frame {n : ℕ} {i j : Fin n} (h : j ≠ i) : tangent i (coordinateFrame j) = coordinateFrame j := by
  funext l
  by_cases hl : l = i
  · subst l
    simp [tangent,coordinateFrame,h.symm]
  · simp [tangent,hl,component]

theorem normal_zero {n : ℕ} (A : Prism.Form (Coord (n+1)) n) (i : Fin (n+1)) (a : ℝ) {x : Coord (n+1)}
    (hx : x i = a) (hf : Prism.pull (freeze i a) A x = 0) : GraphCutoffFlux.normalCoefficients A i x = 0 := by
  have he := congrArg (fun w : Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ ↦ w (i.removeNth coordinateFrame)) hf
  change A (freeze i a x) (fun j ↦ fderiv ℝ (freeze i a) x (coordinateFrame (i.succAbove j))) = 0 at he
  rw [freeze_self i a hx,(derivative_freeze i a x).fderiv] at he
  simp only [tangent_frame (Fin.succAbove_ne i _)] at he
  exact (congrArg ((-1:ℝ)^i.val * ·) he).trans (mul_zero _)

def axis : Fin 4 → Fin 19 := ![1,1,2,2]
def remaining : Fin 4 → Fin 19 := ![2,2,1,1]
def endpoint : Fin 4 → ℝ := ![0,1,0,1]

def face (i : Fin 4) : Coord 19 → Coord 19 := freeze (axis i) (endpoint i)

theorem parameter_face (i : Fin 4) (y : Coord 19) :
    parameter (total (face i y)) = ExteriorModel.sideCurve i (face i y (remaining i)) := by
  fin_cases i <;> simp [face,axis,remaining,endpoint,freeze,parameter,total,ExteriorModel.sideCurve]

theorem remaining_mem (i : Fin 4) (x : Coord 19) (hq : parameter (total x) ∈ square) :
    x (remaining i) ∈ Icc (0:ℝ) 1 := by
  fin_cases i <;> first | exact hq.2 | exact hq.1

def firstV : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def lastV : Fin 6 → Fin 4 := ![1,2,3,2,3,3]
theorem endpoints_ne (e : Fin 6) : firstV e ≠ lastV e := by fin_cases e <;> decide

def pair (e : Fin 6) (x : Coord 19) := (x 0,edgeProjection e (total x))

theorem smooth_total : ContDiff ℝ ∞ total := by unfold total; fun_prop
theorem smooth_vertex (j : Fin 4) : ContDiff ℝ ∞ (fun z : Total ↦ vertex z j) := by unfold vertex; fun_prop
theorem smooth_pair (e : Fin 6) : ContDiff ℝ ∞ (pair e) := by
  unfold pair
  have h : ContDiff ℝ ∞ (edgeProjection e) := by unfold edgeProjection parameter vertex; fun_prop
  exact (component 0).contDiff.prodMk (h.comp smooth_total)

theorem face_pairs (i : Fin 4) : (fun e ↦ pair e ∘ face i) = fun e y ↦
    (face i y 0,ExteriorModel.sideCurve i (face i y (remaining i)),vertex (total (face i y)) (firstV e),
      vertex (total (face i y)) (lastV e)) := by
  funext e y
  change (_,parameter (total (face i y)),_,_) = _
  rw [parameter_face]
  rfl

theorem flux_of_local {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}
    (h : LocalAngularTraces p A K) (i : Fin 4) {x : Coord 19} (ht : x 0 ∈ Icc 0 1)
    (hc : total x ∈ configurations) (hi : x (axis i) = endpoint i) : GraphCutoffFlux.normalCoefficients (graph A) (axis i) x = 0 := by
  apply normal_zero (graph A) (axis i) (endpoint i) hi
  have hf : DifferentiableAt ℝ (face i) x := (derivative_freeze (axis i) (endpoint i) x).differentiableAt
  have hx : face i x = x := freeze_self _ _ hi
  change Prism.pull (face i) (cylinderGraphForm A pair) x = 0
  rw [AngularGraph.pull_graph A hf (fun e ↦ (smooth_pair e).differentiable (by simp) _),face_pairs]
  apply AngularGraph.side_zero_of_local h i firstV lastV (r := fun y ↦ face i y 0) (t := fun y ↦ face i y (remaining i))
    (v := fun y j ↦ vertex (total (face i y)) j)
    ((component 0).differentiableAt.comp x hf) ((component (remaining i)).differentiableAt.comp x hf)
    (fun j ↦ ((smooth_vertex j).comp smooth_total).differentiable (by simp) _ |>.comp x hf)
  · simpa only [hx] using ht
  · simpa only [hx] using remaining_mem i x hc.1
  · intro e
    rw [hx]
    exact hc.2.ne (endpoints_ne e)

theorem zeroSides_of_local {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}
    (h : LocalAngularTraces p A K) : ZeroSides (graph A) := by
  rintro x ht hc i (rfl|rfl) (hi|hi)
  · exact flux_of_local h 0 ht hc hi
  · exact flux_of_local h 1 ht hc hi
  · exact flux_of_local h 2 ht hc hi
  · exact flux_of_local h 3 ht hc hi

theorem flux {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}
    (h : AngularPairBoundary.Traces p A K) (i : Fin 4) {x : Coord 19} (ht : x 0 ∈ Icc 0 1)
    (hc : total x ∈ configurations) (hi : x (axis i) = endpoint i) : GraphCutoffFlux.normalCoefficients (graph A) (axis i) x = 0 :=
  flux_of_local (LocalAngularTraces.ofTraces h) i ht hc hi

theorem zeroSides {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}
    (h : AngularPairBoundary.Traces p A K) : ZeroSides (graph A) :=
  zeroSides_of_local (LocalAngularTraces.ofTraces h)

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.GraphSideFlux
