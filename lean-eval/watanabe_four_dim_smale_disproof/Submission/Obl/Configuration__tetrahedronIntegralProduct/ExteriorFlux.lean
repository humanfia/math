import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.Exterior
import Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes

/-!
# Vanishing of the cylinder error with two exterior vertices

Five of the six edges are exterior. Their product has degree fifteen and
factors through the twelve relative coordinates of the transformed vertices.
Closedness of the full graph then makes the cutoff error vanish pointwise.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes

open Set
open scoped ContDiff
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.DiskAngular Submission.Lib.DiskGraphForms Submission.Lib.DiskGraphCalculus
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux

noncomputable section

variable {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {v : Propagator q}

private def exteriorPosition (H : SmoothFamily p q) (x : Coord 19) (j : Fin 4) : E :=
  cartVertices x j + x 1 • ((H.slice (x 0)).motion (x 2, cartVertices x j) - cartVertices x j)

private theorem smooth_exteriorPosition (H : SmoothFamily p q) (j : Fin 4) :
    ContDiff ℝ ∞ (fun x ↦ exteriorPosition H x j) := by
  have hmotion := H.smooth_motion.comp ((contDiff_apply ℝ (fun _ : Fin 19 ↦ ℝ) 0).prodMk
    ((contDiff_apply ℝ (fun _ : Fin 19 ↦ ℝ) 2).prodMk (smooth_cartVertex j)))
  exact (smooth_cartVertex j).add ((contDiff_apply ℝ (fun _ : Fin 19 ↦ ℝ) 1).smul (hmotion.sub (smooth_cartVertex j)))

private theorem smooth_exteriorDifference (H : SmoothFamily p q) :
    ContDiff ℝ ∞ (fun y : ℝ × PairChart ↦ exteriorDifference (H.slice y.1) y.2) := by
  have h (j : (ℝ × PairChart) → E) (hj : ContDiff ℝ ∞ j) : ContDiff ℝ ∞ (fun z : ℝ × PairChart ↦
      j z + z.2.1.1 • ((H.slice z.1).motion (z.2.1.2, j z) - j z)) := by
    have ht : ContDiff ℝ ∞ (fun z : ℝ × PairChart ↦ z.2.1.2) := by fun_prop
    have hs : ContDiff ℝ ∞ (fun z : ℝ × PairChart ↦ z.2.1.1) := by fun_prop
    exact hj.add (hs.smul ((H.smooth_motion.comp (contDiff_fst.prodMk (ht.prodMk hj))).sub hj))
  exact (h (fun z ↦ z.2.2.2) (by fun_prop)).sub (h (fun z ↦ z.2.2.1) (by fun_prop))

private theorem smooth_graphEdge (i : Fin 6) : ContDiff ℝ ∞ (graphEdge cartParam cartVertices i) :=
  smooth_cartParam.fst.prodMk (smooth_cartParam.snd.prodMk ((smooth_cartVertex _).prodMk (smooth_cartVertex _)))

private theorem exterior_edge {A : ThreeForm (ℝ × PolarChart)} {x : Coord 19} (e : Fin 6)
    (h : pairForm A (graphEdge cartParam cartVertices e x) =
      pull (fun y : ℝ × PairChart ↦ exteriorDifference (H.slice y.1) y.2) normalizedAngular
        (graphEdge cartParam cartVertices e x)) :
    pull (graphEdge cartParam cartVertices e) (pairForm A) x =
      internalEdgeForm leftVertex rightVertex (exteriorPosition H) x e := by
  let D (y : ℝ × PairChart) := exteriorDifference (H.slice y.1) y.2
  let F := graphEdge cartParam cartVertices e
  have he : D ∘ F = fun y ↦ exteriorPosition H y (rightVertex e) - exteriorPosition H y (leftVertex e) := rfl
  change (pairForm A (F x)).compContinuousLinearMap (fderiv ℝ F x) = _
  rw [h]
  delta internalEdgeForm
  rw [← he, fderiv_comp x ((smooth_exteriorDifference H).differentiable (by simp) _)
    ((smooth_graphEdge e).differentiable (by simp) _)]
  rfl

private theorem five_edges (i j : Fin 4) (hij : i ≠ j) : ∃ l : Fin 6, ∀ e ≠ l,
    leftVertex e = i ∨ leftVertex e = j ∨ rightVertex e = i ∨ rightVertex e = j := by
  decide +revert

private theorem numbered_zero_of_subfamily {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k d e t : ℕ} (slots : Fin k × Fin 3 ≃ Fin d) (f : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ)
    (ι : Fin e ↪ Fin k) (a b : Fin e → Fin (t + 1)) {w : P → Fin (t + 1) → E} {x : P}
    (hw : ∀ j, DifferentiableAt ℝ (w · j) x) (hd : t * 4 < e * 3)
    (he : f ∘ ι = internalEdgeForm a b w x) : numberedEdgeWedge slots f = 0 := by
  have hs : edgeWedge (f ∘ ι) = 0 := by
    rw [he]
    by_cases hsep : ∀ i, w x (a i) ≠ w x (b i)
    · exact internalEdgeWedge_zero a b hw hsep hd
    · push Not at hsep
      obtain ⟨i, hi⟩ := hsep
      change edgeWedgeMultilinear (internalEdgeForm a b w x) = 0
      apply edgeWedgeMultilinear.map_coord_zero i
      delta internalEdgeForm
      rw [hi, sub_self]
      ext v
      change (2 * Real.pi ^ 2)⁻¹ • (fourVolume.curryLeft (NormedSpace.normalize (0 : E))) _ = 0
      simp
  rw [numberedEdgeWedge, Sectors.edgeWedge_zero_of_subfamily f ι hs, map_zero]

private theorem graph_zero_of_five_exterior {A : ThreeForm (ℝ × PolarChart)} {x : Coord 19} (l : Fin 6)
    (h : ∀ e ≠ l, pairForm A (graphEdge cartParam cartVertices e x) =
      pull (fun y : ℝ × PairChart ↦ exteriorDifference (H.slice y.1) y.2) normalizedAngular
        (graphEdge cartParam cartVertices e x)) :
    cylinderGraphForm A (graphEdge cartParam cartVertices) x = 0 :=
  numbered_zero_of_subfamily (k := 6) (d := 18) (t := 3) finProdFinEquiv
    (fun e ↦ pull (graphEdge cartParam cartVertices e) (pairForm A) x) l.succAboveEmb
    (leftVertex ∘ l.succAboveEmb) (rightVertex ∘ l.succAboveEmb) (w := exteriorPosition H)
    (fun j ↦ (smooth_exteriorPosition H j).differentiable (by simp) x) (by decide)
    (funext fun i ↦ exterior_edge _ (h _ (Fin.succAbove_ne l i)))

private theorem extDeriv_zero_of_value_and_closed {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {x : P} {A : P → P [⋀^Fin n]→L[ℝ] ℝ} {f : P → ℝ}
    (hf : DifferentiableAt ℝ f x) (hd : DifferentiableAt ℝ A x) (hc : extDeriv A x = 0) (hg : A x = 0) :
    extDeriv (fun y ↦ f y • A y) x = 0 := by
  rw [extDeriv, fderiv_fun_smul hf hd, hg]
  have hz : (fderiv ℝ f x).smulRight (0 : P [⋀^Fin n]→L[ℝ] ℝ) = 0 := by ext; simp
  rw [hz, add_zero, ContinuousAlternatingMap.alternatizeUncurryFin_smul, ← extDeriv, hc, smul_zero]

private theorem weightedGraph_deriv_zero {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) (param : P → ℝ × Base) (w : P → Fin 4 → E) {x : P}
    (hf : DifferentiableAt ℝ (fun y ↦ weight m (w y)) x)
    (hd : DifferentiableAt ℝ (cylinderGraphForm A (graphEdge param w)) x)
    (hc : extDeriv (cylinderGraphForm A (graphEdge param w)) x = 0)
    (hg : cylinderGraphForm A (graphEdge param w) x = 0) (v : Fin 19 → P) :
    extDeriv (weightedGraph m A param w) x v = 0 := by
  rw [funext (weightedGraph_eq m A param w)]
  have he := extDeriv_zero_of_value_and_closed (n := 18) (x := x) hf hd hc hg
  exact congrArg (fun B : P [⋀^Fin 19]→L[ℝ] ℝ ↦ B v) he

theorem cutoffError_zero_of_graph_zero (η : Extension H u v) {x : Coord 19} (hx : x ∈ cylinderConfigurations)
    (hg : cylinderGraphForm η.form (graphEdge cartParam cartVertices) x = 0) (m : ℕ) :
    cutoffError m η.form x = 0 :=
  weightedGraph_deriv_zero m η.form cartParam cartVertices (x := x)
    ((smoothAt_weight m (v := cartVertices) (x := x) (fun j ↦ (smooth_cartVertex j).contDiffAt)).differentiableAt (by simp))
    (cartesianGraph_closed η hx).1 (cartesianGraph_closed η hx).2 hg coordinateFrame

/-- At least three vertices of every nonzero cutoff error lie inside the
exterior radius. The radius is uniform in the cutoff and in the homotopy. -/
theorem cutoffError_zero_two_outside (η : Extension H u v) :
    ∃ R > (1 : ℝ), ∀ x ∈ cylinderConfigurations, ∀ i j : Fin 4, i ≠ j →
      R < ‖cartVertices x i‖ → R < ‖cartVertices x j‖ → ∀ m, cutoffError m η.form x = 0 := by
  obtain ⟨R, hR, hfar⟩ := η.exterior
  refine ⟨R, hR, ?_⟩
  intro x hx i j hij hi hj
  obtain ⟨l, hl⟩ := five_edges i j hij
  apply cutoffError_zero_of_graph_zero η hx
  apply graph_zero_of_five_exterior (H := H) l
  intro e hel
  apply hfar _ hx.1 hx.2.1
  · apply hx.2.2.ne
    fin_cases e <;> decide
  · change R < max ‖cartVertices x (leftVertex e)‖ ‖cartVertices x (rightVertex e)‖
    rcases hl e hel with he | he | he | he
    · exact lt_max_of_lt_left (he ▸ hi)
    · exact lt_max_of_lt_left (he ▸ hj)
    · exact lt_max_of_lt_right (he ▸ hi)
    · exact lt_max_of_lt_right (he ▸ hj)

end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes
