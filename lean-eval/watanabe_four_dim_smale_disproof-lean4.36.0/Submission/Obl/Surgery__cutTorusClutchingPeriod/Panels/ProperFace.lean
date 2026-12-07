import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderSector
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.ProperFace

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, ProperFace.lean. -/

/-!
# Vanishing of the graph form on every proper finite collision face

Two coinciding vertices have the same outgoing edge to any vertex outside
their cluster. The symmetry law takes care of the orientation chosen by
the six edge labels. This equality concerns tangential pullbacks and holds
even when some other vertices coincide at the same time.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderSector

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder Submission.Lib.DiskGraphForms
open Set
open scoped ContDiff

noncomputable section

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable (s : CylinderSector P)

export Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderSector (firstVertex lastVertex endpoints_distinct)
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderSector (pair point graph)

theorem connects {a b : Fin 4} (h : a ≠ b) :
    ∃ e : Fin 6, (firstVertex e = a ∧ lastVertex e = b) ∨ (firstVertex e = b ∧ lastVertex e = a) := by
  revert a b
  decide

theorem smoothAt_graph_of_regular {A : ThreeForm (ℝ × PolarChart)} (hA : PolarFormSmooth A) {x : P} (hx : s.valid x) :
    ContDiffAt ℝ ∞ (s.graph A) x := by
  unfold graph
  exact smoothAt_edge_product (fun e ↦ s.edge A (endpoints_distinct e)) (fun e ↦ s.smoothAt_edge_of_regular hA _ hx)

private theorem swap_pair_trace {A : ThreeForm (ℝ × PolarChart)} (hsym : PairFormSymmetric A) {i j : Fin 4} {g : Q → P} {x : Q}
    (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x)) (hne : s.point i (g x) ≠ s.point j (g x)) :
    pull (s.pair i j ∘ g) (pairForm A) x = pull (s.pair j i ∘ g) (pairForm A) x := by
  let f := s.pair i j ∘ g
  let swap (z : ℝ × PairChart) : ℝ × PairChart := (z.1,z.2.1,z.2.2.swap)
  have hs : DifferentiableAt ℝ swap (f x) := by dsimp [swap,Prod.swap]; fun_prop
  have hf : DifferentiableAt ℝ f x := ((s.smooth_pair i j).differentiable (by simp) _).comp x hg
  have he := hsym (f x) hx.1 hx.2.1 hne
  change (pairForm A (f x)).compContinuousLinearMap (fderiv ℝ f x) = _
  rw [← he]
  exact pull_comp_at _ hf hs

private theorem cross_edge_trace {A : ThreeForm (ℝ × PolarChart)} (hsym : PairFormSymmetric A) {g : Q → P} {x : Q}
    (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x)) {a b : Fin 4} (hsep : s.point a (g x) ≠ s.point b (g x))
    {e : Fin 6} (he : (firstVertex e = a ∧ lastVertex e = b) ∨ (firstVertex e = b ∧ lastVertex e = a)) :
    pull g (s.edge A (endpoints_distinct e)) x = pull (s.pair a b ∘ g) (pairForm A) x := by
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact s.edge_trace_separated _ _ hg hx hsep
  · exact (s.edge_trace_separated _ _ hg hx hsep.symm).trans (s.swap_pair_trace hsym hg hx hsep.symm)

/-- If a and b agree throughout a parametrized face and z stays separate
at the point in question, the restricted tetrahedron product vanishes. -/
theorem graph_trace_proper_of_symmetric {A : ThreeForm (ℝ × PolarChart)} (hsym : PairFormSymmetric A) {g : Q → P} {x : Q}
    (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x)) {a b z : Fin 4} (hab : a ≠ b)
    (heq : ∀ y, s.point a (g y) = s.point b (g y)) (hsep : s.point a (g x) ≠ s.point z (g x)) :
    (s.graph A (g x)).compContinuousLinearMap (fderiv ℝ g x) = 0 := by
  have ha : a ≠ z := fun e ↦ hsep (congrArg (fun k ↦ s.point k (g x)) e)
  have hsep' : s.point b (g x) ≠ s.point z (g x) := fun e ↦ hsep ((heq x).trans e)
  have hb : b ≠ z := fun e ↦ hsep' (congrArg (fun k ↦ s.point k (g x)) e)
  obtain ⟨e,he⟩ := connects ha
  obtain ⟨f,hf⟩ := connects hb
  have hne : e ≠ f := by
    rintro rfl
    rcases he with he|he <;> rcases hf with hf|hf <;> grind
  have hP : s.pair a z ∘ g = s.pair b z ∘ g := by funext y; simp [pair,heq]
  rw [graph,← edgeWedge_pullback]
  apply edgeWedge_zero_of_repeat hne
  change pull g (s.edge A (endpoints_distinct e)) x = pull g (s.edge A (endpoints_distinct f)) x
  rw [s.cross_edge_trace hsym hg hx hsep he,s.cross_edge_trace hsym hg hx hsep' hf,hP]

/-- Vanishing on an arbitrary radial coordinate face with the overall
scale positive. Additional simultaneous collapses are allowed. -/
theorem graph_trace_radial_of_symmetric {A : ThreeForm (ℝ × PolarChart)} (hsym : PairFormSymmetric A) {g : Q → P} {x : Q}
    (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x)) {k : Fin 3}
    (hface : ∀ y, s.ratios (g y) k = 0) (hsize : 0 < s.ratios (g x) 0) :
    (s.graph A (g x)).compContinuousLinearMap (fderiv ℝ g x) = 0 := by
  let a := s.order (s.ranks k).castSucc
  let b := s.order (s.ranks k).succ
  let z₁ := s.order (s.ranks 0).castSucc
  let z₂ := s.order (s.ranks 0).succ
  have hab : a ≠ b := s.order.injective.ne Fin.castSucc_lt_succ.ne
  have heq (y) : s.point a (g y) = s.point b (g y) := by
    simpa only [a,b,point,Equiv.symm_apply_apply] using
      Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.sector_face_pair s.projection s.ranks (s.center (g y)) (s.coords (g y)) (hface y)
  have hdiff : s.point z₁ (g x) ≠ s.point z₂ (g x) := by
    simpa only [z₁,z₂,point,Equiv.symm_apply_apply] using
      Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.sector_largest_gap_separates s.projection s.ranks (s.center (g x)) (s.coords (g x)) hsize
  by_cases h : s.point a (g x) = s.point z₁ (g x)
  · exact s.graph_trace_proper_of_symmetric hsym hg hx hab heq (fun e ↦ hdiff (h.symm.trans e))
  · exact s.graph_trace_proper_of_symmetric hsym hg hx hab heq h

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderSector
