import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.EscapeEdges
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.ClosedFace

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, EscapeFace.lean. -/

/-!
# The two vanishing traces on a one-point end

At infinity all three incident edge traces agree. At a collision between
two finite vertices their two edges to the escaping vertex agree. These
identities also cover corners where both phenomena occur.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderSector

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder Submission.Lib.DiskAngular
open Submission.Lib.DiskGraphForms Submission.Lib.DiskGraphCalculus
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open Set Filter Topology
open scoped ContDiff

noncomputable section

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable (s : CylinderSector P) {a f : Fin 4} (af : a ≠ f)
variable {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {v : Propagator q}

def radialIndices {i j : Fin 4} (h : i ≠ j) : Finset (Fin 3) :=
  scaleIndices s.ranks (chordGap s.ranks (s.order.symm.injective.ne h))

theorem scale_product {i j : Fin 4} (h : i ≠ j) (x : P) : s.scale h x = ∏ k ∈ s.radialIndices h, s.ratios x k :=
  sectorScale_product _ _ _

theorem scale_on_radial_face {i j : Fin 4} (h : i ≠ j) {k : Fin 3}
    (hk : k ∈ s.radialIndices h) {x : P} (hz : s.ratios x k = 0) : s.scale h x = 0 := by
  rw [s.scale_product]
  exact Finset.prod_eq_zero hk hz

def escapeGraph (H : SmoothFamily p q) (A : ThreeForm (ℝ × PolarChart)) (x : P) :
    P [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ := edgeWedge (fun e ↦ s.escapeEdge af H A (endpoints_distinct e) x)

theorem smoothAt_escapeGraph (w : Extension H u v) {R : ℝ} {x : P} (hx : s.valid x) (hg : s.escapeGood af H R x) :
    ContDiffAt ℝ ∞ (s.escapeGraph af H w.form) x :=
  smoothAt_edge_product (fun e ↦ s.escapeEdge af H w.form (endpoints_distinct e)) (fun e ↦ s.smoothAt_escapeEdge af w hx hg (endpoints_distinct e))

theorem longEdge_of_incident (A : ThreeForm (ℝ × PolarChart)) {i : Fin 4} (hi : i ≠ f) {e : Fin 6}
    (he : (firstVertex e = i ∧ lastVertex e = f) ∨ (firstVertex e = f ∧ lastVertex e = i)) :
    s.escapeEdge af H A (endpoints_distinct e) = s.longEdge af H i := by
  rcases he with ⟨hi',hf'⟩ | ⟨hf',hi'⟩ <;> simp [escapeEdge,hi',hf',hi]

theorem escape_trace_of_long_eq (A : ThreeForm (ℝ × PolarChart)) {g : Q → P} {x : Q} {i j : Fin 4}
    (hi : i ≠ f) (hj : j ≠ f) (hij : i ≠ j) (he : pull g (s.longEdge af H i) x = pull g (s.longEdge af H j) x) :
    (s.escapeGraph af H A (g x)).compContinuousLinearMap (fderiv ℝ g x) = 0 := by
  obtain ⟨e,he₁⟩ := connects hi
  obtain ⟨e',he₂⟩ := connects hj
  have hne : e ≠ e' := by
    rintro rfl
    rcases he₁ with h|h <;> rcases he₂ with h'|h' <;> grind
  rw [escapeGraph,← edgeWedge_pullback]
  apply edgeWedge_zero_of_repeat hne
  change pull g (s.escapeEdge af H A (endpoints_distinct e)) x = pull g (s.escapeEdge af H A (endpoints_distinct e')) x
  rwa [s.longEdge_of_incident af A hi he₁,s.longEdge_of_incident af A hj he₂]

/-- The graph trace vanishes on every parametrization of the infinity
face, including its intersections with finite collision faces. -/
theorem escape_trace_infinity (A : ThreeForm (ℝ × PolarChart)) {g : Q → P} {x : Q}
    (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x)) (hzero : ∀ y, s.scale af (g y) = 0) :
    (s.escapeGraph af H A (g x)).compContinuousLinearMap (fderiv ℝ g x) = 0 := by
  let i := f.succAbove (0 : Fin 3)
  let j := f.succAbove (1 : Fin 3)
  have ht (k : Fin 4) : pull g (s.longEdge af H k) x = pull (s.escapeDirection af ∘ g) normalizedAngular x :=
    infinityEdge_trace ((s.smooth_scale af).differentiable (by simp) _)
      ((s.smoothAt_escapeDirection af hx).differentiableAt (by simp))
      ((s.smooth_movedPoint H k).differentiable (by simp) _) hg hzero
  exact s.escape_trace_of_long_eq af A (Fin.succAbove_ne f _) (Fin.succAbove_ne f _)
    (f.succAbove_right_injective.ne (show (0 : Fin 3) ≠ 1 by decide)) ((ht i).trans (ht j).symm)

/-- Two coincident finite endpoints give the same long edge under
tangential pullback, even when other pairs also collide. -/
theorem escape_trace_collision (A : ThreeForm (ℝ × PolarChart)) {g : Q → P} {x : Q}
    (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x)) {i j : Fin 4} (hi : i ≠ f) (hj : j ≠ f) (hij : i ≠ j)
    (hcoll : ∀ y, s.point i (g y) = s.point j (g y)) :
    (s.escapeGraph af H A (g x)).compContinuousLinearMap (fderiv ℝ g x) = 0 := by
  let d (k : Fin 4) (y : P) := s.escapeDirection af y - s.scale af y • s.movedPoint H k y
  have hd (k : Fin 4) : DifferentiableAt ℝ (d k) (g x) :=
    ((s.smoothAt_escapeDirection af hx).differentiableAt (by simp)).sub
      (((s.smooth_scale af).differentiable (by simp) _).smul ((s.smooth_movedPoint H k).differentiable (by simp) _))
  have he : d i ∘ g = d j ∘ g := by funext y; simp only [Function.comp_apply,d,movedPoint,hcoll]
  apply s.escape_trace_of_long_eq af A hi hj hij
  change pull g (pull (d i) normalizedAngular) x = pull g (pull (d j) normalizedAngular) x
  rw [pull_comp_at _ hg (hd i),pull_comp_at _ hg (hd j),he]

section Coordinates

variable (s : CylinderSector (Coord 19))

def numberedEscapeGraph (H : SmoothFamily p q) (A : ThreeForm (ℝ × PolarChart)) (x : Coord 19) :
    Coord 19 [⋀^Fin 18]→L[ℝ] ℝ := reindexSlots finProdFinEquiv (s.escapeGraph af H A x)

theorem smoothAt_numberedEscapeGraph (w : Extension H u v) {R : ℝ} {x : Coord 19}
    (hx : s.valid x) (hg : s.escapeGood af H R x) : ContDiffAt ℝ ∞ (s.numberedEscapeGraph af H w.form) x :=
  (reindexSlots (P := Coord 19) (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)).contDiff.contDiffAt.comp x (s.smoothAt_escapeGraph af w hx hg)

theorem escape_normalCoefficient_zero (A : ThreeForm (ℝ × PolarChart)) (slots : Fin 3 ↪ Fin 19)
    (hr : ∀ x l, s.ratios x l = x (slots l)) {k : Fin 3} {x : Coord 19}
    (hx : s.valid x) (hz : x (slots k) = 0) (hk : k ∈ s.radialIndices af ∨
      ∃ (i j : Fin 4) (h : i ≠ j), i ≠ f ∧ j ≠ f ∧ k ∈ s.radialIndices h) :
    normalCoefficients (s.numberedEscapeGraph af H A) (slots k) x = 0 := by
  let L := eraseCoordinate (slots k)
  have hL : L x = x := eraseCoordinate_eq_self _ hz
  have hx' : s.valid (L x) := by rwa [hL]
  have hzero (y) : s.ratios (L y) k = 0 := by simp [hr,L,eraseCoordinate_apply]
  have ht : (s.escapeGraph af H A (L x)).compContinuousLinearMap (fderiv ℝ L x) = 0 := by
    rcases hk with hf | ⟨i,j,h,hi,hj,hk⟩
    · exact s.escape_trace_infinity af A L.differentiableAt hx' (fun y ↦ s.scale_on_radial_face af hf (hzero y))
    · apply s.escape_trace_collision af A L.differentiableAt hx' hi hj h
      intro y
      have he := s.chord h (L y)
      rw [s.scale_on_radial_face h hk (hzero y),zero_smul,sub_eq_zero] at he
      exact he.symm
  rw [hL,L.fderiv] at ht
  unfold normalCoefficients numberedEscapeGraph
  rw [tangential_coefficient_zero _ _ ht,mul_zero]

end Coordinates

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderSector
