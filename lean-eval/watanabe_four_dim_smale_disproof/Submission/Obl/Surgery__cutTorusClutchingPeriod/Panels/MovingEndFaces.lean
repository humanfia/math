import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.MovingEndEdges
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.EscapeFlux

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, MovingEndFaces.lean. -/

/-!
# Vanishing mixed angular flux at the one-vertex end

At infinity all incident edges restrict to the same angular form with its
time component. A collapse between finite vertices identifies the two
corresponding long edges. These equalities hold throughout each face.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderSector

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder Submission.Lib.AngularPairBoundary
open Submission.Lib.DiskGraphForms Submission.Lib.DiskGraphCalculus
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux Submission.Lib.SectorCutoffIntegration
open Set Function Filter Topology
open scoped ContDiff

noncomputable section

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable (s : CylinderSector P) {a f : Fin 4} (af : a ≠ f)
variable {V : ExteriorPosition} {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}

def positionedEndGraph (V : ExteriorPosition) (A : ThreeForm (ℝ × PolarChart)) (K : ThreeForm (ℝ × E)) (x : P) :
    P [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ := edgeWedge (fun e ↦ s.positionedEndEdge af V A K (endpoints_distinct e) x)

theorem smoothAt_positionedEndGraph (hA : LocalAngularTraces p A K) {R : ℝ} (hV : s.separatedOnEnd af V p R) {x : P} (hx : s.valid x)
    (hg : s.escapeGood af (fixedFamily p) R x) : ContDiffAt ℝ ∞ (s.positionedEndGraph af V A K) x :=
  smoothAt_edge_product (fun e ↦ s.positionedEndEdge af V A K (endpoints_distinct e))
    (fun e ↦ s.smoothAt_positionedEndEdge af hA hV hx hg (endpoints_distinct e))

private theorem incident_positionedEndEdge {i : Fin 4} (hi : i ≠ f) {e : Fin 6}
    (he : (firstVertex e = i ∧ lastVertex e = f) ∨ (firstVertex e = f ∧ lastVertex e = i)) :
    s.positionedEndEdge af V A K (endpoints_distinct e) = s.positionedLongEdge af V K i := by
  rcases he with ⟨hi',hf'⟩ | ⟨hf',hi'⟩ <;> simp [positionedEndEdge,hi',hf',hi]

theorem positionedEnd_trace_of_residual_eq {g : Q → P} {x : Q} (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x))
    {i j : Fin 4} (hi : i ≠ f) (hj : j ≠ f) (hij : i ≠ j) (he : s.positionedResidual af V i ∘ g = s.positionedResidual af V j ∘ g) :
    (s.positionedEndGraph af V A K (g x)).compContinuousLinearMap (fderiv ℝ g x) = 0 := by
  obtain ⟨e,he₁⟩ := connects hi
  obtain ⟨e',he₂⟩ := connects hj
  have hne : e ≠ e' := by
    rintro rfl
    rcases he₁ with h|h <;> rcases he₂ with h'|h' <;> grind
  rw [positionedEndGraph,← edgeWedge_pullback]
  apply edgeWedge_zero_of_repeat hne
  change pull g (s.positionedEndEdge af V A K (endpoints_distinct e)) x = pull g (s.positionedEndEdge af V A K (endpoints_distinct e')) x
  rw [s.incident_positionedEndEdge af hi he₁,s.incident_positionedEndEdge af hj he₂]
  have hlong (k : Fin 4) : pull g (s.positionedLongEdge af V K k) x = angular K (s.time ∘ g) (s.positionedResidual af V k ∘ g) x :=
    MixedAngular.pull_angular K hg (s.smooth_time.differentiable (by simp) _) ((s.smoothAt_positionedResidual af V k hx).differentiableAt (by simp))
  rw [hlong i,hlong j,he]

section Coordinates

variable (s : CylinderSector (Coord 19))

def numberedPositionedEnd (V : ExteriorPosition) (A : ThreeForm (ℝ × PolarChart)) (K : ThreeForm (ℝ × E)) (x : Coord 19) :
    Coord 19 [⋀^Fin 18]→L[ℝ] ℝ := reindexSlots finProdFinEquiv (s.positionedEndGraph af V A K x)

theorem smoothAt_numberedPositionedEnd (hA : LocalAngularTraces p A K) {R : ℝ} (hV : s.separatedOnEnd af V p R) {x : Coord 19} (hx : s.valid x)
    (hg : s.escapeGood af (fixedFamily p) R x) : ContDiffAt ℝ ∞ (s.numberedPositionedEnd af V A K) x :=
  (reindexSlots (P := Coord 19) (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)).contDiff.contDiffAt.comp x
    (s.smoothAt_positionedEndGraph af hA hV hx hg)

theorem positionedEnd_normalCoefficient_zero (slots : Fin 3 ↪ Fin 19) (hr : ∀ x l, s.ratios x l = x (slots l)) {k : Fin 3} {x : Coord 19}
    (hx : s.valid x) (hz : x (slots k) = 0) (hk : k ∈ s.radialIndices af ∨
      ∃ (i j : Fin 4) (h : i ≠ j), i ≠ f ∧ j ≠ f ∧ k ∈ s.radialIndices h) :
    normalCoefficients (s.numberedPositionedEnd af V A K) (slots k) x = 0 := by
  let L := eraseCoordinate (slots k)
  have hL : L x = x := eraseCoordinate_eq_self _ hz
  have hx' : s.valid (L x) := by rwa [hL]
  have hface (y) : s.ratios (L y) k = 0 := by simp [hr,L,eraseCoordinate_apply]
  have ht : (s.positionedEndGraph af V A K (L x)).compContinuousLinearMap (fderiv ℝ L x) = 0 := by
    rcases hk with hf | ⟨i,j,h,hi,hj,hk⟩
    · apply s.positionedEnd_trace_of_residual_eq af L.differentiableAt hx' (Fin.succAbove_ne f (0 : Fin 3))
        (Fin.succAbove_ne f (1 : Fin 3)) (f.succAbove_right_injective.ne (by decide : (0 : Fin 3) ≠ 1))
      funext y
      simp only [Function.comp_apply,positionedResidual,s.scale_on_radial_face af hf (hface y),zero_smul,sub_zero]
    · apply s.positionedEnd_trace_of_residual_eq af L.differentiableAt hx' hi hj h
      funext y
      have he := s.chord h (L y)
      rw [s.scale_on_radial_face h hk (hface y),zero_smul,sub_eq_zero] at he
      simp only [Function.comp_apply,positionedResidual,positioned,he]
  rw [hL,L.fderiv] at ht
  unfold normalCoefficients numberedPositionedEnd
  rw [tangential_coefficient_zero _ _ ht,mul_zero]

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderSector (reindexed_pull_of_eq cylinderPull_edges)

private theorem numberedPositionedEnd_edges (x : Coord 19) :
    s.numberedPositionedEnd af V A K x = numberedEdgeWedge (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)
      (fun e ↦ s.positionedEndEdge af V A K (endpoints_distinct e) x) :=
  congrArg (reindexSlots (P := Coord 19) (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18))
    (show s.positionedEndGraph af V A K x =
      edgeWedge (fun e ↦ s.positionedEndEdge af V A K (endpoints_distinct e) x) from rfl)

theorem numberedPositionedEnd_eq_pull (hA : LocalAngularTraces p A K) {R : ℝ} (hR : 1 < R) (hext : V.Exterior A K R)
    {x : Coord 19} (hx : s.valid x) (hg : s.escapeGood af (fixedFamily p) R x) (hp : ∀ l, 0 < s.ratios x l)
    (hb : ∀ᶠ y in 𝓝 x, s.base y ∈ square) :
    s.numberedPositionedEnd af V A K x = pullForm (s.openedChart af) (cylinderGraphForm A cylinderEdge) x := by
  let F (e : Fin 6) := pull (cylinderEdge e) (pairForm A) (s.openedChart af x)
  have hΦ := (s.smoothAt_openedChart af hx (sectorScale_pos _ hp _)).differentiableAt (by simp)
  have he (e) : s.positionedEndEdge af V A K (endpoints_distinct e) x = (F e).compContinuousLinearMap (fderiv ℝ (s.openedChart af) x) := by
    rw [s.positionedEndEdge_eq_pair af hA hR hext hx hg hp hb,← s.openedPair_chart af e]
    exact (pull_comp_at (pairForm A) hΦ ((smooth_cylinderEdge e).differentiable (by simp) _)).symm
  exact (numberedPositionedEnd_edges (s := s) (V := V) (A := A) (K := K) af x).trans
    ((reindexed_pull_of_eq (fun e ↦ s.positionedEndEdge af V A K (endpoints_distinct e) x) F
      (fderiv ℝ (s.openedChart af) x) he).trans (cylinderPull_edges A cylinderEdge (s.openedChart af) x).symm)

def positionedEscapeExtension (hA : LocalAngularTraces p A K) {R : ℝ} (hR : 1 < R) (hext : V.Exterior A K R) (hV : s.separatedOnEnd af V p R) :
    s.EscapeExtension af (fixedFamily p) A R where
  form := s.numberedPositionedEnd af V A K
  smooth := s.smoothAt_numberedPositionedEnd af hA hV
  pull_eq := s.numberedPositionedEnd_eq_pull af hA hR hext
  face := s.positionedEnd_normalCoefficient_zero af

end Coordinates

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderSector
