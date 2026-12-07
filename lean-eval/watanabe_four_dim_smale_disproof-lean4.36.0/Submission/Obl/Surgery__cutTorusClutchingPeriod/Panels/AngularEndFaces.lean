import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularEndEdges
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.EscapeFlux

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, AngularEndFaces.lean. -/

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
variable {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}

def angularEndGraph (p : SmoothLoop) (A : ThreeForm (ℝ × PolarChart)) (K : ThreeForm (ℝ × E)) (x : P) :
    P [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ := edgeWedge (fun e ↦ s.angularEndEdge af p A K (endpoints_distinct e) x)

theorem smoothAt_angularEndGraph (hA : Traces p A K) {R : ℝ} {x : P} (hx : s.valid x)
    (hg : s.escapeGood af (fixedFamily p) R x) : ContDiffAt ℝ ∞ (s.angularEndGraph af p A K) x :=
  smoothAt_edge_product (fun e ↦ s.angularEndEdge af p A K (endpoints_distinct e))
    (fun e ↦ s.smoothAt_angularEndEdge af hA hx hg (endpoints_distinct e))

private theorem incident_angularEndEdge {i : Fin 4} (hi : i ≠ f) {e : Fin 6}
    (he : (firstVertex e = i ∧ lastVertex e = f) ∨ (firstVertex e = f ∧ lastVertex e = i)) :
    s.angularEndEdge af p A K (endpoints_distinct e) = s.angularLongEdge af p K i := by
  rcases he with ⟨hi',hf'⟩ | ⟨hf',hi'⟩ <;> simp [angularEndEdge,hi',hf',hi]

theorem angularEnd_trace_of_residual_eq {g : Q → P} {x : Q} (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x))
    {i j : Fin 4} (hi : i ≠ f) (hj : j ≠ f) (hij : i ≠ j) (he : s.residual af p i ∘ g = s.residual af p j ∘ g) :
    (s.angularEndGraph af p A K (g x)).compContinuousLinearMap (fderiv ℝ g x) = 0 := by
  obtain ⟨e,he₁⟩ := connects hi
  obtain ⟨e',he₂⟩ := connects hj
  have hne : e ≠ e' := by
    rintro rfl
    rcases he₁ with h|h <;> rcases he₂ with h'|h' <;> grind
  rw [angularEndGraph,← edgeWedge_pullback]
  apply edgeWedge_zero_of_repeat hne
  change pull g (s.angularEndEdge af p A K (endpoints_distinct e)) x = pull g (s.angularEndEdge af p A K (endpoints_distinct e')) x
  rw [s.incident_angularEndEdge af hi he₁,s.incident_angularEndEdge af hj he₂]
  have hlong (k : Fin 4) : pull g (s.angularLongEdge af p K k) x = angular K (s.time ∘ g) (s.residual af p k ∘ g) x :=
    MixedAngular.pull_angular K hg (s.smooth_time.differentiable (by simp) _) ((s.smoothAt_residual af p k hx).differentiableAt (by simp))
  rw [hlong i,hlong j,he]

section Coordinates

variable (s : CylinderSector (Coord 19))

def numberedAngularEnd (p : SmoothLoop) (A : ThreeForm (ℝ × PolarChart)) (K : ThreeForm (ℝ × E)) (x : Coord 19) :
    Coord 19 [⋀^Fin 18]→L[ℝ] ℝ := reindexSlots finProdFinEquiv (s.angularEndGraph af p A K x)

theorem smoothAt_numberedAngularEnd (hA : Traces p A K) {R : ℝ} {x : Coord 19} (hx : s.valid x)
    (hg : s.escapeGood af (fixedFamily p) R x) : ContDiffAt ℝ ∞ (s.numberedAngularEnd af p A K) x :=
  (reindexSlots (P := Coord 19) (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)).contDiff.contDiffAt.comp x
    (s.smoothAt_angularEndGraph af hA hx hg)

theorem angularEnd_normalCoefficient_zero (slots : Fin 3 ↪ Fin 19) (hr : ∀ x l, s.ratios x l = x (slots l)) {k : Fin 3} {x : Coord 19}
    (hx : s.valid x) (hz : x (slots k) = 0) (hk : k ∈ s.radialIndices af ∨
      ∃ (i j : Fin 4) (h : i ≠ j), i ≠ f ∧ j ≠ f ∧ k ∈ s.radialIndices h) :
    normalCoefficients (s.numberedAngularEnd af p A K) (slots k) x = 0 := by
  let L := eraseCoordinate (slots k)
  have hL : L x = x := eraseCoordinate_eq_self _ hz
  have hx' : s.valid (L x) := by rwa [hL]
  have hface (y) : s.ratios (L y) k = 0 := by simp [hr,L,eraseCoordinate_apply]
  have ht : (s.angularEndGraph af p A K (L x)).compContinuousLinearMap (fderiv ℝ L x) = 0 := by
    rcases hk with hf | ⟨i,j,h,hi,hj,hk⟩
    · apply s.angularEnd_trace_of_residual_eq af L.differentiableAt hx' (Fin.succAbove_ne f (0 : Fin 3))
        (Fin.succAbove_ne f (1 : Fin 3)) (f.succAbove_right_injective.ne (by decide : (0 : Fin 3) ≠ 1))
      funext y
      simp only [Function.comp_apply,residual,s.scale_on_radial_face af hf (hface y),zero_smul,sub_zero]
    · apply s.angularEnd_trace_of_residual_eq af L.differentiableAt hx' hi hj h
      funext y
      have he := s.chord h (L y)
      rw [s.scale_on_radial_face h hk (hface y),zero_smul,sub_eq_zero] at he
      simp only [Function.comp_apply,residual,movedPoint,he]
  rw [hL,L.fderiv] at ht
  unfold normalCoefficients numberedAngularEnd
  rw [tangential_coefficient_zero _ _ ht,mul_zero]

theorem numberedAngularEnd_eq_pull (hA : Traces p A K) {R : ℝ} (hR : 1 < R) (hext : AngularExterior p A K R)
    {x : Coord 19} (hx : s.valid x) (hg : s.escapeGood af (fixedFamily p) R x) (hp : ∀ l, 0 < s.ratios x l)
    (hb : ∀ᶠ y in 𝓝 x, s.base y ∈ square) :
    s.numberedAngularEnd af p A K x = pullForm (s.openedChart af) (cylinderGraphForm A cylinderEdge) x := by
  let F (e : Fin 6) := pull (cylinderEdge e) (pairForm A) (s.openedChart af x)
  have hΦ := (s.smoothAt_openedChart af hx (sectorScale_pos _ hp _)).differentiableAt (by simp)
  have he (e) : s.angularEndEdge af p A K (endpoints_distinct e) x = (F e).compContinuousLinearMap (fderiv ℝ (s.openedChart af) x) := by
    rw [s.angularEndEdge_eq_pair af hA hR hext hx hg hp hb,← s.openedPair_chart af e]
    exact (pull_comp_at (pairForm A) hΦ ((smooth_cylinderEdge e).differentiable (by simp) _)).symm
  change numberedEdgeWedge finProdFinEquiv _ = (numberedEdgeWedge finProdFinEquiv F).compContinuousLinearMap (fderiv ℝ (s.openedChart af) x)
  exact (congrArg (numberedEdgeWedge (P := Coord 19) (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)) (funext he)).trans (reindexed_pull _ _)

def angularEscapeExtension (hA : Traces p A K) {R : ℝ} (hR : 1 < R) (hext : AngularExterior p A K R) :
    s.EscapeExtension af (fixedFamily p) A R where
  form := s.numberedAngularEnd af p A K
  smooth := s.smoothAt_numberedAngularEnd af hA
  pull_eq := s.numberedAngularEnd_eq_pull af hA hR hext
  face := s.angularEnd_normalCoefficient_zero af

end Coordinates

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderSector
