import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularFaces
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.EscapeEdges

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, AngularEndEdges.lean. -/

/-!
# A mixed angular form on the three edges incident to infinity

The time coordinate stays free when the long chord is multiplied by the
positive opening scale. The resulting residual has nonzero length on the
whole end box, including its face at infinity.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder Submission.Lib.AngularPairBoundary
open Set Filter Topology
open scoped ContDiff

noncomputable section

def AngularExterior (p : SmoothLoop) (A : ThreeForm (ℝ × PolarChart)) (K : ThreeForm (ℝ × E)) (R : ℝ) : Prop :=
  ∀ z : ℝ × PairChart, z.1 ∈ Icc 0 1 → z.2.1 ∈ square → z.2.2.1 ≠ z.2.2.2 →
    R < max ‖z.2.2.1‖ ‖z.2.2.2‖ → pairForm A z = angular K Prod.fst (exteriorDifference p ∘ Prod.snd) z

namespace CylinderSector

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (s : CylinderSector P) {a f : Fin 4} (af : a ≠ f)
variable {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}

def residual (p : SmoothLoop) (i : Fin 4) (y : P) : E :=
  s.escapeDirection af y - s.scale af y • s.movedPoint (fixedFamily p) i y

theorem smoothAt_residual (p : SmoothLoop) (i : Fin 4) {x : P} (hx : s.valid x) :
    ContDiffAt ℝ ∞ (s.residual af p i) x :=
  (s.smoothAt_escapeDirection af hx).sub ((s.smooth_scale af).contDiffAt.smul (s.smooth_movedPoint (fixedFamily p) i).contDiffAt)

def angularLongEdge (p : SmoothLoop) (K : ThreeForm (ℝ × E)) (i : Fin 4) : ThreeForm P :=
  angular K s.time (s.residual af p i)

theorem smoothAt_angularLongEdge (hA : Traces p A K) {R : ℝ} {x : P} (hx : s.valid x)
    (hg : s.escapeGood af (fixedFamily p) R x) (i : Fin 4) : ContDiffAt ℝ ∞ (s.angularLongEdge af p K i) x :=
  MixedAngular.smoothAt K s.smooth_time.contDiffAt (s.smoothAt_residual af p i hx)
    (s.escape_residual_ne af (fixedFamily p) hx hg i) (hA.smooth_angular _ hx.1)

theorem angularLongEdge_eq_pair {R : ℝ} (hR : 1 < R) (hext : AngularExterior p A K R)
    {x : P} (hx : s.valid x) (hg : s.escapeGood af (fixedFamily p) R x) (hr : 0 < s.scale af x)
    (hb : ∀ᶠ y in 𝓝 x, s.base y ∈ square) (i : Fin 4) :
    s.angularLongEdge af p K i x = pull (fun y ↦ (s.time y,s.base y,s.point i y,s.escapePoint af y)) (pairForm A) x := by
  let H := fixedFamily p
  let F (y : P) : ℝ × PairChart := (s.time y,s.base y,s.point i y,s.escapePoint af y)
  let D : ℝ × PairChart → E := exteriorDifference p ∘ Prod.snd
  let d (y : P) := s.escapePoint af y - s.movedPoint H i y
  have hY := (s.smoothAt_escapePoint af hx hr).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ F x := (s.smooth_time.differentiable (by simp) x).prodMk
    ((s.smooth_base.differentiable (by simp) x).prodMk ((s.smooth_point i).differentiable (by simp) x |>.prodMk hY))
  have he : D ∘ F =ᶠ[𝓝 x] d := s.escapeChord_germ af hR hx hg hr hb i
  have hres : s.residual af p i =ᶠ[𝓝 x] (fun y ↦ s.scale af y • d y) := by
    filter_upwards [(s.smooth_scale af).continuous.continuousAt.eventually_const_lt hr] with y hy
    simp only [residual,d,escapePoint,H,smul_sub,smul_smul,mul_inv_cancel₀ hy.ne',one_smul]
  have hdiff : DifferentiableAt ℝ D (F x) := (smooth_familyDifference H).differentiable (by simp) _
  change angular K s.time (s.residual af p i) x = (pairForm A (F x)).compContinuousLinearMap (fderiv ℝ F x)
  rw [hext (F x) hx.1 hx.2.1 (s.escapePoint_near_ne af hr hg i) (lt_max_of_lt_right (s.escapePoint_large af H hr hg))]
  calc
    angular K s.time (s.residual af p i) x = angular K s.time (fun y ↦ s.scale af y • d y) x :=
      MixedAngular.congr_germ K .rfl hres
    _ = angular K s.time d x := MixedAngular.pos_smul K s.time d (s.smooth_scale af).continuous.continuousAt hr
    _ = angular K (Prod.fst ∘ F) (D ∘ F) x := MixedAngular.congr_germ K .rfl he.symm
    _ = pull F (angular K Prod.fst D) x := (MixedAngular.pull_angular K hF differentiableAt_fst hdiff).symm

def angularEndEdge (p : SmoothLoop) (A : ThreeForm (ℝ × PolarChart)) (K : ThreeForm (ℝ × E)) {i j : Fin 4}
    (h : i ≠ j) : ThreeForm P :=
  if i = f then s.angularLongEdge af p K j else if j = f then s.angularLongEdge af p K i else s.edge A h

theorem smoothAt_angularEndEdge (hA : Traces p A K) {R : ℝ} {x : P} (hx : s.valid x)
    (hg : s.escapeGood af (fixedFamily p) R x) {i j : Fin 4} (h : i ≠ j) :
    ContDiffAt ℝ ∞ (s.angularEndEdge af p A K h) x := by
  unfold angularEndEdge
  split
  · exact s.smoothAt_angularLongEdge af hA hx hg _
  split
  · exact s.smoothAt_angularLongEdge af hA hx hg _
  · exact s.smoothAt_edge_of_regular hA.smooth _ hx

theorem angularEndEdge_eq_pair (hA : Traces p A K) {R : ℝ} (hR : 1 < R) (hext : AngularExterior p A K R)
    {x : P} (hx : s.valid x) (hg : s.escapeGood af (fixedFamily p) R x) (hp : ∀ l, 0 < s.ratios x l)
    (hb : ∀ᶠ y in 𝓝 x, s.base y ∈ square) {i j : Fin 4} (h : i ≠ j) :
    s.angularEndEdge af p A K h x = pull (s.openedPair af i j) (pairForm A) x := by
  have hr : 0 < s.scale af x := sectorScale_pos _ hp _
  by_cases hi : i = f
  · subst i
    rw [s.openedPair_far_first af h.symm]
    simp only [angularEndEdge,eq_self,ite_true]
    apply (s.angularLongEdge_eq_pair af hR hext hx hg hr hb j).trans
    exact pull_symmetric_pair hA.symmetric (s.smooth_time.differentiable (by simp) _) (s.smooth_base.differentiable (by simp) _)
      ((s.smooth_point j).differentiable (by simp) _) ((s.smoothAt_escapePoint af hx hr).differentiableAt (by simp))
      hx.1 hx.2.1 (s.escapePoint_near_ne af hr hg j)
  by_cases hj : j = f
  · subst j
    rw [s.openedPair_far_last af hi]
    simpa [angularEndEdge,hi] using s.angularLongEdge_eq_pair af hR hext hx hg hr hb i
  · rw [s.openedPair_near af hi hj]
    simpa [angularEndEdge,hi,hj] using s.edge_eq_pair A h hx (s.points_separated h hx hp)

end CylinderSector

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
