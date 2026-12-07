import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularFaces
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.ExteriorPositions

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, MovingEndEdges.lean. -/

/-!
# A mixed angular form on the three edges incident to infinity

The bounded endpoint moves in a smooth exterior chart. The time coordinate stays free when the long chord is multiplied by the
positive opening scale. The resulting positionedResidual has nonzero length on the
whole end box, including its face at infinity.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder Submission.Lib.AngularPairBoundary
open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CylinderSector

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (s : CylinderSector P) {a f : Fin 4} (af : a ≠ f)
variable {V : ExteriorPosition} {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}

def positionedResidual (V : ExteriorPosition) (i : Fin 4) (y : P) : E :=
  s.escapeDirection af y - s.scale af y • s.positioned V i y

theorem smoothAt_positionedResidual (V : ExteriorPosition) (i : Fin 4) {x : P} (hx : s.valid x) :
    ContDiffAt ℝ ∞ (s.positionedResidual af V i) x :=
  (s.smoothAt_escapeDirection af hx).sub ((s.smooth_scale af).contDiffAt.smul (s.smooth_positioned V i).contDiffAt)

def positionedLongEdge (V : ExteriorPosition) (K : ThreeForm (ℝ × E)) (i : Fin 4) : ThreeForm P :=
  angular K s.time (s.positionedResidual af V i)

def separatedOnEnd (V : ExteriorPosition) (p : SmoothLoop) (R : ℝ) : Prop :=
  ∀ {x}, s.valid x → s.escapeGood af (fixedFamily p) R x → ∀ i, s.positionedResidual af V i x ≠ 0

theorem smoothAt_positionedLongEdge (hA : LocalAngularTraces p A K) {R : ℝ} (hV : s.separatedOnEnd af V p R) {x : P} (hx : s.valid x)
    (hg : s.escapeGood af (fixedFamily p) R x) (i : Fin 4) : ContDiffAt ℝ ∞ (s.positionedLongEdge af V K i) x :=
  MixedAngular.smoothAt K s.smooth_time.contDiffAt (s.smoothAt_positionedResidual af V i hx)
    (hV hx hg i) (hA.smooth_angular _ hx.1)

theorem positionedLongEdge_eq_pair {R : ℝ} (hR : 1 < R) (hext : V.Exterior A K R)
    {x : P} (hx : s.valid x) (hg : s.escapeGood af (fixedFamily p) R x) (hr : 0 < s.scale af x)
    (hb : ∀ᶠ y in 𝓝 x, s.base y ∈ square) (i : Fin 4) :
    s.positionedLongEdge af V K i x = pull (fun y ↦ (s.time y,s.base y,s.point i y,s.escapePoint af y)) (pairForm A) x := by
  let H := fixedFamily p
  let F (y : P) : ℝ × PairChart := (s.time y,s.base y,s.point i y,s.escapePoint af y)
  let D := V.chord
  let d (y : P) := s.escapePoint af y - s.positioned V i y
  have hY := (s.smoothAt_escapePoint af hx hr).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ F x := (s.smooth_time.differentiable (by simp) x).prodMk
    ((s.smooth_base.differentiable (by simp) x).prodMk ((s.smooth_point i).differentiable (by simp) x |>.prodMk hY))
  have he : D ∘ F =ᶠ[𝓝 x] d := s.positioned_chord_germ af V hR hx hg hr hb i
  have hres : s.positionedResidual af V i =ᶠ[𝓝 x] (fun y ↦ s.scale af y • d y) := by
    filter_upwards [(s.smooth_scale af).continuous.continuousAt.eventually_const_lt hr] with y hy
    simp only [positionedResidual,d,escapePoint,smul_sub,smul_smul,mul_inv_cancel₀ hy.ne',one_smul]
  have hdiff : DifferentiableAt ℝ D (F x) := V.smooth_chord.differentiable (by simp) _
  change angular K s.time (s.positionedResidual af V i) x = (pairForm A (F x)).compContinuousLinearMap (fderiv ℝ F x)
  rw [hext (F x) hx.1 hx.2.1 (s.escapePoint_near_ne af hr hg i) (lt_max_of_lt_right (s.escapePoint_large af H hr hg))]
  calc
    angular K s.time (s.positionedResidual af V i) x = angular K s.time (fun y ↦ s.scale af y • d y) x :=
      MixedAngular.congr_germ K .rfl hres
    _ = angular K s.time d x := MixedAngular.pos_smul K s.time d (s.smooth_scale af).continuous.continuousAt hr
    _ = angular K (Prod.fst ∘ F) (D ∘ F) x := MixedAngular.congr_germ K .rfl he.symm
    _ = pull F (angular K Prod.fst D) x := (MixedAngular.pull_angular K hF differentiableAt_fst hdiff).symm

def positionedEndEdge (V : ExteriorPosition) (A : ThreeForm (ℝ × PolarChart)) (K : ThreeForm (ℝ × E)) {i j : Fin 4}
    (h : i ≠ j) : ThreeForm P :=
  if i = f then s.positionedLongEdge af V K j else if j = f then s.positionedLongEdge af V K i else s.edge A h

theorem smoothAt_positionedEndEdge (hA : LocalAngularTraces p A K) {R : ℝ} (hV : s.separatedOnEnd af V p R) {x : P} (hx : s.valid x)
    (hg : s.escapeGood af (fixedFamily p) R x) {i j : Fin 4} (h : i ≠ j) :
    ContDiffAt ℝ ∞ (s.positionedEndEdge af V A K h) x := by
  unfold positionedEndEdge
  split
  · exact s.smoothAt_positionedLongEdge af hA hV hx hg _
  split
  · exact s.smoothAt_positionedLongEdge af hA hV hx hg _
  · exact s.smoothAt_edge_of_regular hA.smooth _ hx

theorem positionedEndEdge_eq_pair (hA : LocalAngularTraces p A K) {R : ℝ} (hR : 1 < R) (hext : V.Exterior A K R)
    {x : P} (hx : s.valid x) (hg : s.escapeGood af (fixedFamily p) R x) (hp : ∀ l, 0 < s.ratios x l)
    (hb : ∀ᶠ y in 𝓝 x, s.base y ∈ square) {i j : Fin 4} (h : i ≠ j) :
    s.positionedEndEdge af V A K h x = pull (s.openedPair af i j) (pairForm A) x := by
  have hr : 0 < s.scale af x := sectorScale_pos _ hp _
  by_cases hi : i = f
  · subst i
    rw [s.openedPair_far_first af h.symm]
    simp only [positionedEndEdge,eq_self,ite_true]
    apply (s.positionedLongEdge_eq_pair af hR hext hx hg hr hb j).trans
    exact pull_symmetric_pair hA.symmetric (s.smooth_time.differentiable (by simp) _) (s.smooth_base.differentiable (by simp) _)
      ((s.smooth_point j).differentiable (by simp) _) ((s.smoothAt_escapePoint af hx hr).differentiableAt (by simp))
      hx.1 hx.2.1 (s.escapePoint_near_ne af hr hg j)
  by_cases hj : j = f
  · subst j
    rw [s.openedPair_far_last af hi]
    simpa [positionedEndEdge,hi] using s.positionedLongEdge_eq_pair af hR hext hx hg hr hb i
  · rw [s.openedPair_near af hi hj]
    simpa [positionedEndEdge,hi,hj] using s.edge_eq_pair A h hx (s.points_separated h hx hp)

end CylinderSector

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
