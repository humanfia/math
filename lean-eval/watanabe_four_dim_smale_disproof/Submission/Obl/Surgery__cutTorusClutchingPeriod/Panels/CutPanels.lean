import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanelMaps
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutCapPeriod

/- Adapted from this LOT tree, o003, x0014 at dbe9e41, CutPanels.lean. -/

/-!
# The two caps and the cut torus in a radial cylinder

Each radial clock is constant off its active strip. Add the three pulled
forms and subtract one copy of each common rim trace. The result is closed
and gives the required form on each of the three strips.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanelMaps
open Submission.Obl.Configuration__existsClutchingPropagator (pull_eq_of_value closed_pull)
open scoped ContDiff Manifold

noncomputable section

def leftClock (s : ℝ) := Real.smoothTransition (3*s)
def middleClock (s : ℝ) := Real.smoothTransition (9*s-4)
def rightClock (s : ℝ) := leftClock (1-s)

theorem smooth_leftClock : ContDiff ℝ ∞ leftClock := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
theorem smooth_middleClock : ContDiff ℝ ∞ middleClock :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
theorem smooth_rightClock : ContDiff ℝ ∞ rightClock := smooth_leftClock.comp (contDiff_const.sub contDiff_id)

theorem left_mem (s : ℝ) : leftClock s ∈ Icc 0 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem middle_mem (s : ℝ) : middleClock s ∈ Icc 0 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem right_mem (s : ℝ) : rightClock s ∈ Icc 0 1 := left_mem _

theorem left_one {s : ℝ} (hs : 1/3 ≤ s) : leftClock s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem right_one {s : ℝ} (hs : s ≤ 2/3) : rightClock s = 1 := left_one (by linarith)

variable {T : CutTorus}

def left (H : CutCap.Filling T) := pull (polar leftClock) (RelativeCutCap.form H)
def middle (T : CutTorus) := pull (polar middleClock) (CanonicalPolar.canonical T.form)
def right (H : CutCap.Filling T) := pull (fiberPolar T) (pull (polar rightClock) (RelativeCutCap.form H))

def form (H : CutCap.Filling T) : ThreeForm PolarChart :=
  left H + middle T + right H - CutRim.trace 0 T.form - CutRim.trace 1 T.form

theorem cap_radial {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (H : CutCap.Filling T) {z : PairChart}
    (ht : z.1.2 ∈ Icc 0 1) (hm : h z.1.1 ∈ Icc 0 1) (hr : 2/3 < h z.1.1) (hd : z.2.1 ≠ z.2.2) :
    interior (pull (polar h) (RelativeCutCap.form H)) z = pull (CutRim.pairAt 0) (interior T.form) z := by
  rw [interior_radial hh _ hd,
    pull_eq_of_value (pair h) (x := z) (RelativeCutCap.rim H (z := pair h z) ⟨hm,ht⟩ hr hd),
    AngularPullback.pull_comp _ ((smooth_pair hh).differentiable (by simp) _) ((CutRim.smooth_pairAt 0).differentiable (by simp) _)]
  rfl

theorem left_rim (H : CutCap.Filling T) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1) (hs : 1/3 ≤ z.1.1)
    (hd : z.2.1 ≠ z.2.2) : interior (left H) z = interior (CutRim.trace 0 T.form) z := by
  rw [CutRim.trace_pair _ _ hd]
  exact cap_radial smooth_leftClock H ht (left_mem _) (by rw [left_one hs]; norm_num) hd

theorem right_rim (H : CutCap.Filling T) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1) (hs : z.1.1 ≤ 2/3)
    (hd : z.2.1 ≠ z.2.2) : interior (right H) z = interior (CutRim.trace 1 T.form) z := by
  have hd' := (T.clutch z.1.2).injective.ne hd
  have h := cap_radial smooth_rightClock H (z := fiberPair T z) ht (right_mem _)
    (by change 2/3 < rightClock z.1.1; rw [right_one hs]; norm_num) hd'
  rw [right,interior_fiber _ _ hd,pull_eq_of_value (fiberPair T) h,CutRim.trace_pair _ _ hd]
  exact (seam T hd).symm

theorem middle_pair (T : CutTorus) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    interior (middle T) z = pull (pair middleClock) (interior T.form) z := by
  rw [middle,interior_radial smooth_middleClock _ hd]
  exact pull_eq_of_value _ (CanonicalPolar.interior_canonical _ (z := pair middleClock z) hd)

theorem middle_at_left (T : CutTorus) {z : PairChart} (hs : z.1.1 ≤ 1/3) (hd : z.2.1 ≠ z.2.2) :
    interior (middle T) z = interior (CutRim.trace 0 T.form) z := by
  rw [middle_pair T hd,CutRim.trace_pair _ _ hd]
  apply CanonicalPolar.pull_congr_eventually _ _
  filter_upwards [(isOpen_lt (f := fun w : PairChart ↦ w.1.1) (g := fun _ ↦ 4/9)
    (by fun_prop) continuous_const).mem_nhds (by linarith : z.1.1 < 4/9)] with w hw
  have h : middleClock w.1.1 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [pair,base,h,CutRim.pairAt]

theorem middle_at_right (T : CutTorus) {z : PairChart} (hs : 2/3 ≤ z.1.1) (hd : z.2.1 ≠ z.2.2) :
    interior (middle T) z = interior (CutRim.trace 1 T.form) z := by
  rw [middle_pair T hd,CutRim.trace_pair _ _ hd]
  apply CanonicalPolar.pull_congr_eventually _ _
  filter_upwards [(isOpen_lt (f := fun _ : PairChart ↦ 5/9) (g := fun w ↦ w.1.1)
    continuous_const (by fun_prop)).mem_nhds (by linarith : 5/9 < z.1.1)] with w hw
  have h : middleClock w.1.1 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [pair,base,h,CutRim.pairAt]

theorem interior_formula (H : CutCap.Filling T) (z : PairChart) : interior (form H) z =
    interior (left H) z + interior (middle T) z + interior (right H) z -
    interior (CutRim.trace 0 T.form) z - interior (CutRim.trace 1 T.form) z := by
  change Prism.pull LocalPropagator.polarCoords (_-_) z = _
  simp only [IntervalPrimitive.pull_sub,Pi.sub_apply]
  change pull LocalPropagator.polarCoords (left H+middle T+right H) z - _ - _ = _
  rw [PrescribedEnds.pull_sum,Pi.add_apply,PrescribedEnds.pull_sum,Pi.add_apply]
  rfl

theorem on_left (H : CutCap.Filling T) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1) (hs : z.1.1 ≤ 1/3)
    (hd : z.2.1 ≠ z.2.2) : interior (form H) z = interior (left H) z := by
  rw [interior_formula,middle_at_left T hs hd,right_rim H ht (by linarith) hd]
  abel

theorem on_middle (H : CutCap.Filling T) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1)
    (h₀ : 1/3 ≤ z.1.1) (h₁ : z.1.1 ≤ 2/3) (hd : z.2.1 ≠ z.2.2) : interior (form H) z = interior (middle T) z := by
  rw [interior_formula,left_rim H ht h₀ hd,right_rim H ht h₁ hd]
  abel

theorem on_right (H : CutCap.Filling T) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1) (hs : 2/3 ≤ z.1.1)
    (hd : z.2.1 ≠ z.2.2) : interior (form H) z = interior (right H) z := by
  rw [interior_formula,middle_at_right T hs hd,left_rim H ht (by linarith) hd]
  abel

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanels
