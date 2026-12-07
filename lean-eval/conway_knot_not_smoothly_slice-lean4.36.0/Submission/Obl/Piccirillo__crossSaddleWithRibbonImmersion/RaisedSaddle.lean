import Submission.Lib.RibbonSurface
import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Polar

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Submission.Lib.RibbonSurface Function Set
open Submission.Obl.Piccirillo__existsCollaredSliceDisk (step step_smooth step_range step_mono
  step_zero step_one)
open scoped ContDiff Topology

noncomputable section

/-- The positive correction on the longitudinal axis. In the middle of the
band it cancels the squared longitudinal coordinate exactly. -/
private def liftAxis (r t η v : ℝ) : ℝ :=
  (1 - step (r + η) (r + 2*η) (v^2)) *
    (r + t^2 - (1 - step (r - η) r (v^2)) * v^2)

def saddleHeight (z : Plane) : ℝ := z.2^2 - z.1^2

/-- Local height correction for a band of half-width t. -/
def saddleLift (r t η : ℝ) (z : Plane) : ℝ :=
  (1 - step (t^2) (4*t^2) (z.1^2)) * liftAxis r t η z.2

def raisedHeight (r t η : ℝ) (z : Plane) : ℝ := saddleHeight z + saddleLift r t η z

theorem saddleLift_smooth (r t η : ℝ) : ContDiff ℝ ∞ (saddleLift r t η) := by
  unfold saddleLift liftAxis
  exact (contDiff_const.sub ((step_smooth ..).comp (contDiff_fst.pow 2))).mul
    ((contDiff_const.sub ((step_smooth ..).comp (contDiff_snd.pow 2))).mul
      (contDiff_const.sub ((contDiff_const.sub ((step_smooth ..).comp (contDiff_snd.pow 2))).mul
        (contDiff_snd.pow 2))))

private theorem liftAxis_mem {r t η : ℝ} (hr : 0 < r) (hη : 0 < η) (v : ℝ) :
    liftAxis r t η v ∈ Icc 0 (r+t^2) := by
  have inner := step_range (r-η) r (v^2)
  have outer := step_range (r+η) (r+2*η) (v^2)
  have w : 0 ≤ (1 - step (r-η) r (v^2)) * v^2 :=
    mul_nonneg (sub_nonneg.mpr inner.2) (sq_nonneg _)
  have ww : (1 - step (r-η) r (v^2)) * v^2 ≤ r + t^2 := by
    by_cases hv : r ≤ v^2
    · rw [step_one (by linarith) hv]
      simp
      positivity
    · have := mul_le_mul_of_nonneg_right (show 1 - step (r-η) r (v^2) ≤ 1 by linarith [inner.1])
        (sq_nonneg v)
      linarith [sq_nonneg t]
  refine ⟨mul_nonneg (sub_nonneg.mpr outer.2) (sub_nonneg.mpr ww),?_⟩
  change (1 - _) * _ ≤ _
  calc
    _ ≤ 1 * (r + t^2 - (1-step (r-η) r (v^2))*v^2) :=
      mul_le_mul_of_nonneg_right (by linarith [outer.1]) (sub_nonneg.mpr ww)
    _ ≤ _ := by linarith

theorem saddleLift_mem {r t η : ℝ} (hr : 0 < r) (hη : 0 < η) (z : Plane) :
    saddleLift r t η z ∈ Icc 0 (r+t^2) := by
  have ax := liftAxis_mem (t := t) hr hη z.2
  have w := step_range (t^2) (4*t^2) (z.1^2)
  exact ⟨mul_nonneg (sub_nonneg.mpr w.2) ax.1,
    (mul_le_of_le_one_left ax.1 (sub_le_self _ w.1)).trans ax.2⟩

theorem saddleLift_zero {r t η : ℝ} (ht : 0 < t) (hη : 0 < η) {z : Plane}
    (outside : 4*t^2 ≤ z.1^2 ∨ r + 2*η ≤ z.2^2) : saddleLift r t η z = 0 := by
  rcases outside with h | h
  · simp [saddleLift,step_one (by nlinarith [sq_pos_of_pos ht] : t^2 < 4*t^2) h]
  · simp [saddleLift,liftAxis,step_one (by linarith : r+η < r+2*η) h]

private theorem liftAxis_middle {r t η v : ℝ} (hη : 0 < η) (hv : v^2 ≤ r - η) :
    liftAxis r t η v = r + t^2 - v^2 := by
  simp [liftAxis,step_zero (by linarith : r-η < r) hv,
    step_zero (by linarith : r+η < r+2*η) (by linarith : v^2 ≤ r+η)]

/-- On the middle of the handle the new upper superlevel is exactly a
constant-width strip, including its two marked boundary arcs. -/
theorem raisedHeight_middle {r t η : ℝ} (ht : 0 < t) (hη : 0 < η) {z : Plane}
    (middle : z.2^2 ≤ r-η) :
    (r ≤ raisedHeight r t η z ↔ z.1^2 ≤ t^2) ∧
    (raisedHeight r t η z = r ↔ z.1^2 = t^2) := by
  have hA := liftAxis_middle (t := t) hη middle
  by_cases inner : z.1^2 ≤ t^2
  · simp only [raisedHeight,saddleLift,saddleHeight,
      step_zero (by nlinarith [sq_pos_of_pos ht] : t^2 < 4*t^2) inner,sub_zero,one_mul,hA]
    constructor <;> constructor <;> intro _ <;> linarith
  · have ax : 0 ≤ r + t^2 - z.2^2 := by linarith [sq_nonneg t]
    have bound := mul_le_of_le_one_left ax (sub_le_self 1 (step_range (t^2) (4*t^2) (z.1^2)).1)
    have below : raisedHeight r t η z < r := by
      dsimp [raisedHeight,saddleHeight,saddleLift]
      rw [hA]
      linarith
    exact ⟨iff_of_false below.not_ge inner,iff_of_false below.ne (fun e => inner e.le)⟩

/-- The core is above the top of the whole crossing interval. -/
theorem raisedHeight_axis {r t η : ℝ} (hr : 0 < r) (ht : 0 < t) (hη : 0 < η) (v : ℝ) :
    r < raisedHeight r t η (0,v) := by
  have h0 : (0:ℝ)^2 ≤ t^2 := by simpa using sq_nonneg t
  have eq : raisedHeight r t η (0,v) = v^2 + liftAxis r t η v := by
    simp only [raisedHeight,saddleHeight,saddleLift,
      step_zero (by nlinarith [sq_pos_of_pos ht] : t^2 < 4*t^2) h0]
    ring
  rw [eq]
  by_cases hv : r < v^2
  · linarith [(liftAxis_mem (t := t) hr hη v).1]
  · simp only [liftAxis,step_zero (by linarith : r + η < r + 2*η) (by linarith : v^2 ≤ r+η),
      sub_zero,one_mul]
    nlinarith [mul_nonneg (step_range (r-η) r (v^2)).1 (sq_nonneg v), sq_pos_of_pos ht]

/-- The horizontal derivative has strict sign away from the axis. No control
of the derivative of the cutoff at the rounded feet is required. -/
theorem raisedHeight_regular {r t η : ℝ} (hr : 0 < r) (ht : 0 < t) (hη : 0 < η) {z : Plane}
    (hz : raisedHeight r t η z ≤ r) : fderiv ℝ (raisedHeight r t η) z ≠ 0 := by
  have hu : z.1 ≠ 0 := by
    rintro e
    exact (raisedHeight_axis hr ht hη z.2).not_ge ((Prod.ext e rfl : z = (0,z.2)) ▸ hz)
  let S := step (t^2) (4*t^2)
  have sd : 0 ≤ deriv S (z.1^2) := (step_mono (by nlinarith [sq_pos_of_pos ht])).deriv_nonneg
  have ds := ((step_smooth (t^2) (4*t^2)).differentiable (by decide) (z.1^2)).hasDerivAt
  let f (u : ℝ) := raisedHeight r t η (u,z.2)
  have calcD : HasDerivAt f (-2*z.1*(1+deriv S (z.1^2)*liftAxis r t η z.2)) z.1 := by
    have sqD := hasDerivAt_pow 2 z.1
    have stepD := ds.comp z.1 sqD
    have d := (sqD.const_sub (z.2^2)).add ((stepD.const_sub 1).mul_const (liftAxis r t η z.2))
    convert d using 1
    · rfl
    · dsimp [S]
      ring
  intro zero
  have hsm : ContDiff ℝ ∞ (raisedHeight r t η) :=
    (contDiff_snd.pow 2 |>.sub (contDiff_fst.pow 2)).add (saddleLift_smooth r t η)
  have curve : HasDerivAt (fun u : ℝ => (u,z.2)) (1,0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have along : HasDerivAt f (fderiv ℝ (raisedHeight r t η) z (1,0)) z.1 :=
    show HasDerivAt ((raisedHeight r t η) ∘ fun u : ℝ => (u,z.2)) _ _ from
      (hsm.differentiable (by decide) (z.1,z.2)).hasFDerivAt.comp_hasDerivAt z.1 curve
  have eq := calcD.unique along
  rw [zero] at eq
  have pos : 0 < 1 + deriv S (z.1^2)*liftAxis r t η z.2 :=
    by linarith [mul_nonneg sd (liftAxis_mem (t := t) hr hη z.2).1]
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hu) pos.ne') eq

/-- The lift preserves both the lower superlevel and its marked boundary. -/
theorem raisedHeight_lower {r t η : ℝ} (hr : 0 < r) (ht : 0 < t) (hη : 0 < η)
    (narrow : 4*t^2 < r) (z : Plane) :
    (-r ≤ raisedHeight r t η z ↔ -r ≤ saddleHeight z) ∧
    (raisedHeight r t η z = -r ↔ saddleHeight z = -r) := by
  by_cases outside : 4*t^2 ≤ z.1^2
  · simp [raisedHeight,saddleLift_zero ht hη (Or.inl outside)]
  · have old : -r < saddleHeight z := by dsimp [saddleHeight]; nlinarith [sq_nonneg z.2]
    have more : -r < raisedHeight r t η z := old.trans_le
      (le_add_of_nonneg_right (saddleLift_mem (t := t) hr hη z).1)
    simp [old.le,more.le,more.ne',old.ne']

end
end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
