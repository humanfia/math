import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PoweredPrimitive

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, QuaternionCaps.lean. -/

/-!
# Localizing two maps of the three-sphere at opposite poles

Smoothly deform a unit vector towards the positive pole, leaving a small
cap around the negative pole free. The reflected construction localizes
the second copy near the opposite pole. At the final time at least one map
is constant in a neighborhood of each nonzero vector.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.QuaternionCaps

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Lib.TetrahedronDegree (poweredDirection)
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open scoped ContDiff

noncomputable section

abbrev coords := Quaternion.linearIsometryEquivTuple

def pole : E := coords 1
def multiply (x y : E) : E := coords (coords.symm x * coords.symm y)
def rawPower (d : ℕ) (x : E) : E := coords ((coords.symm x) ^ d)

theorem norm_pole : ‖pole‖ = 1 := by rw [pole,LinearIsometryEquiv.norm_map,norm_one]

theorem multiply_pole (v : E) : multiply pole v = v := by rw [multiply,pole,LinearIsometryEquiv.symm_apply_apply,one_mul,LinearIsometryEquiv.apply_symm_apply]
theorem multiply_neg_pole (v : E) : multiply v (-pole) = -v := by rw [multiply,pole,map_neg,LinearIsometryEquiv.symm_apply_apply,mul_neg,mul_one,map_neg,LinearIsometryEquiv.apply_symm_apply]
theorem rawPower_pole (d : ℕ) : rawPower d pole = pole := by rw [rawPower,pole,LinearIsometryEquiv.symm_apply_apply,one_pow]
theorem rawPower_ne (d : ℕ) {v : E} (hv : v ≠ 0) : rawPower d v ≠ 0 := by
  simpa only [rawPower,map_ne_zero_iff _ coords.injective] using
    pow_ne_zero d ((map_ne_zero_iff _ coords.symm.injective).mpr hv)
theorem multiply_ne {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) : multiply u v ≠ 0 := by
  apply (map_ne_zero_iff _ coords.injective).mpr
  exact mul_ne_zero ((map_ne_zero_iff _ coords.symm.injective).mpr hu) ((map_ne_zero_iff _ coords.symm.injective).mpr hv)

theorem smooth_rawPower (d : ℕ) : ContDiff ℝ ∞ (rawPower d) :=
  coords.toContinuousLinearEquiv.contDiff.comp (coords.symm.toContinuousLinearEquiv.contDiff.pow d)

theorem smooth_multiply : ContDiff ℝ ∞ (Function.uncurry multiply) :=
  coords.toContinuousLinearEquiv.contDiff.comp ((coords.symm.toContinuousLinearEquiv.contDiff.comp contDiff_fst).mul
    (coords.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd))

theorem power_succ (d : ℕ) (x : E) : multiply (poweredDirection d x) (normalize x) = poweredDirection (d+1) x := by
  simp only [PoweredPrimitive.power_eq,multiply,LinearIsometryEquiv.symm_apply_apply,pow_succ]

def cap : ContDiffBump (0:E) := ⟨1/4,1/2,by norm_num,by norm_num⟩

def weight (v : E) : ℝ := 1 - cap (v+pole)

theorem smooth_weight : ContDiff ℝ ∞ weight :=
  contDiff_const.sub (cap.contDiff.comp (contDiff_id.add contDiff_const))

theorem weight_neg_pole : weight (-pole) = 0 := by
  have hc : cap 0 = 1 := cap.one_of_mem_closedBall (by simp [cap])
  simp [weight,hc]

theorem weight_far {u : E} (hu : 1/2 < ‖u+pole‖) : weight u = 1 := by
  have hc : cap (u+pole) = 0 := cap.zero_of_le_dist (by simpa [cap] using hu.le)
  simp [weight,hc]

def motion (z : ℝ × E) : E := (1-z.1*weight z.2) • z.2 + (z.1*weight z.2) • pole

theorem smooth_motion : ContDiff ℝ ∞ motion := by
  have hw := smooth_weight.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × E → E))
  exact ((contDiff_const.sub (contDiff_fst.mul hw)).smul contDiff_snd).add ((contDiff_fst.mul hw).smul contDiff_const)

theorem start (u : E) : motion (0,u) = u := by simp [motion]
theorem finish {u : E} (hu : 1/2 < ‖u+pole‖) : motion (1,u) = pole := by simp [motion,weight_far hu]

theorem motion_ne (a : ℝ) {u : E} (hu : ‖u‖ = 1) : motion (a,u) ≠ 0 := by
  let c := a * weight u
  intro h
  change (1-c) • u + c • pole = 0 at h
  have he : |1-c| = |c| := by
    simpa only [norm_smul,norm_neg,Real.norm_eq_abs,hu,norm_pole,mul_one] using
      congrArg norm (eq_neg_of_add_eq_zero_left h)
  have hc : c = 1/2 := by rcases abs_eq_abs.mp he with he | he <;> linarith
  have hv : u = -pole := by
    rw [show 1-c = c by linarith,← smul_add] at h
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h).resolve_left (by linarith))
  have hc' : c = 0 := by simp [c,hv,weight_neg_pole]
  linarith

def positive (z : ℝ × E) : E := motion (z.1,normalize z.2)
def negative (z : ℝ × E) : E := -motion (z.1,-normalize z.2)

theorem smooth_positive {z : ℝ × E} (hx : z.2 ≠ 0) : ContDiffAt ℝ ∞ positive z :=
  smooth_motion.contDiffAt.comp z (contDiffAt_fst.prodMk ((AngularPullback.smooth_normalize hx).comp z contDiffAt_snd))
theorem smooth_negative {z : ℝ × E} (hx : z.2 ≠ 0) : ContDiffAt ℝ ∞ negative z :=
  (smooth_motion.contDiffAt.comp z (contDiffAt_fst.prodMk ((AngularPullback.smooth_normalize hx).comp z contDiffAt_snd).neg)).neg
theorem positive_ne {z : ℝ × E} (hx : z.2 ≠ 0) : positive z ≠ 0 :=
  motion_ne _ (norm_normalize hx)
theorem negative_ne {z : ℝ × E} (hx : z.2 ≠ 0) : negative z ≠ 0 :=
  neg_ne_zero.mpr (motion_ne _ (by rw [norm_neg,norm_normalize hx]))

theorem antipodal_caps (u : E) : 1/2 < ‖u+pole‖ ∨ 1/2 < ‖-u+pole‖ := by
  have he := norm_add_le (u+pole) (-u+pole)
  rw [show u+pole+(-u+pole) = (2:ℝ) • pole by module,norm_smul,Real.norm_of_nonneg (by norm_num),norm_pole] at he
  by_contra! hh
  linarith [hh.1,hh.2]

theorem finish_local {x : E} (hx : x ≠ 0) :
    (fun y ↦ positive (1,y)) =ᶠ[𝓝 x] (fun _ ↦ pole) ∨
    (fun y ↦ negative (1,y)) =ᶠ[𝓝 x] (fun _ ↦ -pole) := by
  have hc := (AngularPullback.smooth_normalize hx).continuousAt
  rcases antipodal_caps (normalize x) with h | h
  · left
    exact ((hc.add continuousAt_const).norm.eventually_const_lt h).mono fun _ ht ↦ finish ht
  · right
    exact ((hc.neg.add continuousAt_const).norm.eventually_const_lt h).mono fun _ ht ↦ congrArg Neg.neg (finish ht)

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.QuaternionCaps
