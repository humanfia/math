import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes.NormalCoordinates

namespace Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

open Function Set Filter Quaternion LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.PantsBlock (Tube)
open Submission.Obl.Piccirillo__existsZeroFraming
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__compressZeroFramingInCollar (tubeDomain)
open scoped Topology ContinuousMap ContDiff Real unitInterval

noncomputable section
local instance : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩

theorem unitQ_smul_pos {c : ℝ} (hc : 0 < c) (q : ℍ) : unitQ (c • q) = unitQ q := by
  rw [unitQ,norm_smul,Real.norm_of_nonneg hc.le,smul_smul,mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne',mul_one]
  rfl

namespace TubeData

variable {J : Knot} {t : Tube} (d : TubeData J t)

def dshift (e : ℝ) (s : I) (x : Clock) : Clock := x + (e*(π*s.val) : ℝ)

theorem shift_cont (e : ℝ) : Continuous (fun p : I × Clock => dshift e p.1 p.2) := by
  unfold dshift
  exact continuous_snd.add ((AddCircle.continuous_mk' _).comp
    (continuous_const.mul (continuous_const.mul (continuous_subtype_val.comp continuous_fst))))

theorem shift_far (x : Clock) : dshift (-1) 1 x = dshift 1 1 x := by
  unfold dshift
  simp only [show ((1:I):ℝ) = 1 from rfl,mul_one,neg_one_mul,one_mul]
  congr 1
  simpa only [show -π + 2*π = π by ring] using (AddCircle.coe_add_period (p := (2:ℝ)*π) (-π)).symm

def difference (e : ℝ) (s : I) (a : ℝ) (x : Clock) : ℍ :=
  quatOf (core J (dshift e s x) - core J x - a • d.W (a,x))

theorem difference_cont (e : ℝ) : Continuous (fun z : I × ℝ × Clock =>
    d.difference e z.1 z.2.1 z.2.2) := by
  apply quatOf.continuous.comp
  exact (((core J).continuous.comp ((shift_cont e).comp
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).sub
    ((core J).continuous.comp (continuous_snd.comp continuous_snd))).sub
      ((continuous_fst.comp continuous_snd).smul (d.W.continuous.comp continuous_snd))

theorem difference_ne {e : ℝ} (he : |e| = 1) (s : I) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (nz : s ≠ 0 ∨ 0 < a) (x : Clock) : d.difference e s a x ≠ 0 := by
  by_cases az : a = 0
  · subst a
    have sp : 0 < s.val := lt_of_le_of_ne s.2.1 (fun h => (nz.resolve_right (lt_irrefl _)) (Subtype.ext h.symm))
    simpa only [difference,zero_smul,sub_zero,← clockChord_secant,dshift] using
      smul_ne_zero (mul_pos Real.pi_pos sp).ne' (clockChord_ne J he (s,x))
  · have ap : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm az)
    apply quat_ne_zero
    intro eq
    have ep := d.parallel a ha x
    change core J (dshift e s x) - core J x - a • d.W (a,x) = 0 at eq
    rw [ep,sub_sub_sub_cancel_right,sub_eq_zero] at eq
    have ax : radius (a,(0:ℝ)) < 2 := by
      simp only [radius,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq ha.1]
      linarith [ha.2]
    have en := congrArg d.q eq
    rw [d.at_core,d.left_inv (show (d.clock x,(a,0)) ∈ tubeDomain from ⟨d.clock_mem x,ax⟩)] at en
    exact az ((congrArg (fun p : Plane × Plane => p.2.1) en).symm)

theorem normal_first (hz : IsZeroFraming J t) (x : Clock) :
    d.quotient x (quatOf (d.W (0,x))) = 1 := by
  change Complex.equivRealProdCLM.symm (d.normalCoord _ (vecOf (quatOf _))) = _
  rw [vec_quat,d.fiber_first hz,d.normal_fiber hz]
  rfl

theorem normal_tangent (x : Clock) :
    d.quotient x (quatOf (coreVelocity J x)) = 0 := by
  change Complex.equivRealProdCLM.symm (d.normalCoord _ (vecOf (quatOf _))) = _
  rw [vec_quat,d.normal_velocity,map_zero]

/-- Blow up angular separation and parallel width together. At the center
the normalized differences traverse the linear arc from a tangent to the
negative of the first normal column. -/
def radial (e : ℝ) (r h : I) (x : Clock) : ℍ :=
  (π*(1-h.val)) • clockChord J e (r*σ h,x) -
    (h.val/2) • quatOf (d.W (r.val*h.val/2,x))

theorem radial_cont (e : ℝ) :
    Continuous (fun z : I × I × Clock => d.radial e z.1 z.2.1 z.2.2) := by
  unfold radial
  fun_prop

theorem radial_times (e : ℝ) (r h : I) (x : Clock) :
    r.val • d.radial e r h x = d.difference e (r*σ h) (r.val*h.val/2) x := by
  unfold radial difference dshift
  rw [smul_sub,smul_smul,smul_smul, show r.val*(π*(1-h.val)) = π*(r*σ h).val by
    change _ = π*(r.val*(1-h.val)); ring,clockChord_secant]
  rw [map_sub quatOf _ (_ • _),map_smul,mul_div_assoc]

theorem radial_zero_normal (hz : IsZeroFraming J t) (e : ℝ) (h : I) (x : Clock) :
    d.quotient x (d.radial e 0 h x) = -(h.val / 2 : ℂ) := by
  simp [radial,clockChord_start,map_sub,map_smul,d.normal_tangent,d.normal_first hz,Complex.real_smul]

theorem radial_bottom (e : ℝ) (r : I) (x : Clock) :
    d.radial e r 0 x = π • clockChord J e (r,x) := by simp [radial]

theorem radial_side (e : ℝ) (r : I) (x : Clock) :
    d.radial e r 1 x = -((1/2:ℝ) • quatOf (d.W (r.val/2,x))) := by simp [radial,one_div]

theorem radial_ne (hz : IsZeroFraming J t) {e : ℝ} (he : |e| = 1) (r h : I) (x : Clock) :
    d.radial e r h x ≠ 0 := by
  by_cases hh : h = 0
  · rw [hh,d.radial_bottom]
    exact smul_ne_zero Real.pi_ne_zero (clockChord_ne J he _)
  have pos : 0 < h.val := lt_of_le_of_ne h.2.1 (fun H => hh (Subtype.ext H.symm))
  by_cases hr : r = 0
  · subst r
    intro H
    have a := d.radial_zero_normal hz e h x
    rw [H,map_zero] at a
    exact (neg_ne_zero.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne') (by norm_num))) a.symm
  · have rp : 0 < r.val := lt_of_le_of_ne r.2.1 (fun H => hr (Subtype.ext H.symm))
    have ha : r.val*h.val/2 ∈ Icc (0:ℝ) 1 := ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right r.2.2 h.2.1,h.2.2]⟩
    intro H
    exact d.difference_ne he _ ha (Or.inr (by positivity)) x ((d.radial_times e r h x).symm.trans (by simp [H]))

def resolved (hz : IsZeroFraming J t) (e : ℝ) (he : |e|=1) : C(I × I × Clock,ℍ) :=
  normalize ⟨_,d.radial_cont e⟩ (fun z => d.radial_ne hz he z.1 z.2.1 z.2.2)

theorem resolved_square (hz : IsZeroFraming J t) (e : ℝ) (he : |e|=1) (z : I × I × Clock) :
    d.resolved hz e he z * d.resolved hz e he z = -1 := by
  apply unitQ_sq _ (d.radial_ne hz he z.1 z.2.1 z.2.2)
  obtain ⟨r,h,x⟩ := z
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective x
  change (π*(1-h.val)) * (e*0) - (h.val/2)*0 = 0
  ring

theorem resolved_not_opposite (hz : IsZeroFraming J t) (e : ℝ) (he : |e| = 1)
    (h : I) (x : Clock) :
    d.resolved hz e he (0,h,x) ≠ -unitQ (clockChord J e (0,x)) := by
  by_cases hh : h = 0
  · subst h
    change unitQ (d.radial e 0 0 x) ≠ _
    rw [d.radial_bottom,unitQ_smul_pos Real.pi_pos]
    intro eq
    have en := congrArg (fun q : ℍ => q + unitQ (clockChord J e (0,x))) eq
    have ze : (2:ℝ) • unitQ (clockChord J e (0,x)) = 0 := by simpa [two_smul] using en
    exact (smul_ne_zero (by norm_num : (2:ℝ) ≠ 0)
      (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (clockChord_ne J he _))) (clockChord_ne J he _))) ze
  · intro eq
    have e' := congrArg (d.quotient x) eq
    change d.quotient x (‖d.radial e 0 h x‖⁻¹ • d.radial e 0 h x) =
      d.quotient x (-(‖clockChord J e (0,x)‖⁻¹ • clockChord J e (0,x))) at e'
    rw [map_smul,map_neg,map_smul,d.radial_zero_normal hz,clockChord_start,map_smul,d.normal_tangent,
      smul_zero,smul_zero,neg_zero] at e'
    have hn : (h.val:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun z => hh (Subtype.ext z))
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (d.radial_ne hz he _ _ _)))
      (neg_ne_zero.mpr (div_ne_zero hn (by norm_num))) e'

end TubeData
end
end Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
