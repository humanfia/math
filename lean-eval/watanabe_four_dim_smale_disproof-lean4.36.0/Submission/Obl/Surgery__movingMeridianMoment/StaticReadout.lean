import Submission.Obl.Surgery__movingMeridianMoment.AngularForms

/-! A spatial homotopy between the two sets of time-zero meridians. -/

namespace Submission.Obl.Surgery__movingMeridianMoment.StaticReadout

open TypeIISurface TypeIIPush TypeIICollar TypeIIMeridians AngularForms
open TypeIICompression (compress smooth_compress chord_ne)
open Set Filter Topology
open scoped ContDiff

noncomputable section
variable (M : Model)

def flat (z : ℝ × V) : V := (1-z.1) • z.2 + z.1 • flatten M z.2

theorem smooth_flatten_all : ContDiff ℝ ∞ (flatten M) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x = mark
  · subst x
    apply (contDiffAt_const (c := mark)).congr_of_eventuallyEq
    have hr : Continuous radius := (continuous_id.sub continuous_const).norm
    exact (hr.continuousAt.eventually (gt_mem_nhds (show radius mark < 3*M.r/4 by
      simp only [radius,sub_self,norm_zero]; linarith [M.positive]))).mono
      fun y hy ↦ flatten_inner M hy.le
  · exact smooth_flatten M h

theorem smooth_flat : ContDiff ℝ ∞ (flat M) :=
  ((contDiff_const.sub contDiff_fst).smul contDiff_snd).add
    (contDiff_fst.smul ((smooth_flatten_all M).comp contDiff_snd))

theorem flat_zero (x : V) : flat M (0,x) = x := by simp [flat]
theorem flat_one (x : V) : flat M (1,x) = flatten M x := by simp [flat]

private theorem flat_valid {t : ℝ} (ht : t ∈ Icc 0 1) (x : V) :
    (flat M (t,x) = x) ∨ (0 < ‖(flat M (t,x)).fst‖ ∧ 0 < ‖flat M (t,x)-peg‖) := by
  rcases le_total M.r (radius x) with h | h
  · left
    simp only [flat,flatten_outer M h, ← add_smul, sub_add_cancel,one_smul]
  · right
    have eq : flat M (t,x)-mark = (1-t) • (x-mark) + t • (flatten M x-mark) := by
      unfold flat
      module
    have hn := norm_add_le ((1-t) • (x-mark)) (t • (flatten M x-mark))
    rw [← eq] at hn
    simp only [norm_smul,Real.norm_of_nonneg ht.1,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at hn
    have hfl := mul_le_mul_of_nonneg_left (flatten_nearer M x) ht.1
    change t*‖flatten M x-mark‖ ≤ t*‖x-mark‖ at hfl
    obtain ⟨-,ha,hp⟩ := distance_bounds (flat M (t,x))
    dsimp only [radius] at *
    constructor <;> nlinarith [M.small]

theorem flat_axis {t : ℝ} (ht : t ∈ Icc 0 1) {x : V} (h : x.fst ≠ 0) :
    (flat M (t,x)).fst ≠ 0 :=
  (flat_valid M ht x).elim (fun e ↦ e.symm ▸ h) (fun p ↦ norm_pos_iff.mp p.1)

theorem flat_peg {t : ℝ} (ht : t ∈ Icc 0 1) {x : V} (h : x ≠ peg) :
    flat M (t,x) ≠ peg :=
  (flat_valid M ht x).elim (fun e ↦ e.symm ▸ h) (fun p ↦ sub_ne_zero.mp (norm_pos_iff.mp p.2))

private def fstV : V →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).toContinuousLinearMap

def phase (z : ℝ × V) : E 2 :=
  let a := (flat M z).fst
  circleVec (a/(‖a‖:ℂ) * Complex.exp (((-(z.1 * correction a):ℝ):ℂ)*Complex.I))

theorem phase_regular {t : ℝ} (ht : t ∈ Icc 0 1) {x : V} (hx : x.fst ≠ 0) :
    ContDiffAt ℝ ∞ (phase M) (t,x) ∧ phase M (t,x) ≠ 0 := by
  let a (z : ℝ × V) := (flat M z).fst
  have ha : ContDiff ℝ ∞ a := fstV.contDiff.comp (smooth_flat M)
  have hn : a (t,x) ≠ 0 := flat_axis M ht hx
  have hr := (contDiffAt_norm ℝ hn).comp (t,x) ha.contDiffAt
  have hc : (‖a (t,x)‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)
  have hden : ContDiffAt ℝ ∞ (fun z ↦ (‖a z‖:ℂ)) (t,x) := Complex.ofRealCLM.contDiff.contDiffAt.comp _ hr
  have hquot : ContDiffAt ℝ ∞ (fun z ↦ a z / (‖a z‖:ℂ)) (t,x) := by
    simp only [div_eq_mul_inv]
    exact ha.contDiffAt.mul (hden.inv hc)
  have harg : ContDiff ℝ ∞ (fun z : ℝ × V ↦ (((-(z.1 * correction (a z)):ℝ):ℂ)*Complex.I)) :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_fst.mul (smooth_correction.comp ha)).neg)).mul contDiff_const
  constructor
  · exact circleVec.contDiff.contDiffAt.comp (t,x) (hquot.mul (Complex.contDiff_exp.comp harg).contDiffAt)
  · exact circleVec_ne (mul_ne_zero (div_ne_zero hn hc) (Complex.exp_ne_zero _))

theorem phase_zero (x : V) : phase M (0,x) = Submission.Lib.SurgeryVertex.circle x.fst := by
  simp only [phase, flat_zero, zero_mul, neg_zero, Complex.ofReal_zero,
    Complex.exp_zero,mul_one]
  rw [circleVec_unit]
  apply congrArg (unit 1)
  ext i
  fin_cases i <;> rfl

theorem phase_one (x : V) : phase M (1,x) = circleVec (axial (flatten M x).fst) := by
  simp [phase, flat_one, axial]

/-- Interpolate to the peg coordinates in the logarithmic chart. At the initial end the
horizontal rotation cancels the rotation used to define the logarithmic coordinates. -/
private def back (t : ℝ) (p : Z) : Z := ((((1-t:ℝ):ℂ)*Complex.I + (t:ℂ))*p.1, p.2)

private theorem back_ne {t : ℝ} {p : Z} (hp : p ≠ 0) : back t p ≠ 0 := by
  have hn : (((1-t:ℝ):ℂ)*Complex.I + (t:ℂ)) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp at hr hi
    linarith
  intro h
  exact hp <| Prod.ext ((mul_eq_zero.mp (show _ * p.1 = 0 from congrArg Prod.fst h)).resolve_left hn)
    (show (back t p).2 = (0 : Z).2 from congrArg Prod.snd h)

private def pegVec (z : ℝ × V) : Z := back z.1 (pegHomotopy (z.1,flat M z))

private theorem smooth_pegVec : ContDiff ℝ ∞ (pegVec M) := by
  have hs : ContDiff ℝ ∞ rotatedPeg := by
    unfold rotatedPeg
    have h₁ : ContDiff ℝ ∞ (fun v : V ↦ v.fst.im) := Complex.imCLM.contDiff.comp fstV.contDiff
    have h₂ : ContDiff ℝ ∞ (fun v : V ↦ 1-v.fst.re) := contDiff_const.sub (Complex.reCLM.contDiff.comp fstV.contDiff)
    exact (Complex.equivRealProdCLM.symm.contDiff.comp (h₁.prodMk h₂)).prodMk
      (contDiff_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).contDiff)
  have hn : ContDiff ℝ ∞ pegHomotopy :=
    ((contDiff_const.sub contDiff_fst).smul (hs.comp contDiff_snd)).add
      (contDiff_fst.smul (smooth_pegVector.comp contDiff_snd))
  have hb := hn.comp (contDiff_fst.prodMk (smooth_flat M))
  exact (((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul contDiff_const |>.add
    (Complex.ofRealCLM.contDiff.comp contDiff_fst)).mul hb.fst).prodMk hb.snd

def squeeze (z : ℝ × Z) : Z :=
  let q := unitVector z.2
  (1-z.1) • q + z.1 • compress q

theorem squeeze_regular {t : ℝ} (ht : t ∈ Icc 0 1) {p : Z} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ squeeze (t,p) ∧ squeeze (t,p) ≠ 0 := by
  have hs := (smooth_unitVector hp).fun_comp (f := Prod.snd) (t,p) contDiffAt_snd
  exact ⟨((contDiffAt_const.sub contDiffAt_fst).smul hs).add
    (contDiffAt_fst.smul (smooth_compress.contDiffAt.comp _ hs)),
    chord_ne (TypeIIPageCoordinates.unitVector_onSphere hp) ht⟩

def pegMap (z : ℝ × V) : E 3 := sphereVec (squeeze (z.1,pegVec M z))
def markMap (z : ℝ × V) : E 3 := sphereVec (squeeze (z.1,WithLp.ofLp (z.2-mark)))

theorem peg_regular {t : ℝ} (ht : t ∈ Icc 0 1) {x : V} (hx : x ≠ peg) :
    ContDiffAt ℝ ∞ (pegMap M) (t,x) ∧ pegMap M (t,x) ≠ 0 := by
  have hn : pegVec M (t,x) ≠ 0 := back_ne (pegHomotopy_avoids (flat_peg M ht hx) ht)
  have H := squeeze_regular ht hn
  exact ⟨sphereVec.contDiff.contDiffAt.comp (t,x) (H.1.comp (f := fun z ↦ (z.1,pegVec M z)) (t,x) (contDiffAt_fst.prodMk (smooth_pegVec M).contDiffAt)),
    sphereVec_ne H.2⟩

theorem mark_regular {t : ℝ} (ht : t ∈ Icc 0 1) {x : V} (hx : x ≠ mark) :
    ContDiffAt ℝ ∞ markMap (t,x) ∧ markMap (t,x) ≠ 0 := by
  have hn : WithLp.ofLp (x-mark) ≠ 0 := fun h ↦ sub_ne_zero.mpr hx ((WithLp.ofLp_injective 2) h)
  have H := squeeze_regular ht hn
  have hs : ContDiffAt ℝ ∞ (fun z : ℝ × V ↦ WithLp.ofLp (z.2-mark)) (t,x) := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).contDiff.contDiffAt.comp (t,x)
    (contDiffAt_snd.sub (contDiffAt_const (c := mark)))
  exact ⟨sphereVec.contDiff.contDiffAt.comp (t,x) (H.1.comp (f := fun z : ℝ × V ↦ (z.1,WithLp.ofLp (z.2-mark))) (t,x) (contDiffAt_fst.prodMk hs)),sphereVec_ne H.2⟩

theorem peg_zero (x : V) : pegMap M (0,x) = Submission.Lib.SurgeryVertex.sphere (x-peg) := by
  have eq : pegVec M (0,x) = WithLp.ofLp (x-peg) := by
    apply Prod.ext
    · apply Complex.ext <;> simp [pegVec,back,pegHomotopy,rotatedPeg,flat_zero,peg]
    · simp [pegVec,back,pegHomotopy,rotatedPeg,flat_zero,peg]
  simp only [pegMap,squeeze,eq,sub_zero,one_smul,zero_smul,add_zero]
  rw [sphereVec_unit]
  apply congrArg (unit 2)
  ext i
  fin_cases i <;> rfl

theorem peg_one (x : V) : pegMap M (1,x) = sphereVec (compress (pegSphere (flatten M x))) := by
  simp [pegMap,squeeze,pegVec,back,pegHomotopy,flat_one,pegSphere]

theorem mark_zero (x : V) : markMap (0,x) = Submission.Lib.SurgeryVertex.sphere (x-mark) := by
  simp only [markMap,squeeze,sub_zero,one_smul,zero_smul,add_zero]
  rw [sphereVec_unit]
  apply congrArg (unit 2)
  ext i
  fin_cases i <;> rfl

theorem mark_one (x : V) : markMap (1,x) = sphereVec (compress (TypeIIThirdMeridian.stationaryDirection x)) := by
  simp [markMap,squeeze,TypeIIThirdMeridian.stationaryDirection]

end
end Submission.Obl.Surgery__movingMeridianMoment.StaticReadout
