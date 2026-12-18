import Submission.Lib.CliffordGaussianGap
import Submission.Lib.CliffordSquare.Extrema
import Submission.Obl.Clifford__triangleKernelEnergy.KernelEnergy
import Submission.Lib.CliffordStripSpeed
import Submission.Lib.CliffordWindowChart
import Submission.Lib.CliffordScaleEnergy.Invert

/-! # The driven equation gives the prescribed first variation

Work with a global triangle representative B of A on the physical domain.
The derivative in the source term is taken along the varying height.
-/

open Set MeasureTheory Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 jet dr dt)
open Submission.Lib.CliffordTriangle.Triangle (shape Data op)
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordStripDrive hiding mass
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripSpeed (residual_formula)
open Submission.Lib.CliffordSupport.Quadratic (T)
open Submission.Lib.CliffordWindowChart (shape_germ)
open Submission.Lib.CliffordScaleEnergy (amp_test)
open Submission.Obl.Clifford__triangleKernelEnergy
open Submission.Obl.Clifford__triangleKernelEnergy.Euler (bend M)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianDriveEnergy.Force

variable {A B f F V G : Function2} {t d : ℝ} {p : Point}

def physical (p : Point) := (p.1,p.1*p.2)

theorem physical_mem (hp : p ∈ strip) : physical p ∈ domain := by
  refine ⟨?_,hp.1.2.le⟩
  simp only [physical,abs_mul,abs_of_pos hp.1.1]
  exact mul_le_of_le_one_right hp.1.1.le (abs_le.mpr (strip_subset hp).2)

theorem op_diff (hb : Data B) (hf : ContDiff ℝ ∞ F) (hp : p ∈ strip) :
    DifferentiableAt ℝ (fun s => op 0 p.1 p.2 (jet (bend B F s) p)) 0 := by
  have h := Motion.bend_smooth hb hf
  have hl : Motion.Smooth (Motion.lat B F) :=
    fun x hx => contDiffAt_snd.snd.mul (h x hx)
  have hq : Motion.Smooth (Motion.blk B F) :=
    fun x hx => contDiffAt_snd.snd.mul (contDiffAt_const.sub ((h x hx).mul (h x hx)))
  obtain ⟨_,hh,_⟩ := ((Motion.self_contact hl).residuals (Motion.self_contact hq)).speed p hp
  simp_rw [Motion.bend_eq hb hf hp] at hh
  exact hh.differentiableAt

theorem M_diff (hb : Data B) (hf : ContDiff ℝ ∞ F) (hp : p ∈ strip) :
    DifferentiableAt ℝ (fun s => M (bend B F s) p) 0 := by
  simp_rw [← Euler.mass_eq,Euler.frame_bend hb hf hp]
  have h : Differentiable ℝ mass := by
    unfold mass Submission.Lib.CliffordTriangle.Cylinder.area
    fun_prop
  exact h.differentiableAt.comp 0 (Euler.line_d B F p).differentiableAt

def track (A V : Function2) (p : Point) (s : ℝ) := T (A+s • V) (physical p)

theorem track_eq (A V : Function2) (p : Point) (s : ℝ) :
    track A V p s = p.1*p.2*amp A p + s*(p.1*p.2*amp V p) := by
  simp only [track,physical,T,amp,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem track_d (hf : ContDiff ℝ ∞ f) (A V : Function2) (p : Point) :
    HasDerivAt (fun s => f (p.1,track A V p s))
      (dt f (p.1,p.1*p.2*amp A p)*(p.1*p.2*amp V p)) 0 := by
  have u : HasDerivAt (track A V p) (p.1*p.2*amp V p) 0 := by
    simp only [show track A V p = fun s => p.1*p.2*amp A p + s*(p.1*p.2*amp V p)
      from funext (track_eq A V p)]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (p.1*p.2*amp V p)).const_add (p.1*p.2*amp A p)
  have hh := (Submission.Lib.CliffordSquare.along_x (r := p.1) (x := track A V p 0)
    hf.contDiffAt).comp 0 u
  simpa only [track_eq,mul_zero,zero_mul,add_zero,Function.comp_def] using hh

def load (A V f : Function2) (t d : ℝ) (p : Point) (s : ℝ) :=
  (t+s*d)*√p.1*f (p.1,track A V p s)

theorem formula (ha : Amplitude A) (hv : Amplitude V)
    (he : ∀ q ∈ domain, B =ᶠ[𝓝 q] A) (hp : p ∈ strip) (t d s : ℝ) (f : Function2) :
    op 0 p.1 p.2 (jet (bend B (amp V) s) p) -
      load A V f t d p s * (√(M (bend B (amp V) s) p))^3 =
      √p.1 * (1+(bend B (amp V) s p)^2)^3 *
        defect 1 f (t+s*d) (A+s • V) (physical p) := by
  have h : bend B (amp V) s =ᶠ[𝓝 p] shape (A+s • V) := by
    filter_upwards [shape_germ he hp.1.1 hp.1.2.le (abs_le.mpr (strip_subset hp).2)]
      with q hq
    simp only [bend,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hq]
    simp only [shape,variation,amp,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h₁ := residual_formula 1 f (t+s*d) (ha.1.add ((contDiff_const (c := s)).smul hv.1)) hp.1.1 p.2
  rw [Submission.Lib.CliffordTriangle.Cylinder.jet_congr h]
  simp only [M,load,track,physical,dr,dt,h.fderiv_eq,h.self_of_nhds]
  simp only [Submission.Lib.CliffordProfile.scale,Nat.cast_one,sub_self,inv_zero] at h₁
  exact h₁


theorem load_diff (hf : ContDiff ℝ ∞ f) (A V : Function2) (t d : ℝ) (p : Point) :
    DifferentiableAt ℝ (load A V f t d p) 0 :=
  (((differentiableAt_const _).add (differentiableAt_id.mul (differentiableAt_const _))).mul
    (differentiableAt_const _)).mul (track_d hf A V p).differentiableAt

theorem physical_d (hf : ContDiff ℝ ∞ f) (ha : Amplitude A) (hb : Data B)
    (he : ∀ q ∈ domain, B =ᶠ[𝓝 q] A) (hp : p ∈ strip)
    (hl : Linearized 1 f t A V d) :
    HasDerivAt (fun s => defect 1 f (t+s*d) (A+s • V) (physical p)) 0 0 := by
  have hv := (amp_test hl.1).1
  have hm := (Euler.line_pos hb hv hp).self_of_nhds
  have hu := ((M_diff hb hv hp).sqrt hm.ne').pow 3
  have h₁ := (op_diff hb hv hp).sub ((load_diff hf A V t d p).mul hu)
  have h₂ := (Motion.bend_d B (amp V) p).differentiableAt
  have h₃ : DifferentiableAt ℝ (fun s => √p.1 * (1+(bend B (amp V) s p)^2)^3) 0 :=
    (differentiableAt_const _).mul (((differentiableAt_const _).add (h₂.pow 2)).pow 3)
  have hh := h₁.div h₃ (by have := hp.1.1; positivity)
  have hd : DifferentiableAt ℝ (fun s => defect 1 f (t+s*d) (A+s • V) (physical p)) 0 := by
    refine hh.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Pi.div_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
    rw [formula ha hl.1 he hp,mul_div_cancel_left₀ _ (by have := hp.1.1; positivity)]
  exact hd.hasDerivAt.congr_deriv (hl.2 _ (physical_mem hp))

def rest (A V f : Function2) (t d : ℝ) (B : Function2) (p : Point) (s : ℝ) :=
  let b := bend B (amp V) s
  √p.1 * (1 + (b p)^2)^3 / (√(M b p))^3 * defect 1 f (t+s*d) (A+s • V) (physical p)

theorem rest_zero (hs : Solves 1 f t A) (d : ℝ) (B V : Function2) (hp : p ∈ strip) :
    rest A V f t d B p 0 = 0 := by
  simp only [rest,zero_smul,add_zero,zero_mul,hs _ (physical_mem hp),mul_zero]

theorem rest_d (hf : ContDiff ℝ ∞ f) (ha : Amplitude A) (hb : Data B)
    (he : ∀ q ∈ domain, B =ᶠ[𝓝 q] A) (hp : p ∈ strip)
    (hs : Solves 1 f t A) (hl : Linearized 1 f t A V d) :
    HasDerivAt (rest A V f t d B p) 0 0 := by
  have hv := (amp_test hl.1).1
  have hm := (Euler.line_pos hb hv hp).self_of_nhds
  have hu := ((M_diff hb hv hp).sqrt hm.ne').pow 3
  have h₂ := (Motion.bend_d B (amp V) p).differentiableAt
  have h₃ : DifferentiableAt ℝ (fun s => √p.1 * (1+(bend B (amp V) s p)^2)^3) 0 :=
    (differentiableAt_const _).mul (((differentiableAt_const _).add (h₂.pow 2)).pow 3)
  have hh := h₃.div hu (pow_ne_zero _ (Real.sqrt_pos.mpr hm).ne')
  exact (hh.hasDerivAt.fun_mul (physical_d hf ha hb he hp hl)).congr_deriv
    (by simp only [zero_mul,add_zero,zero_smul,hs _ (physical_mem hp),mul_zero])

theorem euler_eq (ha : Amplitude A) (hb : Data B) (hv : Amplitude V)
    (he : ∀ q ∈ domain, B =ᶠ[𝓝 q] A) (hp : p ∈ strip) (t d : ℝ) (f : Function2) :
    ∀ᶠ s in 𝓝 (0:ℝ), Euler.defect (bend B (amp V) s) p =
      Euler.weight p.1 * p.2 * (1+(bend B (amp V) s p)^2) *
        (load A V f t d p s + rest A V f t d B p s) := by
  filter_upwards [Euler.line_pos hb (amp_test hv).1 hp] with s hs
  have h := formula ha hv he hp t d s f
  have h' : M (bend B (amp V) s) p * √(M (bend B (amp V) s) p) =
      (√(M (bend B (amp V) s) p))^3 := by
    rw [pow_succ,Real.sq_sqrt hs.le]
  rw [Euler.defect,h',sub_eq_iff_eq_add.mp h]
  simp only [rest]
  have hw := Real.sqrt_pos.mpr hs
  field_simp
  ring


open Submission.Lib.CliffordGaussianGap (drive density component Weak energy_extend)

theorem source_derivative (hf : ContDiff ℝ ∞ f) (ha : Amplitude A) (hb : Data B)
    (he : ∀ q ∈ domain, B =ᶠ[𝓝 q] A) (hp : p ∈ strip)
    (hs : Solves 1 f t A) (hl : Linearized 1 f t A V d) (G : Function2) :
    HasDerivAt (fun s => Euler.defect (bend B (amp V) s) p * variation G p)
      (density p * drive f t d A (amp V) p * component G p) 0 := by
  have h₀ : shape B p = variation (amp A) p :=
    (shape_germ he hp.1.1 hp.1.2.le (abs_le.mpr (strip_subset hp).2)).self_of_nhds
  have hb' := Motion.bend_d B (amp V) p
  have h₁ := ((hb'.fun_pow 2).const_add 1).const_mul (Euler.weight p.1 * p.2)
  have h₂ := ((((hasDerivAt_id' (0:ℝ)).mul_const d).const_add t).mul_const (√p.1)).fun_mul
    (track_d hf A V p)
  have h₃ := h₂.fun_add (rest_d hf ha hb he hp hs hl)
  have h₄ := (h₁.fun_mul h₃).mul_const (variation G p)
  refine (h₄.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [euler_eq ha hb hl.1 he hp t d f] with s h
    rw [h]
    rfl
  simp only [rest_zero hs d B V hp,track_eq,bend,zero_smul,add_zero,h₀,drive,component,
    Euler.weight,density,zero_mul,one_mul,variation]
  ring

theorem component_continuous (hG : Continuous G) : Continuous (component G) :=
  (continuous_snd.mul continuous_fst.sqrt).mul hG

theorem source_integrable (hf : ContDiff ℝ ∞ f) (ha : Amplitude A) (hv : Amplitude V)
    (hG : ContDiff ℝ ∞ G) (d t : ℝ) :
    IntegrableOn (fun p => density p * drive f t d A (amp V) p * component G p) strip := by
  have hh := Lib.CliffordGaussianGap.drive_continuous hf ha.1.continuous
    (amp_test hv).1.continuous t d
  have hu : Continuous (fun p : Point =>
      p.1 * weight p.1 * drive f t d A (amp V) p * component G p) :=
    ((continuous_fst.mul (weight_cont.comp continuous_fst)).mul hh).mul
      (component_continuous hG.continuous)
  have hi := hu.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_Icc.prod isCompact_Icc : IsCompact closedStrip)
  apply (hi.mono_set strip_subset).congr_fun _ strip_measurable
  intro p hp
  simp only [Lib.CliffordGaussianGap.density_eq p hp]

theorem test_double (hb : Data B) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    energy B (F+G) - energy B G = form B F (F+G+G) := by
  rw [energy_add hb hF hG,energy_eq hb hF,Lib.CliffordEnergy.symm hb F (F+G+G),
    add_left (F := F+G) hb (hF.add hG) hG hF,add_left hb hF hG hF,Lib.CliffordEnergy.symm hb G F]
  ring

theorem weak (f : Function2) (t : ℝ) (A : Function2) (hf : ContDiff ℝ ∞ f)
    (ha : Amplitude A) (hm : Margins (1/100) A) (hs : Solves 1 f t A)
    (V : Function2) (d : ℝ) (hl : Linearized 1 f t A V d) :
    Weak f t d A (amp V) := by
  have hc : Lib.CliffordWindowChart.LocalChart A :=
    ⟨fun _ _ => Eventually.of_forall fun _ => ha.1.contDiffAt,ha.2,
      fun p hp => lt_of_lt_of_le (by norm_num) (hm.slope p hp)⟩
  obtain ⟨B,hb,_,he⟩ := hc.with_window hm.window
  have hv := (amp_test hl.1).1
  intro Y hy
  rw [← energy_extend he,← energy_extend he Y,test_double hb hv hy.1]
  have hu := (hv.add hy.1).add hy.1
  exact Euler.weak hb hv hu (source_integrable hf ha hl.1 hu _ _)
    (fun _ hp => source_derivative hf ha hb he hp hs hl _)


open Submission.Lib.CliffordWindowBounds (envelope coord_mem center_eq)
open Submission.Lib.CliffordGaussianGap (N normSq density_pos density_integrable density_tight
  drive_continuous drive_norm normSq_integrable)

/-- Bound the part independent of the amplitude velocity by the sharper
linear envelope of the prescribed window. -/
theorem source_bound (ha : Reference 1 A f) {U : Function2} (hm : Margins (1/100) U)
    (F : Function2) (t d : ℝ) (hp : p ∈ strip) :
    (drive f t d U F p - drive f t 0 U F p)^2 ≤ 1/10^39*d^2 := by
  have hr := (strip_subset hp).1
  have hz := abs_le.mpr (strip_subset hp).2
  have hu := (hm.window p.1 p.2 hp.1.1 hr.2 hz).1
  rw [center_eq] at hu
  let b := variation (amp U) p
  have hb : |b| ≤ 1.46 := by
    change |b - _| ≤ _ at hu
    linarith only [hu, envelope (coord_mem hr) hz, abs_nonneg p.2,
      abs_sub_abs_le_abs_sub b (√(Lib.CliffordWindowBounds.coord p.1) *
        Lib.CliffordWindowBounds.P (Lib.CliffordWindowBounds.coord p.1) p.2)]
  have hc : (1+b^2)^2 ≤ 10 := by
    have hs : b^2 ≤ 1.46^2 := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
    exact (pow_le_pow_left₀ (by positivity) (add_le_add_right hs 1) 2).trans (by norm_num)
  let y := p.1*p.2*amp U p
  have hy : |y| ≤ 1 := by
    have he := hm.upper _ (physical_mem hp)
    change |p.1*p.2| * (amp U p)^2 ≤ _ at he
    have hh : |p.1*p.2| ≤ 1 := by
      rw [abs_mul,abs_of_pos hp.1.1]
      exact (mul_le_of_le_one_right hr.1 hz).trans hr.2
    have h : y^2 ≤ 1 := by
      rw [show y^2 = |p.1*p.2| * (|p.1*p.2| * (amp U p)^2) by
        unfold y; rw [← mul_assoc,← sq,sq_abs,mul_pow]]
      exact (mul_le_mul hh he (by positivity) zero_le_one).trans (by norm_num)
    nlinarith [sq_abs y]
  have hf := (Lib.CliffordScaleEnergy.small_prescription ha hr hy).1
  have hf' := sq_le_sq' (abs_le.mp hf).1 (abs_le.mp hf).2
  have he : drive f t d U F p - drive f t 0 U F p = √p.1 * f (p.1,y) * (1+b^2) * d := by
    dsimp only [drive,b,y]
    ring
  rw [he,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hr.1]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg d)
  exact (mul_le_mul (mul_le_mul hr.2 hf' (sq_nonneg _) zero_le_one)
    hc (sq_nonneg _) (by positivity)).trans (by norm_num)

theorem sharpen (ha : Reference 1 A f) (ht : t ∈ Ioc (0:ℝ) 1) {U : Function2}
    (hm : Margins (1/100) U) (hU : Continuous U) (hf : Continuous F) (d : ℝ) :
    normSq (drive f t d U F) ≤ 68/10^41*d^2 + 202/10^24*N F := by
  have hh := normSq_integrable (drive_continuous ha.smooth hU hf t d)
  have h₁ := density_integrable.mul_const (1.01/10^39*d^2)
  have h₂ := (normSq_integrable (drive_continuous ha.smooth hU hf t 0)).const_mul 101
  have h := setIntegral_mono_on hh (h₁.add h₂) strip_measurable (by
    intro p hp
    simp only [Pi.add_apply]
    rw [mul_left_comm (101:ℝ),← mul_add]
    apply mul_le_mul_of_nonneg_left _ (density_pos _ hp).le
    linarith only [source_bound ha hm F t d hp, sq_nonneg
      (drive f t d U F p - 101*drive f t 0 U F p)])
  rw [integral_add' h₁ h₂,integral_mul_const,integral_const_mul] at h
  change normSq _ ≤ _ + 101 * normSq (drive f t 0 U F) at h
  linarith only [h,drive_norm ha ht hm hU hf 0,
    mul_le_mul_of_nonneg_right density_tight (sq_nonneg d),sq_nonneg d]

/-- The 1/100 gap on both subspaces improves the mass estimate by over
five orders of magnitude. Keep the velocity arbitrary, including zero. -/
theorem quantitative (hl : ∀ B, Data B → Window B → Lib.CliffordGaussianGap.Lower (1/100) B)
    (ha : Reference 1 A f) (ht : t ∈ Ioc (0:ℝ) 1) {U : Function2}
    (hu : Amplitude U) (hn : Near A U (1-t)) (hs : Solves 1 f t U) (hv : Linearized 1 f t U V d) :
    Lib.CliffordStripDrive.mass V ≤ 7/10^36*d^2 := by
  have hm := (ha.room U hu (fun j hj p hp => (hn j hj p hp).trans
    (mul_le_mul_of_nonneg_right (by linarith [ht.1])
      (show 0 ≤ allowance j by delta allowance; positivity)))).1
  have hc : Lib.CliffordWindowChart.LocalChart U :=
    ⟨fun _ _ => Eventually.of_forall fun _ => hu.1.contDiffAt,hu.2,
      fun p hp => lt_of_lt_of_le (by norm_num) (hm.slope p hp)⟩
  obtain ⟨B,hb,hw,hg⟩ := hc.with_window hm.window
  have hF := amp_test hv.1
  have hJ := Lib.CliffordGaussianGap.drive_continuous ha.smooth
    hu.1.continuous hF.1.continuous t d
  have h := Lib.CliffordGaussianGap.inverse hb hw (c := 1/100) (by norm_num) le_rfl
    (hl B hb hw) (F := amp V) hF (Lib.CliffordGaussianGap.normSq_integrable hJ) (by
      intro Y hy
      rw [energy_extend hg,energy_extend hg]
      exact weak f t U ha.smooth hu hm hs V d hv Y hy)
  have h₀ := h.trans (sharpen ha ht hm
    hu.1.continuous hF.1.continuous d)
  rw [Lib.CliffordGaussianGap.amp_mass] at h₀
  linarith only [h₀,sq_nonneg d]


theorem energy_of_lower
    (hl : ∀ B, Data B → Window B → Lib.CliffordGaussianGap.Lower (1/100) B)
    (a f : Function2) (ha : Reference 1 a f) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1)
    (A : Function2) (hA : Amplitude A) (hn : Near a A (1-t)) (hs : Solves 1 f t A) :
    TrivialKernel 1 f t A ∧ ∀ V, Linearized 1 f t A V 1 →
      Lib.CliffordStripDrive.mass V ≤ 1/(10:ℝ)^30 := by
  constructor
  · intro V hv
    apply Lib.CliffordGaussianGap.amp_zero hv.1
    refine le_antisymm ?_ (Lib.CliffordGaussianGap.mass_nonneg _)
    rw [Lib.CliffordGaussianGap.amp_mass]
    simpa using quantitative hl ha ht hA hn hs hv
  intro V hv
  exact (quantitative hl ha ht hA hn hs hv).trans (by norm_num)

end Submission.Obl.Clifford__gaussianDriveEnergy.Force
