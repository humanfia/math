import Submission.Lib.CliffordNegative
import Submission.Lib.CliffordScaleEnergy.Source
import Submission.Lib.CliffordScaleEnergy.Invert
import Submission.Lib.CliffordWindowChart

/-! # A quantitative negative plane for the fixed Gaussian strip

The Gaussian quadratic form is bounded above by −1/100 times the
weighted mass on the two directions of CliffordNegative. We use the
stored matrix enclosures directly. No equation for the reference is
required.
-/

open Set MeasureTheory
open scoped ContDiff
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordTriangle.Triangle (Data)
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordSecant (Test)
open Submission.Lib.CliffordRanges
open Submission.Lib.CliffordNegative
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGaussianGap

variable {A F G : Function2}

theorem matrix_bound {q : Q}
    (hc : Cap.valid ⟨-2887603308385611,-104843447269106,-93336157804280,-4520099593391⟩ q)
    (x y : ℝ) : 2*q.high x y ≤ -(x^2/10 + y^2/800) := by
  simp only [Cap.valid,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hh,hl⟩,hu⟩,hm⟩ := hc
  have a : (q.h.p:ℝ)+q.h.e ≤ q.h.n + (-2887603308385611:ℝ) := by exact_mod_cast hh
  have b : (q.m.p:ℝ)+q.m.e ≤ q.m.n + (-4520099593391:ℝ) := by exact_mod_cast hm
  have d : (q.g.p:ℝ) ≥ q.g.n + (q.g.e:ℝ) + (-104843447269106:ℝ) := by exact_mod_cast hl
  have e : (q.g.p:ℝ)+q.g.e ≤ q.g.n + (-93336157804280:ℝ) := by exact_mod_cast hu
  have X : 2*(q.h.mid+q.h.rad) ≤ -5.77 := by
    delta Box.mid Box.rad K
    push_cast
    linarith only [a]
  have Y : 2*(q.m.mid+q.m.rad) ≤ -0.00904 := by
    delta Box.mid Box.rad K
    push_cast
    linarith only [b]
  have C : 4*(|q.g.mid|+q.g.rad) ≤ 0.42 := by
    delta Box.mid Box.rad K
    push_cast
    rw [show |((q.g.p:ℝ)-q.g.n)/1000000000000000| =
      -(((q.g.p:ℝ)-q.g.n)/1000000000000000) from abs_of_nonpos (by
        have : (0:ℝ) ≤ q.g.e := by positivity
        linarith only [this,e])]
    linarith only [d]
  have U := mul_le_mul_of_nonneg_right C (abs_nonneg (x*y))
  have V : q.g.mid*(x*y) ≤ |q.g.mid| * |x*y| := by
    rw [← abs_mul]
    exact le_abs_self _
  have W := sq_nonneg (27*|x| - |y|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at W
  rw [abs_mul] at U V
  delta Q.high quadratic
  rw [abs_mul]
  linarith only [U,V,W,mul_le_mul_of_nonneg_right X (sq_nonneg x),
    mul_le_mul_of_nonneg_right Y (sq_nonneg y),sq_nonneg y]

theorem energy_bound (ha : Data A) (hw : Window A) (e : Fin 2 → ℝ) :
    energy A (trial e) ≤ -((e 0)^2/10 + (e 1)^2/800) := by
  have h := energy_le ha hw e (n := 96) (m := 72) (by decide) (by decide) (by decide)
  rw [← show cachedStep = step 96 72 from funext cached_eq] at h
  exact h.trans (matrix_bound bound96 _ _)

def density (p : Point) : ℝ := p.1 * rho p.1

def N (F : Function2) : ℝ := ∫ p in strip, density p * p.1 * (p.2 * F p)^2

theorem density_eq (p : Point) (hp : p ∈ strip) : density p = p.1 * weight p.1 := by
  rw [density,weight_eq hp.1.2]

theorem density_pos (p : Point) (hp : p ∈ strip) : 0 < density p := by
  have h := hp.1.1
  have h' := sub_pos.mpr hp.1.2
  delta density rho
  positivity

theorem density_integrable : IntegrableOn density strip :=
  by
    have hc : Continuous (fun p : Point => p.1 * weight p.1) :=
      continuous_fst.mul (weight_cont.comp continuous_fst)
    have hh : IntegrableOn (fun p : Point => p.1 * weight p.1) closedStrip :=
      hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact (hh.mono_set strip_subset).congr_fun (fun p hp => (density_eq p hp).symm)
      strip_measurable

theorem density_total : (∫ p in strip, density p) = Real.exp (-(1/2)) := by
  have hi : IntegrableOn density (Ioo (0:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1) (volume.prod volume) :=
    density_integrable
  change (∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1, density p ∂volume.prod volume) = _
  rw [setIntegral_prod _ hi]
  have he : (∫ r in Ioo (0:ℝ) 1, r*rho r) = Real.exp (-(1/2))/2 := by
    rw [setIntegral_congr_fun measurableSet_Ioo
      (show EqOn (fun r => r*rho r) (fun r => r*weight r) (Ioo (0:ℝ) 1) by
        intro r hr
        simp only [weight_eq hr.2]),weight_integral zero_le_one le_rfl,remaining_eq zero_lt_one]
    norm_num [remaining,one_div]
  simp only [density,setIntegral_const,smul_eq_mul]
  rw [integral_const_mul,he]
  norm_num [Real.volume_real_Ioo]
  ring


theorem density_bound : (∫ p in strip, density p) ≤ 1 := by
  rw [density_total]
  exact Real.exp_le_one_iff.mpr (by norm_num)

theorem mass_integrable (hf : Continuous F) :
    IntegrableOn (fun p => density p * p.1 * (p.2 * F p)^2) strip := by
  have hc : Continuous (fun p : Point => (p.1 * weight p.1)*p.1*(p.2 * F p)^2) :=
    ((continuous_fst.mul (weight_cont.comp continuous_fst)).mul continuous_fst).mul
      ((continuous_snd.mul hf).pow 2)
  have hh : IntegrableOn (fun p : Point => (p.1 * weight p.1)*p.1*(p.2 * F p)^2) closedStrip :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  apply (hh.mono_set strip_subset).congr_fun _ strip_measurable
  intro p hp
  simp only [density_eq p hp]

theorem mass_nonneg (F : Function2) : 0 ≤ N F :=
  setIntegral_nonneg strip_measurable
    (fun p hp => mul_nonneg (mul_nonneg (density_pos p hp).le hp.1.1.le) (sq_nonneg _))

theorem radial_bound {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (x y : ℝ) :
    r * (x + (1-r)^3*y)^2 ≤ 9*x^2 + y^2/8 := by
  have h₀ := hr.1
  have h₁ := hr.2
  have hu : r*(1-r)^3 ≤ 1/9 := by
    have hs := mul_nonneg (sq_nonneg (4*r-1)) (show 0 ≤ (4*r-5)^2+2 by positivity)
    linarith only [hs]
  have ht : r*(1-r)^6 ≤ 1/9 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by linarith : 0 ≤ 1-r) (by linarith) (by decide : 3 ≤ 6))
      hr.1.le).trans hu
  calc
    _ ≤ r*(9*x^2+9/8*((1-r)^3*y)^2) := by
      apply mul_le_mul_of_nonneg_left _ h₀.le
      linarith only [sq_nonneg (8*x - (1-r)^3*y)]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg y),
        mul_le_mul_of_nonneg_right h₁.le (sq_nonneg x)]

theorem trial_bound (e : Fin 2 → ℝ) : N (trial e) ≤ 9*(e 0)^2 + (e 1)^2/8 := by
  let C : ℝ := 9*(e 0)^2 + (e 1)^2/8
  calc
    _ ≤ ∫ p in strip, density p * C := by
      apply setIntegral_mono_on (mass_integrable (test e).1.continuous)
        (density_integrable.mul_const C) strip_measurable
      intro p hp
      simp only [trial_apply,mul_assoc,mul_pow]
      apply mul_le_mul_of_nonneg_left _ (density_pos p hp).le
      have hz : p.2^2 ≤ 1 := by nlinarith [hp.2.1,hp.2.2]
      refine le_trans ?_ (radial_bound hp.1 (e 0) (e 1))
      apply mul_le_mul_of_nonneg_left _ hp.1.1.le
      exact mul_le_of_le_one_left (sq_nonneg _) hz
    _ ≤ C := by
      rw [integral_mul_const]
      exact mul_le_of_le_one_left (by unfold C; positivity) density_bound

/-- Quantitative negative plane in the Gaussian amplitude mass. -/
theorem upper (ha : Data A) (hw : Window A) (e : Fin 2 → ℝ) :
    energy A (trial e) ≤ -(N (trial e) / 100) := by
  linarith only [energy_bound ha hw e,trial_bound e,sq_nonneg (e 0)]


/-- Lower estimate required only on the common kernel of two observations. -/
def Lower (c : ℝ) (A : Function2) : Prop :=
  ∃ obs : Function2 →ₗ[ℝ] (Fin 2 → ℝ), ∀ F, Test F → obs F = 0 → c*N F ≤ energy A F

variable {c : ℝ} {Y : Function2}

theorem parallelogram (hf : Continuous F) (hy : Continuous Y) :
    N F + N (F+Y+Y) = 2 * (N (F+Y) + N Y) := by
  delta N
  rw [← integral_add (mass_integrable hf) (mass_integrable ((hf.add hy).add hy)),
    ← integral_add (mass_integrable (hf.add hy)) (mass_integrable hy),← integral_const_mul]
  apply setIntegral_congr_fun strip_measurable
  intro p _
  simp only [Pi.add_apply]
  ring

theorem correct (ha : Data A) (hw : Window A) (hc : 0 < c) (hu : c ≤ 1/100)
    (hl : Lower c A) (hf : Test F) :
    ∃ Y, Test Y ∧ c*(N F + N (F+Y+Y)) ≤ 2*(energy A (F+Y) - energy A Y) := by
  obtain ⟨o,ho⟩ := hl
  have hi : Function.Injective (o.comp trial) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro e he
    by_contra h
    have h₁ := ho (trial e) (test e) he
    exact (negative ha hw e h).not_ge ((mul_nonneg hc.le (mass_nonneg _)).trans h₁)
  obtain ⟨e,he⟩ := LinearMap.injective_iff_surjective.mp hi (-o F)
  have ht : Test (F+trial e) := ⟨hf.1.add (test _).1,fun r z => by
    simp only [Pi.add_apply,hf.2,(test e).2]⟩
  have hv := ho _ ht (by rw [map_add,show o (trial e) = _ from he,add_neg_cancel])
  refine ⟨trial e,test e,?_⟩
  rw [parallelogram hf.1.continuous (test e).1.continuous]
  linarith only [hv,upper ha hw e,mul_le_mul_of_nonneg_right hu (mass_nonneg (trial e))]

/-- Inverting with both signs costs exactly 1/c in the mass norm. -/
theorem inverse_square (ha : Data A) (hw : Window A) (hc : 0 < c) (hu : c ≤ 1/100)
    (hl : Lower c A) (hf : Test F) {M : ℝ} (hm : 0 ≤ M)
    (he : ∀ Y, Test Y → (energy A (F+Y) - energy A Y)^2 ≤ M*N (F+Y+Y)) :
    c^2*N F ≤ M := by
  obtain ⟨Y,hy,h⟩ := correct ha hw hc hu hl hf
  have hn := mass_nonneg F
  have hg := mass_nonneg (F+Y+Y)
  have h' := pow_le_pow_left₀ (mul_nonneg hc.le (add_nonneg hn hg)) h 2
  rcases hg.eq_or_lt with hz|hp
  · rw [← hz,add_zero,mul_pow,mul_pow] at h'
    have h₂ := he Y hy
    rw [← hz,mul_zero] at h₂
    have hh : (N F)^2 ≤ 0 := nonpos_of_mul_nonpos_right
      (by linarith only [h',h₂] : c^2*(N F)^2 ≤ 0) (by positivity)
    simpa [show N F = 0 by nlinarith] using hm
  apply le_of_mul_le_mul_right _ hp
  linarith only [h',he Y hy,sq_nonneg (c*(N F - N (F+Y+Y)))]

def component (F : Function2) (p : Point) := p.2 * √p.1 * F p

def normSq (H : Function2) := ∫ p in strip, density p * (H p)^2

theorem component_sq (F : Function2) (p : Point) (hp : p ∈ strip) :
    (component F p)^2 = p.1 * (p.2 * F p)^2 := by
  simp only [component,mul_pow,Real.sq_sqrt hp.1.1.le]
  ring

theorem component_integrable (hf : Continuous F) :
    IntegrableOn (fun p => density p * (component F p)^2) strip := by
  apply (mass_integrable hf).congr_fun _ strip_measurable
  intro p hp
  simp only [component_sq F p hp,mul_assoc]

theorem N_eq (F : Function2) : N F = normSq (component F) := by
  apply setIntegral_congr_fun strip_measurable
  intro p hp
  simp only [component_sq F p hp,mul_assoc]

/-- General inhomogeneous estimate with a pointwise weak identity.
The multiplier at each point may have either sign. -/
theorem inverse (ha : Data A) (hw : Window A) (hc : 0 < c) (hu : c ≤ 1/100)
    (hl : Lower c A) (hf : Test F) {J : Function2}
    (hj : IntegrableOn (fun p => density p * (J p)^2) strip)
    (he : ∀ Y, Test Y → energy A (F+Y) - energy A Y =
      ∫ p in strip, density p * J p * component (F+Y+Y) p) :
    c^2*N F ≤ normSq J := by
  obtain ⟨Y,hy,h⟩ := correct ha hw hc hu hl hf
  let X := F + Y + Y
  have hx : Continuous X := ((hf.1.add hy.1).add hy.1).continuous
  rw [he Y hy] at h
  let f : Function2 := fun p => density p * J p * component X p
  by_cases hi : IntegrableOn f strip
  · have hU := component_integrable hx
    have hv : (∫ p in strip, 2*c*f p) ≤
        ∫ p in strip, density p*(J p)^2 + c^2*(density p*(component X p)^2) := by
      refine setIntegral_mono_on (hi.const_mul _) (hj.add (hU.const_mul _)) strip_measurable ?_
      intro p hp
      dsimp only [f]
      linear_combination mul_nonneg (density_pos _ hp).le (sq_nonneg (J p - c*component X p))
    rw [integral_const_mul, integral_add hj (hU.const_mul _), integral_const_mul] at hv
    change 2*c*(∫ p in strip, f p) ≤ normSq J + c^2*normSq (component X) at hv
    rw [← N_eq] at hv
    change c*(N F + N X) ≤ 2*(∫ p in strip, f p) at h
    linarith only [hv,mul_le_mul_of_nonneg_left h hc.le]
  change c*(N F + N X) ≤ 2*(∫ p in strip, f p) at h
  rw [integral_undef hi,mul_zero] at h
  have hz : N F ≤ 0 := by
    linarith only [nonpos_of_mul_nonpos_right h hc,mass_nonneg X]
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hz).trans
    (setIntegral_nonneg strip_measurable (fun p hp => mul_nonneg (density_pos _ hp).le (sq_nonneg _)))


open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordAngular.Angular (dr dt dt_smooth)
open Submission.Lib.CliffordStripTrials (Margins domain)
open Submission.Lib.CliffordScaleEnergy (shape_bound small_prescription)

variable {a f V : Function2} {t d : ℝ} {k : ℕ}

def drive (f : Function2) (t d : ℝ) (A F : Function2) (p : Point) : ℝ :=
  let b := variation (amp A) p
  let y := (p.1,p.1*p.2*amp A p)
  √p.1 * ((d * f y + t * dt f y * (p.1*p.2*F p)) * (1+b^2) +
    t * f y * (2*b*variation F p))

def Weak (f : Function2) (t d : ℝ) (A F : Function2) :=
  ∀ Y, Test Y → energy A (F+Y) - energy A Y =
    ∫ p in strip, density p * drive f t d A F p * component (F+Y+Y) p

theorem drive_continuous (hf : ContDiff ℝ ∞ f) (ha : Continuous A) (hF : Continuous F)
    (t d : ℝ) : Continuous (drive f t d A F) := by
  have h₁ := (dt_smooth hf).continuous
  have h₂ := hf.continuous
  change ℝ × ℝ → ℝ at A F f
  delta drive variation amp
  fun_prop

theorem normSq_integrable (hf : Continuous F) :
    IntegrableOn (fun p => density p * (F p)^2) strip := by
  have hc : Continuous (fun p : Point => (p.1 * weight p.1)*(F p)^2) :=
    (continuous_fst.mul (weight_cont.comp continuous_fst)).mul (hf.pow 2)
  have hh : IntegrableOn (fun p : Point => (p.1 * weight p.1)*(F p)^2) closedStrip :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  apply (hh.mono_set strip_subset).congr_fun _ strip_measurable
  intro p hp
  simp only [density_eq p hp]

theorem elementary {s t r b z u w : ℝ}
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hr : |r| ≤ 1) (hb : |b| ≤ 3)
    (hu : |u| ≤ 1/10^20) (hw : |w| ≤ 1/10^15) (hz : |u| ≤ (3/10^15)*|z|)
    (v d : ℝ) :
    (s*((d*u+t*w*(r*z*v))*(1+b^2)+t*u*(2*b*(s*v))))^2 ≤
      2/10^38*d^2 + 2/10^24*(z*s*v)^2 := by
  have hy : |1+b^2| ≤ 10 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_abs b,abs_nonneg b]
  have h₁ : |s*(d*u)*(1+b^2)| ≤ 1/10^19*|d| := by
    simp only [abs_mul]
    calc
      _ ≤ 1*(|d| *(1/10^20))*10 := by gcongr
      _ = _ := by ring
  have h₂ : |t*w*r*(1+b^2)| ≤ 10/10^15 := by
    simp only [abs_mul]
    calc
      _ ≤ (1:ℝ)*(1/10^15)*1*10 := by gcongr
      _ = 10/10^15 := by norm_num
  have h₃ : |t*u*(2*b*s)*(s*v)| ≤ 18/10^15 * |z*s*v| := by
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 1*((3/10^15)*|z|)*(2*3*1)*(|s| * |v|) := by gcongr
      _ = _ := by ring
  have h₄ : |s*((d*u+t*w*(r*z*v))*(1+b^2)+t*u*(2*b*(s*v)))| ≤
      1/10^19*|d| + 1/10^12*|z*s*v| := by
    rw [show s*((d*u+t*w*(r*z*v))*(1+b^2)+t*u*(2*b*(s*v))) =
      s*(d*u)*(1+b^2) + (t*w*r*(1+b^2))*(z*s*v) + t*u*(2*b*s)*(s*v) by ring]
    apply (abs_add_le _ _).trans
    refine (add_le_add (abs_add_le _ _) h₃).trans ?_
    rw [abs_mul (t*w*r*(1+b^2))]
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (abs_nonneg (z*s*v)),abs_nonneg (z*s*v)]
  have h₅ := pow_le_pow_left₀ (abs_nonneg _) h₄ 2
  have h₆ := sq_nonneg (1/10^19*|d| - 1/10^12*|z*s*v|)
  rw [sq_abs] at h₅
  rw [add_sq,mul_pow _ |d|,sq_abs,mul_pow _ |z*s*v|,sq_abs] at h₅
  rw [sub_sq,mul_pow _ |d|,sq_abs,mul_pow _ |z*s*v|,sq_abs] at h₆
  linarith only [h₅,h₆]

theorem drive_bound (ha : Reference k a f) (ht : t ∈ Ioc (0:ℝ) 1) (hm : Margins (1/100) A)
    (F : Function2) (d : ℝ) (p : Point) (hp : p ∈ strip) :
    (drive f t d A F p)^2 ≤ 2/10^38*d^2 + 2/10^24*(component F p)^2 := by
  have hs : |√p.1| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr hp.1.2.le
  have hz : |p.2| ≤ 1 := abs_le.mpr (strip_subset hp).2
  have hh : |p.1*p.2| ≤ p.1 := by
    rw [abs_mul,abs_of_pos hp.1.1]
    exact mul_le_of_le_one_right hp.1.1.le hz
  let y := p.1*p.2*amp A p
  have hy : |y| ≤ 1 := by
    have he := hm.upper (p.1,p.1*p.2) ⟨hh,hp.1.2.le⟩
    change |p.1*p.2| * (amp A p)^2 ≤ _ at he
    have h : y^2 ≤ 1 := by
      rw [show y^2 = |p.1*p.2| * (|p.1*p.2| * (amp A p)^2) by
        unfold y; rw [← mul_assoc,← sq,sq_abs,mul_pow]]
      exact (mul_le_mul (hh.trans hp.1.2.le) he (by positivity) zero_le_one).trans (by norm_num)
    nlinarith [sq_abs y]
  obtain ⟨h₁,h₂,h₃⟩ := small_prescription ha (strip_subset hp).1 hy
  have hb := shape_bound hm.window hp
  refine elementary hs (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩)
    (by rw [abs_of_pos hp.1.1];exact hp.1.2.le) hb h₁ h₂ ?_ (F p) d
  have he : y = p.2 * (√p.1 * variation (amp A) p) := by
    rw [variation,← mul_assoc (√p.1),Real.mul_self_sqrt hp.1.1.le]
    unfold y
    ring
  apply h₃.trans
  rw [he,abs_mul,abs_mul]
  calc
    _ ≤ 1/10^15 * (|p.2| * (1*3)) := by gcongr
    _ = _ := by ring


theorem density_tight : (∫ p in strip, density p) ≤ 2/3 := by
  rw [density_total,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (1/2)]

theorem drive_norm (ha : Reference k a f) (ht : t ∈ Ioc (0:ℝ) 1) (hm : Margins (1/100) A)
    (hA : Continuous A) (hf : Continuous F) (d : ℝ) :
    normSq (drive f t d A F) ≤ (2/10^38*d^2)*(2/3) + 2/10^24*N F := by
  have hh := normSq_integrable (drive_continuous ha.smooth hA hf t d)
  have hv := component_integrable hf
  have h₁ := density_integrable.mul_const (2/10^38*d^2)
  have h₂ := hv.const_mul (2/10^24)
  have h := setIntegral_mono_on hh (h₁.add h₂) strip_measurable (by
    intro p hp
    simp only [Pi.add_apply]
    apply (mul_le_mul_of_nonneg_left (drive_bound ha ht hm F d p hp) (density_pos _ hp).le).trans_eq
    ring)
  rw [integral_add' h₁ h₂,integral_mul_const,integral_const_mul] at h
  rw [N_eq,mul_comm _ (2/3)]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right density_tight (by positivity)) le_rfl)

theorem amp_mass (V : Function2) : N (amp V) = mass V := by
  apply setIntegral_congr_fun strip_measurable
  intro p _
  simp only [density,amp]
  ring

theorem amp_zero (hv : Amplitude V) (hz : N (amp V) = 0) : ∀ p ∈ domain, V p = 0 := by
  have hc := (CliffordScaleEnergy.amp_test hv).1.continuous
  have hn : 0 ≤ᵐ[volume.restrict strip] fun p : Point =>
      density p * p.1 * (p.2 * amp V p)^2 := by
    filter_upwards [ae_restrict_mem strip_measurable] with p hp
    exact mul_nonneg (mul_nonneg (density_pos _ hp).le hp.1.1.le) (sq_nonneg _)
  have he := (integral_eq_zero_iff_of_nonneg_ae hn (mass_integrable hc)).mp hz
  apply CliffordScaleEnergy.N_zero (k := 3) le_rfl hv
  unfold CliffordScaleEnergy.N
  rw [← integral_zero (α := Point) (G := ℝ) (μ := volume.restrict strip)]
  apply integral_congr_ae
  filter_upwards [he,ae_restrict_mem strip_measurable] with p hp hh
  have h := (mul_eq_zero.mp hp).resolve_left (mul_pos (density_pos _ hh) hh.1.1).ne'
  simp only [h,mul_zero]

theorem energy_extend {B : Function2} (h : ∀ p ∈ domain, B =ᶠ[nhds p] A) (F : Function2) :
    energy B F = energy A F := by
  apply setIntegral_congr_fun strip_measurable
  rintro ⟨r,z⟩ hp
  have he := CliffordWindowChart.shape_germ h hp.1.1 hp.1.2.le (abs_le.mpr (strip_subset hp).2)
  dsimp only
  delta second dr dt
  rw [he.self_of_nhds,he.fderiv_eq]

theorem estimate (ha : Reference k a f) (ht : t ∈ Ioc (0:ℝ) 1)
    (hA : Amplitude A) (hm : Margins (1/100) A) (hf : Test F)
    (hl : ∀ B, Data B → Window B → Lower (1/8000) B)
    (he : Weak f t d A F) :
    N F ≤ d^2 / 10^30 := by
  have hc : CliffordWindowChart.LocalChart A :=
    ⟨fun _ _ => Filter.Eventually.of_forall fun _ => hA.1.contDiffAt,hA.2,
      fun p hp => lt_of_lt_of_le (by norm_num) (hm.slope p hp)⟩
  obtain ⟨B,hB,hw,hg⟩ := hc.with_window hm.window
  have h := inverse hB hw (c := 1/8000) (by norm_num) (by norm_num) (hl B hB hw) hf
    (normSq_integrable (drive_continuous ha.smooth hA.1.continuous hf.1.continuous t d)) (by
      intro Y hy
      rw [energy_extend hg,energy_extend hg]
      exact he Y hy)
  linarith only [h,drive_norm ha ht hm hA.1.continuous hf.1.continuous d,sq_nonneg d]

/-- Sufficient Gaussian estimates for the driven continuation. Only a
one-sided quantitative lower bound remains in addition to the weak identity. -/
theorem inversion (ha : Reference k a f) (ht : t ∈ Ioc (0:ℝ) 1)
    (hA : Amplitude A) (hm : Margins (1/100) A)
    (hl : ∀ B, Data B → Window B → Lower (1/8000) B)
    (he : ∀ V d, Linearized k f t A V d → Weak f t d A (amp V)) :
    TrivialKernel k f t A ∧ ∀ V, Linearized k f t A V 1 → mass V ≤ 1/10^30 := by
  have h (V d) (hv : Linearized k f t A V d) :=
    estimate ha ht hA hm (F := amp V) (CliffordScaleEnergy.amp_test hv.1) hl (he V d hv)
  constructor
  · intro V hv
    apply amp_zero hv.1
    exact le_antisymm (by simpa using h V 0 hv) (mass_nonneg _)
  · intro V hv
    simpa only [one_pow,amp_mass] using h V 1 hv


theorem Lower.mono {b : ℝ} (h : Lower c A) (hb : b ≤ c) : Lower b A := by
  obtain ⟨obs,ho⟩ := h
  exact ⟨obs,fun F hf he => (mul_le_mul_of_nonneg_right hb
    (mass_nonneg F)).trans (ho F hf he)⟩

theorem gaussian_drive (hl : ∀ B, Data B → Window B → Lower (1/8000) B)
    (weak : ∀ f t A, ContDiff ℝ ∞ f → Amplitude A → Margins (1/100) A → Solves 1 f t A →
      ∀ V d, Linearized 1 f t A V d → Weak f t d A (amp V))
    (a f : Function2) (ha : Reference 1 a f) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1)
    (A : Function2) (hA : Amplitude A) (hn : Near a A (1-t)) (hs : Solves 1 f t A) :
    TrivialKernel 1 f t A ∧ ∀ V, Linearized 1 f t A V 1 → mass V ≤ 1/10^30 := by
  have hm := (ha.room A hA (fun j hj p hp => (hn j hj p hp).trans
    (mul_le_mul_of_nonneg_right (by linarith [ht.1])
      (show 0 ≤ allowance j by delta allowance; positivity)))).1
  exact inversion ha ht hA hm hl (weak f t A ha.smooth hA hm hs)

end Submission.Lib.CliffordGaussianGap
