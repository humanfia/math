import Submission.Lib.CliffordEnergy
import Submission.Lib.CliffordStripTrials

/-! # Secant tests for coincidence in the fixed strip

The intermediate amplitudes have the same chart bounds and window as the endpoints.
They need not satisfy the equation. The fundamental theorem of calculus in the
space of scaled jets identifies the average Hessian with a first variation
difference. A single test direction with a strict sign separates the two endpoints.
-/

open Set MeasureTheory
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular hiding Data
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordStripTrials (domain)
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordSecant

def blend (A B : Function2) (s : ℝ) : Function2 := (1-s) • A + s • B
def diff (A B : Function2) : Function2 := amp B - amp A

variable {A B F V : Function2} {s : ℝ}

theorem blend_apply (A B : Function2) (s : ℝ) (p : Point) :
    blend A B s p = (1-s)*A p + s*B p := rfl

theorem diff_even (ha : Data A) (hb : Data B) (r z : ℝ) :
    diff A B (r,-z) = diff A B (r,z) := by
  simp only [diff, Pi.sub_apply, amp, mul_neg, ha.even, hb.even]

theorem blend_data (ha : Data A) (hb : Data B) (hs : s ∈ Icc (0:ℝ) 1) :
    Data (blend A B s) := by
  have hs0 := hs.1
  have hs1 := sub_nonneg.mpr hs.2
  refine ⟨((contDiff_const (c := 1-s)).smul ha.smooth).add
    ((contDiff_const (c := s)).smul hb.smooth), ?_, ?_, ?_, ?_⟩
  · intro r q
    rw [blend_apply,ha.even,hb.even,blend_apply]
  · obtain ⟨a,ha',ha''⟩ := ha.bound
    obtain ⟨b,hb',hb''⟩ := hb.bound
    refine ⟨min a b, lt_min ha' hb', fun p => ?_⟩
    rw [blend_apply]
    linarith [mul_le_mul_of_nonneg_left ((min_le_left a b).trans (ha'' p)) hs1,
      mul_le_mul_of_nonneg_left ((min_le_right a b).trans (hb'' p)) hs0]
  · rintro ⟨r,q⟩
    have he : time (blend A B s) = (1-s) • time A + s • time B := by
      funext p
      dsimp only [time,Pi.add_apply,Pi.smul_apply,smul_eq_mul,blend_apply]
      ring
    have da := (time_smooth ha).differentiable (by simp) (r,q)
    have db := (time_smooth hb).differentiable (by simp) (r,q)
    rw [he]
    delta dt
    rw [fderiv_add (da.const_smul _) (db.const_smul _),fderiv_const_smul da,
      fderiv_const_smul db]
    change 0 < (1-s)*dt (time A) (r,q) + s*dt (time B) (r,q)
    rcases hs0.eq_or_lt with e|h
    · simpa [← e] using ha.slope (r,q)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hs1 (ha.slope _).le) (mul_pos h (hb.slope _))
  · intro r q hq hr
    have ua := ha.upper r q hq hr
    have ub := hb.upper r q hq hr
    rw [blend_apply]
    have h : |q| *((1-s)*A (r,q)+s*B (r,q))^2 ≤
        (1-s)*(|q| *A (r,q)^2) + s*(|q| *B (r,q)^2) := by
      linarith only [show 0 ≤ |q| *s*(1-s)*(A (r,q)-B (r,q))^2 by positivity]
    rcases hs0.eq_or_lt with e|h'
    · simpa [← e] using ua
    · linarith [mul_le_mul_of_nonneg_left ua.le hs1,mul_lt_mul_of_pos_left ub h']

private theorem within {x y c : ℝ} (hx : |x| ≤ c) (hy : |y| ≤ c)
    (hs : s ∈ Icc (0:ℝ) 1) : |(1-s)*x + s*y| ≤ c := by
  have hs1 := sub_nonneg.mpr hs.2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hs1,abs_of_nonneg hs.1]
  linarith [mul_le_mul_of_nonneg_left hx hs1,mul_le_mul_of_nonneg_left hy hs.1]

theorem blend_window (ha : Data A) (hb : Data B) (wa : Window A) (wb : Window B)
    (hs : s ∈ Icc (0:ℝ) 1) : Window (blend A B s) := by
  intro r z hr hr' hz
  obtain ⟨ay,au,at'⟩ := wa r z hr hr' hz
  obtain ⟨by',bu,bt⟩ := wb r z hr hr' hz
  have he : shape (blend A B s) = (1-s) • shape A + s • shape B := by
    funext p
    dsimp only [shape,Pi.add_apply,Pi.smul_apply,smul_eq_mul,blend_apply]
    ring
  have da := (shape_smooth ha r z hr).differentiableAt (by simp)
  have db := (shape_smooth hb r z hr).differentiableAt (by simp)
  rw [he]
  delta dr dt at *
  rw [fderiv_add (da.const_smul _) (db.const_smul _), fderiv_const_smul da,
    fderiv_const_smul db]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_apply,smul_apply]
  refine ⟨?_,?_,?_⟩
  · convert within ay by' hs using 2
    ring
  · convert within au bu hs using 2
    ring
  · convert within at' bt hs using 2
    ring

theorem agree (ha : Data A) (hb : Data B) (h : ∀ x ∈ strip, diff A B x = 0) :
    EqOn A B domain := by
  have e : EqOn (amp A) (amp B) strip := fun x hx => (sub_eq_zero.mp (h x hx)).symm
  have ec := e.closure (amp_smooth ha).continuous (amp_smooth hb).continuous
  change EqOn (amp A) (amp B) (closure (Ioo (0:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1)) at ec
  rw [closure_prod_eq,closure_Ioo zero_ne_one,closure_Ioo (by norm_num)] at ec
  rintro ⟨r,q⟩ ⟨hq,hr⟩
  change |q| ≤ r at hq
  have hr0 := (abs_nonneg _).trans hq
  have hz : |q/r| ≤ 1 := by
    rcases hr0.eq_or_lt with e|hp
    · simp [← e]
    rw [abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (by simpa)
  have eq : r*(q/r) = q := by
    rcases hr0.eq_or_lt with e|hp
    · rw [abs_nonpos_iff.mp (hq.trans e.ge)]
      simp
    exact mul_div_cancel₀ _ hp.ne'
  have he := ec (show (r,q/r) ∈ Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 from
    ⟨⟨hr0,hr⟩,abs_le.mp hz⟩)
  simpa only [amp,eq] using he

def gradient (A V : Function2) (p : Point) : ℝ :=
  p.1 * weight p.1 * fderiv ℝ lag (base A p) (vel V p)

def Stationary (A : Function2) : Prop :=
  ∀ V : Function2, ContDiff ℝ ∞ V → (∫ p in strip, gradient A V p) = 0

theorem gradient_int (ha : Data A) (hv : ContDiff ℝ ∞ V) :
    IntegrableOn (gradient A V) strip := by
  have h : ContinuousOn (gradient A V) closedStrip := by
    intro p hp
    have hd := (lag_smooth (mass_pos ha hp)).fderiv_right (m := ∞) (by simp)
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_fst.mul (weight_cont.continuousAt.comp continuousAt_fst)).mul
      ((hd.continuousAt.comp (base_cont ha).continuousAt).clm_apply (vel_cont hv).continuousAt)
  exact (h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set strip_subset

theorem diff_smooth (ha : Data A) (hb : Data B) : ContDiff ℝ ∞ (diff A B) :=
  (amp_smooth hb).sub (amp_smooth ha)

theorem blend_base (ha : Data A) (hb : Data B) (t : ℝ) (p : Point) :
    base (blend A B t) p = base A p + t • vel (diff A B) p := by
  have h : amp (blend A B t) = amp A + t • diff A B := by
    funext x
    dsimp only [Pi.add_apply,Pi.sub_apply,diff,Pi.smul_apply,smul_eq_mul,amp,blend_apply]
    ring
  have hd := diff_smooth ha hb
  delta base
  rw [h, vel_add (Y := t • diff A B) (amp_smooth ha) ((contDiff_const (c := t)).smul hd), vel_smul hd]
  exact Prod.ext (by change p.2 = p.2 + t*(0:ℝ); ring) rfl

set_option maxHeartbeats 600000 in
theorem gradient_deriv (ha : Data A) (hb : Data B) (V : Function2)
    (hs : s ∈ Icc (0:ℝ) 1) {p : Point} (hp : p ∈ closedStrip) :
    HasDerivAt (fun t => gradient (blend A B t) V p)
      (pair (blend A B s) (diff A B) V p) s := by
  have hd := (lag_smooth (mass_pos (blend_data ha hb hs) hp)).fderiv_right (m := ∞) (by simp)
  have hb' : HasDerivAt (fun t => base (blend A B t) p) (vel (diff A B) p) s := by
    simp only [blend_base ha hb]
    simpa only [one_smul] using
      ((hasDerivAt_id' s).smul_const (vel (diff A B) p)).const_add (base A p)
  have hg := ((hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (l := fderiv ℝ lag)
    (f := fun t => base (blend A B t) p) s
    hb').clm_apply (hasDerivAt_const s (vel V p))
  rw [map_zero, add_zero] at hg
  exact hg.const_mul (p.1 * weight p.1)

def density (A B F V : Function2) (x : ℝ × Point) : ℝ :=
  pair (blend A B x.1) F V x.2

theorem density_cont (ha : Data A) (hb : Data B) (hf : ContDiff ℝ ∞ F) (hv : ContDiff ℝ ∞ V) :
    ContinuousOn (density A B F V) (Icc (0:ℝ) 1 ×ˢ closedStrip) := by
  have hc : Continuous (fun x : ℝ × Point => base (blend A B x.1) x.2) := by
    simp only [blend_base ha hb]
    exact ((base_cont ha).comp continuous_snd).add (continuous_fst.smul
      ((vel_cont (diff_smooth ha hb)).comp continuous_snd))
  intro x hx
  have hd := lag_smooth (mass_pos (blend_data ha hb hx.1) hx.2)
  have hh := (hd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  apply ContinuousAt.continuousWithinAt
  exact ((continuous_fst.comp continuous_snd).mul
    (weight_cont.comp (continuous_fst.comp continuous_snd))).continuousAt.mul
    (((hh.continuousAt.comp (f := fun y : ℝ × Point => base (blend A B y.1) y.2) hc.continuousAt).clm_apply
      ((vel_cont hf).comp continuous_snd).continuousAt).clm_apply
      ((vel_cont hv).comp continuous_snd).continuousAt)

theorem density_int (ha : Data A) (hb : Data B) (hf : ContDiff ℝ ∞ F) (hv : ContDiff ℝ ∞ V) :
    Integrable (Function.uncurry (fun t => pair (blend A B t) F V))
      ((volume.restrict (Icc 0 1)).prod (volume.restrict strip)) := by
  rw [Measure.prod_restrict]
  exact ((density_cont ha hb hf hv).integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (Set.prod_mono Subset.rfl strip_subset)

theorem form_int (ha : Data A) (hb : Data B) (hf : ContDiff ℝ ∞ F) (hv : ContDiff ℝ ∞ V) :
    IntegrableOn (fun t => form (blend A B t) F V) (Icc 0 1) :=
  (density_int ha hb hf hv).integral_prod_left

theorem average (ha : Data A) (hb : Data B) (hv : ContDiff ℝ ∞ V) :
    (∫ t in Icc (0:ℝ) 1, form (blend A B t) (diff A B) V) =
      (∫ p in strip, gradient B V p) - (∫ p in strip, gradient A V p) := by
  delta form
  have hd := diff_smooth ha hb
  rw [integral_integral_swap (density_int ha hb hd hv),
    ← integral_sub (gradient_int hb hv) (gradient_int ha hv)]
  refine setIntegral_congr_fun strip_measurable ?_
  intro p hp
  have hc : ContinuousOn (fun t => pair (blend A B t) (diff A B) V p) (Icc 0 1) :=
    (density_cont ha hb hd hv).comp (f := fun t => (t,p))
      (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht,strip_subset hp⟩)
  dsimp only
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => gradient (blend A B t) V p)
      (by rw [uIcc_of_le zero_le_one]; exact fun _ ht => gradient_deriv ha hb V ht (strip_subset hp))
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hc))]
  simp [blend]

def meanEnergy (A B F : Function2) := ∫ t in Icc (0:ℝ) 1, energy (blend A B t) F

/-- Stationary endpoints make the average Hessian blind to translation by
their difference. This is an identity for every smooth test, without parity. -/
theorem translate (ha : Data A) (hb : Data B) (sa : Stationary A) (sb : Stationary B)
    (hv : ContDiff ℝ ∞ V) :
    meanEnergy A B (diff A B + V) = meanEnergy A B V := by
  have hd := diff_smooth ha hb
  have hd' := form_int ha hb hd hd
  have hx := form_int ha hb hd hv
  have hy := form_int ha hb hv hv
  have h (W : Function2) (hw : ContDiff ℝ ∞ W) :
      (∫ t in Icc (0:ℝ) 1, form (blend A B t) (diff A B) W) = 0 := by
    rw [average ha hb hw,sb W hw,sa W hw,sub_zero]
  have e : meanEnergy A B (diff A B + V) =
      ∫ t in Icc (0:ℝ) 1, form (blend A B t) (diff A B) (diff A B) +
        2 * form (blend A B t) (diff A B) V + form (blend A B t) V V := by
    refine setIntegral_congr_fun measurableSet_Icc ?_
    intro t ht
    dsimp only
    have hc := blend_data ha hb ht
    rw [energy_add hc hd hv, energy_eq hc hd, energy_eq hc hv]
  rw [e,integral_add (Integrable.fun_add hd' (hx.const_mul 2)) hy, integral_add hd' (hx.const_mul 2),
    integral_const_mul,h _ hd,h _ hv,mul_zero,zero_add,zero_add]
  exact setIntegral_congr_fun measurableSet_Icc
    (fun t ht => (energy_eq (blend_data ha hb ht) hv).symm)

theorem strict (ha : Data A) (hb : Data B) (hf : ContDiff ℝ ∞ F) (hv : ContDiff ℝ ∞ V)
    (h : ∀ t ∈ Icc (0:ℝ) 1, energy (blend A B t) F < energy (blend A B t) V) :
    meanEnergy A B F < meanEnergy A B V := by
  have he (W : Function2) (hw : ContDiff ℝ ∞ W) :
      meanEnergy A B W = ∫ t in Icc (0:ℝ) 1, form (blend A B t) W W :=
    setIntegral_congr_fun measurableSet_Icc (fun _ ht => energy_eq (blend_data ha hb ht) hw)
  let g := fun t => form (blend A B t) V V - form (blend A B t) F F
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < g t := by
    have hc := blend_data ha hb ht
    have hh := h t ht
    rw [energy_eq hc hf, energy_eq hc hv] at hh
    exact sub_pos.mpr hh
  rw [he _ hf,he _ hv,← sub_pos,← integral_sub (form_int ha hb hv hv) (form_int ha hb hf hf)]
  have hi : IntegrableOn g (Icc 0 1) := (form_int ha hb hv hv).sub (form_int ha hb hf hf)
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (0:ℝ) 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hg t ht).le
  refine (setIntegral_pos_iff_support_of_nonneg_ae hnn hi).mpr ?_
  refine lt_of_lt_of_le (show 0 < volume (Icc (0:ℝ) 1) by simp) (measure_mono ?_)
  exact fun t ht => ⟨(hg t ht).ne',ht⟩

def Test (F : Function2) := ContDiff ℝ ∞ F ∧ ∀ r z, F (r,-z) = F (r,z)

def Negative {n : ℕ} (E : Function2 → ℝ) (trial : (Fin n → ℝ) →ₗ[ℝ] Function2) :=
  (∀ e, Test (trial e)) ∧ ∀ e, e ≠ 0 → E (trial e) < 0

def Positive {n : ℕ} (E : Function2 → ℝ) (obs : Function2 →ₗ[ℝ] (Fin n → ℝ)) :=
  ∀ F, Test F → obs F = 0 → E F ≤ 0 → E F = 0 ∧ ∀ x ∈ strip, F x = 0

theorem mean_zero (ha : Data A) (hb : Data B) : meanEnergy A B 0 = 0 := by
  have eq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : energy (blend A B t) 0 = 0 := by
    simpa using energy_smul (blend_data ha hb ht) (amp_smooth ha) 0
  exact (setIntegral_congr_fun measurableSet_Icc eq).trans (by simp)

theorem coincidence (ha : Data A) (hb : Data B) (sa : Stationary A) (sb : Stationary B)
    {n : ℕ} {trial : (Fin n → ℝ) →ₗ[ℝ] Function2} {obs : Function2 →ₗ[ℝ] (Fin n → ℝ)}
    (hn : Negative (meanEnergy A B) trial) (hp : Positive (meanEnergy A B) obs) :
    EqOn A B domain := by
  have hi : Function.Injective (obs.comp trial) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro e he
    by_contra h
    exact (hn.2 e h).ne (hp _ (hn.1 e) he (hn.2 e h).le).1
  obtain ⟨e,he⟩ := LinearMap.injective_iff_surjective.mp hi (-obs (diff A B))
  have ht : Test (diff A B + trial e) :=
    ⟨(diff_smooth ha hb).add (hn.1 e).1,fun r z => by
      simp only [Pi.add_apply, diff_even ha hb, (hn.1 e).2]⟩
  have ho : obs (diff A B + trial e) = 0 := by
    rw [map_add,show obs (trial e) = _ from he,add_neg_cancel]
  have hz := translate ha hb sa sb (hn.1 e).1
  by_cases h : e = 0
  · subst e
    rw [map_zero,add_zero] at hz ht ho
    have e0 := mean_zero ha hb
    exact agree ha hb (hp _ ht ho (hz.trans e0).le).2
  · exact ((hn.2 e h).ne (hz.symm.trans (hp _ ht ho (hz.le.trans (hn.2 e h).le)).1)).elim

theorem mean_negative (ha : Data A) (hb : Data B)
    {n : ℕ} {trial : (Fin n → ℝ) →ₗ[ℝ] Function2}
    (hn : ∀ t ∈ Icc (0:ℝ) 1, Negative (energy (blend A B t)) trial) :
    Negative (meanEnergy A B) trial := by
  have ht := (hn 0 (left_mem_Icc.mpr zero_le_one)).1
  refine ⟨ht, fun e he => ?_⟩
  rw [← mean_zero ha hb]
  apply strict ha hb (ht e).1 (show ContDiff ℝ ∞ (0 : Function2) from contDiff_const)
  intro t h
  have ez : energy (blend A B t) 0 = 0 := by
    simpa using energy_smul (blend_data ha hb h) (amp_smooth ha) 0
  rw [ez]
  exact (hn t h).2 e he

theorem mean_positive (ha : Data A) (hb : Data B)
    {n : ℕ} {obs : Function2 →ₗ[ℝ] (Fin n → ℝ)}
    (hp : ∀ t ∈ Icc (0:ℝ) 1, Positive (energy (blend A B t)) obs) :
    Positive (meanEnergy A B) obs := by
  intro F hf ho he
  have hnn : 0 ≤ meanEnergy A B F := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change 0 ≤ energy (blend A B t) F
    by_contra! h
    exact h.ne (hp t ht F hf ho h.le).1
  refine ⟨le_antisymm he hnn, ?_⟩
  by_contra hv
  apply he.not_gt
  rw [← mean_zero ha hb]
  apply strict ha hb (show ContDiff ℝ ∞ (0 : Function2) from contDiff_const) hf.1
  intro t ht
  have ez : energy (blend A B t) 0 = 0 := by
    simpa using energy_smul (blend_data ha hb ht) (amp_smooth ha) 0
  rw [ez]
  by_contra! h
  exact hv (hp t ht F hf ho h).2

theorem common (ha : Data A) (hb : Data B) (sa : Stationary A) (sb : Stationary B)
    (wa : Window A) (wb : Window B)
    {n : ℕ} {trial : (Fin n → ℝ) →ₗ[ℝ] Function2} {obs : Function2 →ₗ[ℝ] (Fin n → ℝ)}
    (hn : ∀ C, Data C → Window C → Negative (energy C) trial)
    (hp : ∀ C, Data C → Window C → Positive (energy C) obs) :
    EqOn A B domain :=
  coincidence ha hb sa sb
    (mean_negative ha hb (fun _ ht => hn _ (blend_data ha hb ht) (blend_window ha hb wa wb ht)))
    (mean_positive ha hb (fun _ ht => hp _ (blend_data ha hb ht) (blend_window ha hb wa wb ht)))

end Submission.Lib.CliffordSecant
