import Submission.Lib.CliffordEnergy

open MeasureTheory Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordEnergy

noncomputable section
namespace Submission.Obl.Clifford__triangleNegativePlane
set_option autoImplicit false

variable {A F W Y g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-! Smooth truncation of an amplitude. The parameter `t = a W` controls both
its value and its derivative. For uniform bounds it can be restricted to [0,3]. -/

def turn (t : ℝ) := Real.smoothTransition (t-1)

theorem turn_smooth : ContDiff ℝ ∞ turn :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem turn_low {t : ℝ} (h : t < 1) : turn t = 0 ∧ deriv turn t = 0 := by
  have e : turn =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds h] with s hs
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  exact ⟨e.eq_of_nhds, e.deriv_eq.trans (deriv_const _ _)⟩

theorem turn_high {t : ℝ} (h : 2 < t) : turn t = 1 ∧ deriv turn t = 0 := by
  have e : turn =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds h] with s hs
    exact Real.smoothTransition.one_of_one_le (by linarith)
  exact ⟨e.eq_of_nhds, e.deriv_eq.trans (deriv_const _ _)⟩

def cut (W : Function2) (a : ℝ) : Function2 := fun x => turn (a * W x) * W x

theorem cut_smooth (hw : ContDiff ℝ ∞ W) (a : ℝ) : ContDiff ℝ ∞ (cut W a) :=
  (turn_smooth.comp (contDiff_const.mul hw)).mul hw

def cutJet (W : Function2) (p : ℝ × ℝ) (t : ℝ) : Space :=
  turn t • vel W p + (t * deriv turn t) •
    ((0, 0, Real.sqrt p.1 * (1-p.1) * (2*p.1*dr W p), Real.sqrt p.1 * dt W p) : Space)

theorem vel_cut (hw : ContDiff ℝ ∞ W) (a : ℝ) (p : ℝ × ℝ) :
    vel (cut W a) p = cutJet W p (a * W p) := by
  have hd := (hw.differentiable (by simp) p).hasFDerivAt
  have ht := ((turn_smooth.differentiable (by simp) (a * W p)).hasDerivAt.comp_hasFDerivAt
    (f := fun x => a * W x) p (hd.const_mul a))
  have e := (ht.fun_mul hd).fderiv
  dsimp only [Function.comp_def] at e
  delta cut
  simp only [vel,dr,dt,e,cutJet,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,smul_apply,
    add_apply]
  ext <;> dsimp <;> ring

theorem cutJet_low {t : ℝ} (ht : t < 1) : cutJet W p t = 0 := by
  simp [cutJet, (turn_low ht).1, (turn_low ht).2]

theorem cutJet_high {t : ℝ} (ht : 2 < t) : cutJet W p t = vel W p := by
  simp [cutJet, (turn_high ht).1, (turn_high ht).2]

theorem cutJet_cont (hw : ContDiff ℝ ∞ W) :
    Continuous (fun q : (ℝ × ℝ) × ℝ => cutJet W q.1 q.2) := by
  have ht := turn_smooth.continuous
  have hd := turn_smooth.continuous_deriv (by simp)
  have hv := vel_cont hw
  have hr := (dr_smooth hw).continuous
  have hz := (dt_smooth hw).continuous
  delta cutJet
  fun_prop

/-- Its integral with t=aW is minus the energy, provided W satisfies
the weak equation with right hand side -g. -/
def gain (A W g : Function2) (p : ℝ × ℝ) (t : ℝ) :=
  g p * (turn t * W p) + p.1 * weight p.1 *
    hess (base A p) (vel W p - cutJet W p t) (cutJet W p t)

theorem gain_low {t : ℝ} (ht : t < 1) : gain A W g p t = 0 := by
  simp [gain, (turn_low ht).1, cutJet_low ht]

theorem gain_high {t : ℝ} (ht : 2 < t) : gain A W g p t = g p * W p := by
  simp [gain, (turn_high ht).1, cutJet_high ht]

theorem gain_bound (h : Triangle.Data A) (hw : ContDiff ℝ ∞ W)
    (hg : ContinuousOn g closedStrip) :
    ∃ C, ∀ p ∈ closedStrip, ∀ t, ‖gain A W g p t‖ ≤ C := by
  have hc : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => gain A W g q.1 q.2)
      (closedStrip ×ˢ Icc (0:ℝ) 3) := by
    have hg' := hg.comp continuousOn_fst (mapsTo_fst_prod (t := Icc (0:ℝ) 3))
    have hh : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => hess (base A q.1))
        (closedStrip ×ˢ Icc (0:ℝ) 3) := by
      intro q hq
      have hl := lag_smooth (mass_pos h hq.1)
      have hl' : ContDiffAt ℝ ∞ (fderiv ℝ lag) (base A q.1) := hl.fderiv_right (by simp)
      have hl'' : ContDiffAt ℝ ∞ hess (base A q.1) := hl'.fderiv_right (by simp)
      exact ((hl''.continuousAt.comp (base_cont h).continuousAt).comp continuousAt_fst).continuousWithinAt
    have hc := (cutJet_cont hw).continuousOn (s := closedStrip ×ˢ Icc (0:ℝ) 3)
    exact (hg'.mul ((turn_smooth.continuous.comp continuous_snd).continuousOn.mul
      (hw.continuous.comp continuous_fst).continuousOn)).add
      (((continuous_fst.comp continuous_fst).continuousOn.mul
        (weight_cont.comp (continuous_fst.comp continuous_fst)).continuousOn).mul
        ((hh.clm_apply (((vel_cont hw).comp continuous_fst).continuousOn.sub hc)).clm_apply hc))
  obtain ⟨C,hC⟩ := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨C, fun p hp t => ?_⟩
  by_cases hl : t < 0
  · rw [gain_low (by linarith : t < 1), ← gain_low (A := A) (W := W) (g := g) (p := p)
      (show (0:ℝ) < 1 by norm_num)]
    exact hC (p,0) ⟨hp,by norm_num⟩
  by_cases hu : 3 < t
  · rw [gain_high (by linarith : 2 < t), ← gain_high (A := A) (show (2:ℝ) < 3 by norm_num)]
    exact hC (p,3) ⟨hp,by norm_num⟩
  exact hC (p,t) ⟨hp,le_of_not_gt hl,le_of_not_gt hu⟩

theorem gain_integral (h : Triangle.Data A) (hw : ContDiff ℝ ∞ W)
    (hg : ContinuousOn g closedStrip)
    (he : ∀ Y : Function2, ContDiff ℝ ∞ Y → form A W Y = -(∫ x in strip, g x * Y x))
    (a : ℝ) :
    IntegrableOn (fun p => gain A W g p (a * W p)) strip ∧
    (∫ p in strip, gain A W g p (a * W p)) = -energy A (cut W a) := by
  have hy := cut_smooth hw a
  have e : (fun p => gain A W g p (a * W p)) =
      fun p => g p * cut W a p + (pair A W (cut W a) p - pair A (cut W a) (cut W a) p) := by
    ext p
    simp only [gain,pair,vel_cut hw,map_sub,sub_apply,mul_sub]
    rfl
  have hi : IntegrableOn (fun x => g x * cut W a x) strip :=
    ((hg.mul hy.continuous.continuousOn).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set strip_subset
  have h₁ := pair_int h hw hy
  have h₂ := pair_int h hy hy
  rw [e]
  refine ⟨hi.add (h₁.sub h₂), ?_⟩
  rw [integral_add hi (Integrable.sub' h₁ h₂), integral_sub h₁ h₂, energy_eq h hy]
  change _ + (form A W (cut W a) - form A (cut W a) (cut W a)) = _
  rw [he _ hy]
  ring

/-- A nonempty sign domain where the weak equation is strictly signed
yields a smooth negative direction supported in that domain. -/
theorem cut_negative (h : Triangle.Data A) (hw : ContDiff ℝ ∞ W)
    (hg : ContinuousOn g closedStrip)
    (he : ∀ Y : Function2, ContDiff ℝ ∞ Y → form A W Y = -(∫ x in strip, g x * Y x))
    (hn : ∀ p ∈ strip, 0 ≤ g p * W p)
    (s : ℝ) (hx : ∃ x ∈ strip, 0 < s * W x ∧ 0 < g x * W x) :
    ∃ n : ℕ, energy A (cut W (n * s)) < 0 := by
  let S := {x | 0 < s * W x}
  let f := S.indicator (fun p => g p * W p)
  have hS : IsOpen S := isOpen_lt continuous_const (continuous_const.mul hw.continuous)
  have hi : IntegrableOn f strip :=
    Integrable.indicator (((hg.mul hw.continuous.continuousOn).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set strip_subset) hS.measurableSet
  have hpos : 0 < ∫ p in strip, f p := by
    have hnon : 0 ≤ᵐ[volume.restrict strip] f := by
      filter_upwards [ae_restrict_mem strip_measurable] with p hp
      change 0 ≤ S.indicator _ p
      by_cases hs : p ∈ S
      · rw [indicator_of_mem hs]
        exact hn p hp
      · rw [indicator_of_notMem hs]
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnon hi]
    obtain ⟨x,hx,hs,hgW⟩ := hx
    have hstrip : strip ∈ 𝓝 x := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hx
    have hc := (hg.continuousAt (mem_of_superset hstrip strip_subset)).mul
      hw.continuous.continuousAt
    apply Measure.measure_pos_of_mem_nhds _ (x := x)
    filter_upwards [hstrip,hS.mem_nhds hs,hc.eventually_ne hgW.ne'] with p hp hs' hn'
    refine ⟨Function.mem_support.mpr ?_,hp⟩
    rwa [show f p = g p * W p from indicator_of_mem hs' _]
  obtain ⟨C,hC⟩ := gain_bound h hw hg
  have hlim : Tendsto (fun n : ℕ => ∫ p in strip, gain A W g p (n * s * W p))
      atTop (𝓝 (∫ p in strip, f p)) := by
    have hs : volume strip ≠ ⊤ := ((measure_mono strip_subset).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (gain_integral h hw hg he (n * s)).1.aestronglyMeasurable)
      (integrableOn_const hs) (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem strip_measurable] with p hp
      exact hC p (strip_subset hp) _
    filter_upwards with p
    apply tendsto_const_nhds.congr'
    by_cases hp : 0 < s * W p
    · filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually
        (eventually_gt_atTop (2:ℝ))] with n hn
      rw [mul_assoc, gain_high hn]
      exact indicator_of_mem hp _
    · filter_upwards with n
      have hn : (n:ℝ) * s * W p < 1 := by
        rw [mul_assoc]
        exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (le_of_not_gt hp)) zero_lt_one
      rw [gain_low hn]
      exact indicator_of_notMem hp _
  obtain ⟨n,hn⟩ := (hlim.eventually (lt_mem_nhds hpos)).exists
  rw [(gain_integral h hw hg he _).2, neg_pos] at hn
  exact ⟨n, hn⟩

/-- The two cutoffs use disjoint open sign sets, including for their jets. -/
theorem cut_mixed (A : Function2) (hw : ContDiff ℝ ∞ W) (m n : ℕ) :
    form A (cut W (m * 1)) (cut W (n * (-1))) = 0 := by
  have hz : pair A (cut W (m * 1)) (cut W (n * (-1))) = 0 := by
    funext x
    unfold pair
    rw [vel_cut hw, vel_cut hw]
    rcases le_total (W x) 0 with h | h
    · have ht : (m : ℝ) * 1 * W x < 1 :=
        lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) zero_lt_one
      rw [cutJet_low ht]
      simp
    · have ht : (n : ℝ) * (-1) * W x < 1 :=
        lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by simp) h) zero_lt_one
      rw [cutJet_low ht]
      simp
  rw [form,hz]
  simp

def spanMap (F Y : Function2) : (Fin 2 → ℝ) →ₗ[ℝ] Function2 where
  toFun e := e 0 • F + e 1 • Y
  map_add' e d := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' c e := by simp [smul_add, smul_smul]

theorem span_negative (h : Triangle.Data A) (hf : ContDiff ℝ ∞ F) (hy : ContDiff ℝ ∞ Y)
    (hF : energy A F < 0) (hY : energy A Y < 0) (hm : form A F Y = 0)
    (e : Fin 2 → ℝ) (he : e ≠ 0) :
    energy A (spanMap F Y e) < 0 := by
  have hu : ContDiff ℝ ∞ (e 0 • F) := contDiff_const.smul hf
  have hv : ContDiff ℝ ∞ (e 1 • Y) := contDiff_const.smul hy
  change energy A (e 0 • F + e 1 • Y) < 0
  rw [energy_add h hu hv, energy_smul h hf, energy_smul h hy, smul_left A hf,
    symm h, smul_left A hy, symm h, hm, mul_zero, mul_zero, mul_zero, add_zero]
  by_cases hz : e 0 = 0
  · have ho : e 1 ≠ 0 := by
      intro ho
      apply he
      funext i
      fin_cases i
      · exact hz
      · exact ho
    rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ho) hY
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hz) hF)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hY.le)

theorem signed_plane (h : Triangle.Data A) (hw : ContDiff ℝ ∞ W)
    (hw' : ∀ r z : ℝ, W (r,-z) = W (r,z))
    (hg : ContinuousOn g closedStrip)
    (he : ∀ Y : Function2, ContDiff ℝ ∞ Y → form A W Y = -(∫ x in strip, g x * Y x))
    (hn : ∀ p ∈ strip, 0 ≤ g p * W p)
    (hp : ∃ p ∈ strip, 0 < W p ∧ 0 < g p * W p)
    (hm : ∃ p ∈ strip, W p < 0 ∧ 0 < g p * W p) :
    ∃ trial : (Fin 2 → ℝ) →ₗ[ℝ] Function2,
      (∀ e, ContDiff ℝ ∞ (trial e) ∧ (∀ r z : ℝ, trial e (r,-z) = trial e (r,z))) ∧
      ∀ e, e ≠ 0 → energy A (trial e) < 0 := by
  obtain ⟨m,h₁⟩ := cut_negative h hw hg he hn 1 (by simpa using hp)
  obtain ⟨n,h₂⟩ := cut_negative h hw hg he hn (-1) (by simpa using hm)
  refine ⟨spanMap (cut W (m * 1)) (cut W (n * (-1))), fun e => ⟨?_,?_⟩,
    span_negative h (cut_smooth hw _) (cut_smooth hw _) h₁ h₂ (cut_mixed _ hw m n)⟩
  · exact (contDiff_const.smul (cut_smooth hw _)).add (contDiff_const.smul (cut_smooth hw _))
  · intro r z
    simp [spanMap, cut, hw']

end Submission.Obl.Clifford__triangleNegativePlane
