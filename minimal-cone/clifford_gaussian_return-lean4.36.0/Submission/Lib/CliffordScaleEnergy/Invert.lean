import Submission.Lib.CliffordScaleEnergy.Basic

/-! # A two-dimensional correction for the driven strip problem -/

open Set MeasureTheory
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordWindow (strip rho)
open Submission.Lib.CliffordEnergy (Point amp closedStrip strip_subset strip_measurable)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive

noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordScaleEnergy

variable {A F Y V : Function2} {k : ℕ}

theorem amp_test (hV : Amplitude V) : Amplitude (amp V) := by
  exact ⟨hV.1.comp (contDiff_fst.prodMk (contDiff_fst.mul contDiff_snd)),
    fun r z => by dsimp only [amp]; rw [mul_neg,hV.2]⟩

theorem N_zero (hk : 3 ≤ k) (hV : Amplitude V) (h : N k (amp V) = 0) :
    ∀ p ∈ domain, V p = 0 := by
  let g := fun p : Point => density k p.1 * p.1 * (p.2 * amp V p)^2
  have hc := (amp_test hV).1.continuous
  have ht : ContinuousOn g strip := (((density_strip hk).mul continuous_fst.continuousOn).mul
    ((continuous_snd.mul hc).pow 2).continuousOn).mono strip_subset
  have hp : 0 ≤ᵐ[volume.restrict strip] g := by
    filter_upwards [ae_restrict_mem strip_measurable] with p hp
    exact mul_nonneg (mul_nonneg (density_pos hk hp.1).le hp.1.1.le) (sq_nonneg _)
  have he := (integral_eq_zero_iff_of_nonneg_ae hp (norm_integrable hk hc)).mp h
  have hs : IsOpen strip := isOpen_Ioo.prod isOpen_Ioo
  have hz := Measure.eqOn_open_of_ae_eq he hs ht continuousOn_const
  have hg : EqOn (amp V) (fun _ => 0) (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
    intro p hp
    have hw := mul_pos (density_pos hk hp.1) hp.1.1
    have h' := hz (show p ∈ strip from ⟨hp.1, by linarith [hp.2.1],hp.2.2⟩)
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp h').resolve_left hw.ne'))).resolve_left hp.2.1.ne'
  have heq := hg.closure hc continuous_const
  rw [closure_prod_eq,closure_Ioo zero_ne_one] at heq
  rintro ⟨r,q⟩ ⟨hq,hr⟩
  change |q| ≤ r at hq
  have h0 := (abs_nonneg _).trans hq
  have ht : V (r, |q|) = V (r,q) := by
    rcases le_total 0 q with hq'|hq'
    · rw [abs_of_nonneg hq']
    rw [abs_of_nonpos hq',hV.2]
  rw [← ht]
  rcases h0.eq_or_lt with h0|h0
  · have hq' := abs_nonpos_iff.mp (hq.trans h0.ge)
    simpa only [hq',abs_zero,mul_zero,amp] using
      heq (x := (r,0)) ⟨⟨h0.le,hr⟩,le_rfl,zero_le_one⟩
  have h' : |q|/r ≤ 1 := (div_le_one h0).mpr hq
  simpa only [amp,mul_div_cancel₀ _ h0.ne'] using
    heq (x := (r,|q|/r)) ⟨⟨h0.le,hr⟩,div_nonneg (abs_nonneg _) h0.le,h'⟩

theorem N_triangle (hk : 3 ≤ k) (hF : Continuous F) (hY : Continuous Y) :
    N k F ≤ 2 * (N k (F + Y) + N k Y) := by
  have hi := norm_integrable hk (hF.add hY)
  have hj := norm_integrable hk hY
  delta N
  rw [← integral_add hi hj,← integral_const_mul]
  refine setIntegral_mono_on (norm_integrable hk hF)
    ((Integrable.add hi hj).const_mul 2) strip_measurable ?_
  intro p hp
  simp only [Pi.add_apply]
  have hw := mul_pos (density_pos hk hp.1) hp.1.1
  linear_combination mul_nonneg hw.le (sq_nonneg (p.2 * (F p + 2 * Y p)))

theorem mass_le (hk : 3 ≤ k) (hV : Amplitude V)
    (hw : ∀ r ∈ Ioo (0:ℝ) 1, r*rho r ≤ 2*density k r) :
    mass V ≤ 2 * N k (amp V) := by
  have hc := (amp_test hV).1.continuous
  have hi : IntegrableOn
      (fun p : Point => p.1^2 * rho p.1 * (p.2 * V (p.1,p.1*p.2))^2) strip := by
    have hw' := Submission.Lib.CliffordEnergy.weight_cont.comp (continuous_fst (Y := ℝ))
    refine (on_strip ((((continuous_fst.pow 2).mul hw').mul
      ((continuous_snd.mul hc).pow 2)).continuousOn)).congr_fun ?_ strip_measurable
    intro p hp
    dsimp only [Function.comp_apply,Pi.pow_apply,Pi.mul_apply,amp]
    rw [Submission.Lib.CliffordEnergy.weight_eq hp.1.2]
  delta mass N
  rw [← integral_const_mul]
  refine setIntegral_mono_on hi ((norm_integrable hk hc).const_mul _) strip_measurable ?_
  intro p hp
  dsimp only [amp]
  have h0 := hp.1.1
  linear_combination (p.1 * (p.2 * V (p.1,p.1*p.2))^2) * hw p.1 hp.1

theorem correct (hk : 3 ≤ k) (hl : Lower k A) (hu : Upper k A) (hf : Amplitude F) :
    ∃ Y, Amplitude Y ∧
      (N k (F+Y) + N k Y) / 2000 ≤ E k A (F+Y) - E k A Y := by
  obtain ⟨obs,hop⟩ := hl
  obtain ⟨trial,hsm,hneg,hq⟩ := hu
  have hi : Function.Injective (obs.comp trial) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro e he
    by_contra hn
    exact (hneg e hn).not_ge ((div_nonneg (N_nonneg hk _) (by norm_num)).trans
      (hop _ (hsm e) he))
  obtain ⟨e,he⟩ := LinearMap.injective_iff_surjective.mp hi (-obs F)
  have hy := hsm e
  have ht : Amplitude (F+trial e) := ⟨hf.1.add hy.1,fun r z => by
    simp only [Pi.add_apply,hf.2,hy.2]⟩
  have hc := hop _ ht (by rw [map_add,show obs (trial e) = _ from he,add_neg_cancel])
  exact ⟨_,hy,by linarith only [hc,hq e]⟩

end Submission.Lib.CliffordScaleEnergy
