/-
Adapted from: here:o104
Contact-coordinate changes, strong local mean limits, and distributional jumps.
Written by session x0377 from the supplied Section 8 argument and Mathlib.
-/

import Mathlib

namespace Submission.Lib.BR3ContactJump

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped NNReal Topology

/-- A bounded measurable field is locally integrable on the plane. -/
theorem locallyIntegrable_of_bounded {g : ℝ × ℝ → ℝ} {M : ℝ}
    (hg : Measurable g) (hbound : ∀ q, |g q| ≤ M) : LocallyIntegrable g := by
  apply (memLp_top_of_bound hg.aestronglyMeasurable M
    (Filter.Eventually.of_forall (fun q => by simpa using hbound q))).locallyIntegrable le_top

open Filter Set MeasureTheory
open scoped Topology

noncomputable def twoSidedStep (a b r : ℝ) : ℝ := if r ≤ 0 then a else b

theorem measurable_twoSidedStep (a b : ℝ) : Measurable (twoSidedStep a b) := by
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem integrable_twoSidedStep_mul {f : ℝ → ℝ} (hf : Integrable f) (a b : ℝ) :
    Integrable (fun r => twoSidedStep a b r * f r) := by
  apply hf.bdd_mul (measurable_twoSidedStep a b).aestronglyMeasurable
  apply Eventually.of_forall
  intro r
  change |twoSidedStep a b r| ≤ max |a| |b|
  dsimp [twoSidedStep]
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The normal derivative of a two-sided constant field is its jump at the dividing line. -/
theorem integral_twoSidedStep_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hs : HasCompactSupport φ) (a b : ℝ) :
    (∫ r, twoSidedStep a b r * deriv φ r) = (a - b) * φ 0 := by
  have hd : Integrable (deriv φ) :=
    (hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hs.deriv
  have heq (r : ℝ) : twoSidedStep a b r * deriv φ r =
      (Iic (0 : ℝ)).piecewise (fun r => a * deriv φ r) (fun r => b * deriv φ r) r := by
    simp only [twoSidedStep, piecewise, mem_Iic, ite_mul]
  simp_rw [heq]
  rw [integral_piecewise measurableSet_Iic (hd.const_mul a).integrableOn
    (hd.const_mul b).integrableOn, compl_Iic, integral_const_mul, integral_const_mul,
    hs.integral_Iic_deriv_eq hφ, hs.integral_Ioi_deriv_eq hφ]
  ring

theorem integral_deriv_compact_eq_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hs : HasCompactSupport φ) : (∫ r, deriv φ r) = 0 := by
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun r => (hφ.differentiable one_ne_zero r).hasDerivAt)
    ((hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hs.deriv)
    (hφ.continuous.integrable_of_hasCompactSupport hs)

/-- A product test computes the jump coefficient in straightened coordinates. -/
theorem jump_of_tensor_test {χ ψ : ℝ → ℝ} {L p zM zP DM DP : ℝ}
    (hχ : ContDiff ℝ 1 χ) (hsχ : HasCompactSupport χ)
    (hψ : ContDiff ℝ 1 ψ) (hsψ : HasCompactSupport ψ)
    (hχ0 : 0 < χ 0) (hψint : 0 < ∫ t, ψ t)
    (hineq : (∫ q : ℝ × ℝ, twoSidedStep zM zP q.1 *
      ((p - L) * deriv χ q.1 * ψ q.2 + χ q.1 * deriv ψ q.2)) ≤
      ∫ q : ℝ × ℝ, twoSidedStep DM DP q.1 * (deriv χ q.1 * ψ q.2)) :
    (L - p) * (zP - zM) ≤ DM - DP := by
  have hχi : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hsχ
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hsψ
  have hdχi : Integrable (deriv χ) :=
    (hχ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hsχ.deriv
  have hdψi : Integrable (deriv ψ) :=
    (hψ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hsψ.deriv
  have hn (a b : ℝ) :
      (∫ q : ℝ × ℝ, (twoSidedStep a b q.1 * deriv χ q.1) * ψ q.2 ∂volume.prod volume) =
        (a - b) * χ 0 * ∫ t, ψ t := by
    rw [integral_prod_mul (fun r => twoSidedStep a b r * deriv χ r) ψ,
      integral_twoSidedStep_deriv hχ hsχ]
  have ht : (∫ q : ℝ × ℝ, (twoSidedStep zM zP q.1 * χ q.1) * deriv ψ q.2
      ∂volume.prod volume) = 0 := by
    rw [integral_prod_mul (fun r => twoSidedStep zM zP r * χ r) (deriv ψ),
      integral_deriv_compact_eq_zero hψ hsψ, mul_zero]
  have hl : (∫ q : ℝ × ℝ, twoSidedStep zM zP q.1 *
      ((p - L) * deriv χ q.1 * ψ q.2 + χ q.1 * deriv ψ q.2)) =
      (p - L) * ((zM - zP) * χ 0 * ∫ t, ψ t) := by
    have heq (q : ℝ × ℝ) : twoSidedStep zM zP q.1 *
        ((p - L) * deriv χ q.1 * ψ q.2 + χ q.1 * deriv ψ q.2) =
        (p - L) * ((twoSidedStep zM zP q.1 * deriv χ q.1) * ψ q.2) +
        (twoSidedStep zM zP q.1 * χ q.1) * deriv ψ q.2 := by ring
    simp_rw [heq]
    rw [Measure.volume_eq_prod, integral_add
      (((integrable_twoSidedStep_mul hdχi zM zP).mul_prod hψi).const_mul (p - L))
      ((integrable_twoSidedStep_mul hχi zM zP).mul_prod hdψi),
      integral_const_mul, hn, ht, add_zero]
  have hr : (∫ q : ℝ × ℝ, twoSidedStep DM DP q.1 * (deriv χ q.1 * ψ q.2)) =
      (DM - DP) * χ 0 * ∫ t, ψ t := by
    rw [Measure.volume_eq_prod]
    simpa only [mul_assoc] using hn DM DP
  rw [hl, hr] at hineq
  have hfact : ((L - p) * (zP - zM)) * (χ 0 * ∫ t, ψ t) ≤
      (DM - DP) * (χ 0 * ∫ t, ψ t) := by
    convert hineq using 1 <;> ring
  exact (mul_le_mul_iff_left₀ (mul_pos hχ0 hψint)).mp hfact

theorem tensor_fderiv {χ ψ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hψ : ContDiff ℝ 1 ψ)
    (q v : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => χ q.1 * ψ q.2) q v =
      deriv χ q.1 * v.1 * ψ q.2 + χ q.1 * deriv ψ q.2 * v.2 := by
  have h₁ := (hχ.differentiable one_ne_zero q.1).hasDerivAt.comp_hasFDerivAt q
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have h₂ := (hψ.differentiable one_ne_zero q.2).hasDerivAt.comp_hasFDerivAt q
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  change fderiv ℝ ((fun q : ℝ × ℝ => χ q.1) * (fun q : ℝ × ℝ => ψ q.2)) q v = _
  have hd := (h₁.mul h₂).fderiv
  simp only [Function.comp_def] at hd
  rw [hd]
  change χ q.1 * (deriv ψ q.2 * v.2) + ψ q.2 * (deriv χ q.1 * v.1) = _
  ring

theorem tensor_hasCompactSupport {χ ψ : ℝ → ℝ}
    (hχ : HasCompactSupport χ) (hψ : HasCompactSupport ψ) :
    HasCompactSupport (fun q : ℝ × ℝ => χ q.1 * ψ q.2) := by
  apply (hχ.prod hψ).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal
  · intro q hq
    have hne : χ q.1 * ψ q.2 ≠ 0 := hq
    exact ⟨subset_tsupport χ (mul_ne_zero_iff.mp hne).1,
      subset_tsupport ψ (mul_ne_zero_iff.mp hne).2⟩
  · exact hχ.isClosed.prod hψ.isClosed

/-- Distributional positivity for two-sided constant limits gives the exact z-D jump. -/
theorem jump_of_distribution_steps {L p zM zP DM DP : ℝ}
    (hweak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ q, 0 ≤ φ q) →
      (∫ q : ℝ × ℝ, twoSidedStep zM zP q.1 * fderiv ℝ φ q (p - L, 1)) ≤
      ∫ q : ℝ × ℝ, twoSidedStep DM DP q.1 * fderiv ℝ φ q (1, 0)) :
    (L - p) * (zP - zM) ≤ DM - DP := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ 1 (χ : ℝ → ℝ) := χ.contDiff
  have hsχ : HasCompactSupport (χ : ℝ → ℝ) := χ.hasCompactSupport
  have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ])
  have hχint : 0 < ∫ t : ℝ, χ t := by
    rw [integral_pos_iff_support_of_nonneg χ.nonneg'
      (χ.continuous.integrable_of_hasCompactSupport hsχ), χ.support_eq]
    exact Metric.measure_ball_pos volume _ χ.rOut_pos
  apply jump_of_tensor_test hχ hsχ hχ hsχ (by rw [hχ0]; norm_num) hχint
  have h := hweak (fun q => χ q.1 * χ q.2)
    ((hχ.comp contDiff_fst).mul (hχ.comp contDiff_snd))
    (tensor_hasCompactSupport hsχ hsχ) (fun q => mul_nonneg χ.nonneg χ.nonneg)
  have hv (q : ℝ × ℝ) : fderiv ℝ (fun q : ℝ × ℝ => χ q.1 * χ q.2) q (p - L, 1) =
      (p - L) * deriv (χ : ℝ → ℝ) q.1 * χ q.2 + χ q.1 * deriv (χ : ℝ → ℝ) q.2 := by
    rw [tensor_fderiv hχ hχ]
    dsimp
    ring
  have hn (q : ℝ × ℝ) : fderiv ℝ (fun q : ℝ × ℝ => χ q.1 * χ q.2) q (1, 0) =
      deriv (χ : ℝ → ℝ) q.1 * χ q.2 := by
    rw [tensor_fderiv hχ hχ]
    simp
  simpa only [hv, hn] using h

open Filter Set MeasureTheory MeasureTheory.Measure

/-- Normal coordinate first, contact time second. -/
noncomputable def tangentShear (p : ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun q := (q.1 - p * q.2, q.2)
  invFun q := (q.1 + p * q.2, q.2)
  left_inv q := by
    ext <;> dsimp
    ring
  right_inv q := by
    ext <;> dsimp
    ring
  map_add' q r := by
    ext <;> dsimp
    ring
  map_smul' c q := by
    ext <;> dsimp
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The straightening shear preserves area. -/
theorem tangentShear_measurePreserving (p : ℝ) :
    MeasurePreserving (tangentShear p) volume volume := by
  have hv : MeasurePreserving (fun q : ℝ × ℝ => (q.1, q.2 - p * q.1))
      (volume.prod volume) (volume.prod volume) := by
    apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun t r : ℝ => r - p * t) (by fun_prop)
    exact Eventually.of_forall fun t => by
      simpa only [sub_eq_add_neg] using (measurePreserving_add_right volume (-(p * t))).map_eq
  have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      (volume.prod volume) (volume.prod volume) := measurePreserving_swap
  have h := hswap.comp (hv.comp hswap)
  change MeasurePreserving (fun q : ℝ × ℝ => (q.1 - p * q.2, q.2))
    (volume.prod volume) (volume.prod volume)
  exact h

/-- Affine blowup coordinates preserve all almost everywhere plane statements. -/
theorem affineCoordinates_quasiMeasurePreserving (q₀ : ℝ × ℝ) (p : ℝ) {h : ℝ} (hh : h ≠ 0) :
    QuasiMeasurePreserving (fun q : ℝ × ℝ => q₀ + h • tangentShear p q) volume volume := by
  have hJ := (tangentShear_measurePreserving p).quasiMeasurePreserving
  have hscale := (quasiMeasurePreserving_smul (volume : Measure (ℝ × ℝ)) hh).comp hJ
  have htranslate := (measurePreserving_add_left volume q₀).quasiMeasurePreserving.comp hscale
  exact htranslate

open Filter Set MeasureTheory
open scoped NNReal Topology

/-- Strong mean convergence controls every bounded test pairing. -/
theorem integral_mul_tendsto_of_abs_sub {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {l : Filter ι} {g : ι → α → ℝ} {g₀ ψ : α → ℝ} {M : ℝ}
    (hg : ∀ i, Integrable (g i) μ) (hg₀ : Integrable g₀ μ)
    (hψ : AEStronglyMeasurable ψ μ) (hbound : ∀ᵐ x ∂μ, |ψ x| ≤ M)
    (hlim : Tendsto (fun i => ∫ x, |g i x - g₀ x| ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ψ x * g i x ∂μ) l (𝓝 (∫ x, ψ x * g₀ x ∂μ)) := by
  have hψ' : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ M := by simpa using hbound
  have hi (i : ι) := (hg i).bdd_mul hψ hψ'
  have hi₀ := hg₀.bdd_mul hψ hψ'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa using hlim.const_mul M)
  intro i
  rw [← integral_sub (hi i) hi₀]
  calc
    _ ≤ ∫ x, ‖ψ x * g i x - ψ x * g₀ x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, M * |g i x - g₀ x| ∂μ := by
      apply integral_mono_ae ((hi i).sub hi₀).norm (((hg i).sub hg₀).abs.const_mul M)
      filter_upwards [hbound] with x hx
      change ‖ψ x * g i x - ψ x * g₀ x‖ ≤ M * |g i x - g₀ x|
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    _ = _ := integral_const_mul _ _

/-- Strong convergence on compacts passes every continuous compactly supported pairing. -/
theorem compact_pairing_tendsto {ι : Type*} {l : Filter ι}
    {g : ι → (ℝ × ℝ) → ℝ} {g₀ ψ : (ℝ × ℝ) → ℝ}
    (hg : ∀ i, LocallyIntegrable (g i)) (hg₀ : LocallyIntegrable g₀)
    (hψ : Continuous ψ) (hs : HasCompactSupport ψ)
    (hlim : ∀ Q : Set (ℝ × ℝ), IsCompact Q →
      Tendsto (fun i => ∫ q in Q, |g i q - g₀ q|) l (𝓝 0)) :
    Tendsto (fun i => ∫ q, g i q * ψ q) l (𝓝 (∫ q, g₀ q * ψ q)) := by
  obtain ⟨M, hM⟩ := (hs.image hψ.abs).bddAbove
  have hbound : ∀ᵐ q ∂volume.restrict (tsupport ψ), |ψ q| ≤ M := by
    filter_upwards [ae_restrict_mem hs.measurableSet] with q hq
    exact hM ⟨q, hq, rfl⟩
  have hpair := integral_mul_tendsto_of_abs_sub
    (fun i => (hg i).integrableOn_isCompact hs) (hg₀.integrableOn_isCompact hs)
    hψ.aestronglyMeasurable hbound (hlim _ hs)
  have hrestrict (G : (ℝ × ℝ) → ℝ) :
      (∫ q in tsupport ψ, ψ q * G q) = ∫ q, ψ q * G q := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro q hq
    rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
  simp only [hrestrict] at hpair
  simpa only [mul_comm] using hpair

/-- A distributional inequality survives strong local mean limits. Compact tests
need only become admissible eventually in a rescaled strip. -/
theorem weak_inequality_of_L1 {ι : Type*} {l : Filter ι} [l.NeBot]
    {z D : ι → (ℝ × ℝ) → ℝ} {z₀ D₀ : (ℝ × ℝ) → ℝ}
    (hz : ∀ i, LocallyIntegrable (z i)) (hD : ∀ i, LocallyIntegrable (D i))
    (hz₀ : LocallyIntegrable z₀) (hD₀ : LocallyIntegrable D₀)
    (hzlim : ∀ Q : Set (ℝ × ℝ), IsCompact Q →
      Tendsto (fun i => ∫ q in Q, |z i q - z₀ q|) l (𝓝 0))
    (hDlim : ∀ Q : Set (ℝ × ℝ), IsCompact Q →
      Tendsto (fun i => ∫ q in Q, |D i q - D₀ q|) l (𝓝 0))
    (v w : ℝ × ℝ)
    (hineq : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ q, 0 ≤ φ q) → ∀ᶠ i in l,
      (∫ q, z i q * fderiv ℝ φ q v) ≤ ∫ q, D i q * fderiv ℝ φ q w) :
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ q, 0 ≤ φ q) →
      (∫ q, z₀ q * fderiv ℝ φ q v) ≤ ∫ q, D₀ q * fderiv ℝ φ q w := by
  intro φ hφ hs hnonneg
  have hcompact (v : ℝ × ℝ) : HasCompactSupport (fun q => fderiv ℝ φ q v) := by
    exact (hs.fderiv ℝ).comp_left (g := fun T : (ℝ × ℝ) →L[ℝ] ℝ => T v) rfl
  have hleft := compact_pairing_tendsto hz hz₀
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hcompact v) hzlim (ψ := fun q => fderiv ℝ φ q v)
  have hright := compact_pairing_tendsto hD hD₀
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hcompact w) hDlim (ψ := fun q => fderiv ℝ φ q w)
  exact le_of_tendsto_of_tendsto hleft hright (hineq φ hφ hs hnonneg)

open Filter Set MeasureTheory
open scoped Topology

theorem locallyIntegrable_step_plane (a b : ℝ) :
    LocallyIntegrable (fun q : ℝ × ℝ => twoSidedStep a b q.1) := by
  apply locallyIntegrable_of_bounded ((measurable_twoSidedStep a b).comp measurable_fst)
  intro q
  change |twoSidedStep a b q.1| ≤ max |a| |b|
  dsimp [twoSidedStep]
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Strong step limits of a rescaled distributional inequality obey the required jump. -/
theorem jump_of_L1_steps {ι : Type*} {l : Filter ι} [l.NeBot]
    {z D : ι → (ℝ × ℝ) → ℝ} {L p zM zP DM DP : ℝ}
    (hz : ∀ i, LocallyIntegrable (z i)) (hD : ∀ i, LocallyIntegrable (D i))
    (hzlim : ∀ Q : Set (ℝ × ℝ), IsCompact Q →
      Tendsto (fun i => ∫ q in Q, |z i q - twoSidedStep zM zP q.1|) l (𝓝 0))
    (hDlim : ∀ Q : Set (ℝ × ℝ), IsCompact Q →
      Tendsto (fun i => ∫ q in Q, |D i q - twoSidedStep DM DP q.1|) l (𝓝 0))
    (hineq : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ q, 0 ≤ φ q) → ∀ᶠ i in l,
      (∫ q, z i q * fderiv ℝ φ q (p - L, 1)) ≤ ∫ q, D i q * fderiv ℝ φ q (1, 0)) :
    (L - p) * (zP - zM) ≤ DM - DP := by
  apply jump_of_distribution_steps
  exact weak_inequality_of_L1 hz hD (locallyIntegrable_step_plane zM zP)
    (locallyIntegrable_step_plane DM DP) hzlim hDlim (p - L, 1) (1, 0) hineq

end Submission.Lib.BR3ContactJump
