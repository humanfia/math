/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnalyticAssembly.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/AnalyticAssembly.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o103, branch x0379, commit 0d4e209c639bc053dd5d9470399f9563b10056cf.
Source: Submission/Obl/br3_critical_aspect_plane_certificate/Assembly.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticWedge

/-!
# The analytic assembly of the o103 certificate

Written by session x0379 (Mathlib only).  Given o079's statement
(`PlaneTheorem`) and the data `PlaneData` produced by the finite construction,
this file builds the bounded measurable rates, the potential, path and time
profile of the frozen certificate and proves all of its properties.

The rates are o079's trace fields of the profile, read through the clock
setting; the potential is the profile on the characteristic plane minus the
root level.  The weak derivatives come from o079 and the vanishing mean of a
derivative; the order-zero bounds and the last-rate inequality from o079's
measure identities; the closure inequalities from the rate rules at o079's
affine blow-ups; the wedge from `wedge_of_blowup`.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticCertificate

open MeasureTheory Filter Topology Set

namespace ClockSetting

variable {m : ℝ} (σ : ClockSetting m)

theorem eX_mem_cone : σ.eX ∈ σ.cone := by
  intro j k hjk
  have hk : k ≠ σ.ι 0 := by
    rw [Ne, σ.eq_first_iff]; exact σ.ne_first_of_mem_E hjk
  have hk' : σ.eX k.castSucc = 0 := by
    simp [ClockSetting.eX, Fin.castSucc_inj, hk]
  have hlast : σ.eX (Fin.last σ.n) = 0 := by
    simp [ClockSetting.eX, (σ.castSucc_first_ne_last).symm]
  have hj' : 0 ≤ σ.eX j.castSucc := by
    simp only [ClockSetting.eX, Pi.single_apply]
    split_ifs <;> norm_num
  rw [hk', hlast]
  linarith

theorem sum_eX (A : Fin σ.n → ℝ) (D : ℝ) :
    (∑ j, A j * σ.eX j.castSucc) + D * σ.eX (Fin.last σ.n) = A (σ.ι 0) := by
  have hlast : σ.eX (Fin.last σ.n) = 0 := by
    simp [ClockSetting.eX, (σ.castSucc_first_ne_last).symm]
  have hj : ∀ j, σ.eX j.castSucc = if j = σ.ι 0 then 1 else 0 := by
    intro j
    simp [ClockSetting.eX, Pi.single_apply, Fin.castSucc_inj]
  simp [hlast, hj]

end ClockSetting

theorem integrable_mul_fderiv {g : ℝ × ℝ → ℝ} (hg : Continuous g) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : ℝ × ℝ) :
    Integrable (fun q => g q * fderiv ℝ φ q v) := by
  have hcont : Continuous fun q => fderiv ℝ φ q v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsupp : HasCompactSupport fun q => fderiv ℝ φ q v :=
    (hc.fderiv (𝕜 := ℝ)).mono' (by
      intro q hq
      exact subset_tsupport _ (by
        intro h0
        apply hq
        simp [h0]))
  exact (hg.mul hcont).integrable_of_hasCompactSupport hsupp.mul_left

theorem integral_sub_const_mul_fderiv {g : ℝ × ℝ → ℝ} (hg : Continuous g) (τ : ℝ)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : ℝ × ℝ) :
    ∫ q, (g q - τ) * fderiv ℝ φ q v = ∫ q, g q * fderiv ℝ φ q v := by
  have h1 := integrable_mul_fderiv hg hφ hc v
  have h2 := integrable_mul_fderiv (continuous_const (y := τ)) hφ hc v
  have e : (fun q => (g q - τ) * fderiv ℝ φ q v) =
      fun q => g q * fderiv ℝ φ q v - τ * fderiv ℝ φ q v := by
    funext q; ring
  rw [e, integral_sub h1 h2, integral_const_mul, integral_fderiv_eq_zero hφ hc v]
  ring

/-- The analytic assembly: the certificate from the plane data and o079. -/
theorem certificate_of_planeData {γ β m : ℝ} (hm : 0 < m) (hplane : PlaneTheorem)
    (σ : ClockSetting m) (P : PlaneData γ β m σ) :
    ∃ (K : NNReal) (a : Fin 4 → (ℝ × ℝ) → ℝ) (D Φ : (ℝ × ℝ) → ℝ) (b S : ℝ → ℝ),
      Certificate γ β m (1 + m) (certClock m) strip K a D Φ b S := by
  classical
  obtain ⟨a', D, ν, μs, hs, ha_meas, hD_meas, ha_bd, hD_bd, _hν_symm, _hν_diag, hν_fin,
    hμ_fin, hweak, hs_pos, hs_lim, hblow⟩ :=
    hplane σ.n σ.two_le σ.c σ.mono σ.E σ.E_lt σ.d σ.d_nonneg P.K P.f P.lip σ.cone rfl
      σ.domain rfl strip rfl σ.plane rfl P.inc P.mix
  -- the certificate objects
  set a : Fin 4 → (ℝ × ℝ) → ℝ := fun j q => σ.ω j * a' (σ.ι j) q with ha
  set Φ : (ℝ × ℝ) → ℝ := fun q => P.f (σ.plane q) - P.τ with hΦ
  have hfP : Continuous fun q => P.f (σ.plane q) :=
    P.lip.continuous.comp σ.lipschitz_plane.continuous
  have hΦL : LipschitzWith (P.K * (1 + ∑ j, ‖σ.c j‖₊) + 0) Φ :=
    (P.lip.comp σ.lipschitz_plane).sub (LipschitzWith.const P.τ)
  set K : NNReal := P.K * (1 + ∑ j, ‖σ.c j‖₊) + 0 + P.Kp with hK
  have hsumA : ∀ q, ∑ j, a j q = ∑ k, a' k q := fun q => σ.sum_certRate (fun k => a' k q)
  have hsumC : ∀ q, ∑ j, certClock m j * a j q = ∑ k, σ.c k * a' k q :=
    fun q => σ.sum_clock_certRate (fun k => a' k q)
  refine ⟨K, a, D, Φ, P.b, P.S, ?_, ?_, ?_, ?_, hD_meas, ?_, ?_, ?_, P.b_range, P.deriv_ae,
    P.obstacle, P.contact, ?_, ?_⟩
  · exact hΦL.weaken (le_add_of_nonneg_right zero_le)
  · exact P.lip_b.weaken (le_add_of_nonneg_left zero_le)
  · exact P.lip_S.weaken (le_add_of_nonneg_left zero_le)
  · intro j
    exact measurable_const.mul (ha_meas _)
  · refine ⟨σ.d (Fin.last σ.n), fun q => ⟨fun j => ⟨?_, ?_⟩, hD_bd q⟩⟩
    · exact mul_nonneg (σ.weight_nonneg j) (ha_bd _ q).1
    · calc σ.ω j * a' (σ.ι j) q ≤ σ.ω j * σ.d (σ.ι j).castSucc :=
            mul_le_mul_of_nonneg_left (ha_bd _ q).2 (σ.weight_nonneg j)
        _ ≤ 1 := σ.weight_cap j
  · -- weak derivatives and the last-rate inequality
    intro φ hφ hc hW
    obtain ⟨h1, h2, h3, h4⟩ := hweak φ hφ hc hW
    refine ⟨?_, ?_, ?_⟩
    · rw [integral_sub_const_mul_fderiv hfP P.τ hφ hc, h1]
      simp_rw [hsumA]
    · rw [integral_sub_const_mul_fderiv hfP P.τ hφ hc, h2]
      simp_rw [hsumC]
    · intro hφ0
      have e3 : (fun q => a 3 q * fderiv ℝ φ q (-(1 + m), 1)) =
          fun q => a' (σ.ι 3) q * fderiv ℝ φ q (-σ.c (σ.ι 3), 1) := by
        funext q
        rw [σ.clock_last]
        simp [ha, σ.last_weight]
      rw [e3, h3 (σ.ι 3), h4]
      have hneg : ∑ k, (σ.c k - σ.c (σ.ι 3)) * ∫ q, φ q ∂ν (σ.ι 3) k ≤ 0 := by
        refine Finset.sum_nonpos fun k _ => ?_
        refine mul_nonpos_of_nonpos_of_nonneg ?_ (integral_nonneg hφ0)
        rw [σ.clock_last]
        linarith [σ.clock_le_last k]
      have hle : ∫ q, φ q ∂μs (σ.ι 3) ≤ ∑ j, ∫ q, φ q ∂μs j :=
        Finset.single_le_sum (f := fun j => ∫ q, φ q ∂μs j)
          (fun j _ => integral_nonneg hφ0) (Finset.mem_univ _)
      linarith
  · -- order-zero bounds
    intro Q hQ hQW
    refine ⟨∑ j, σ.ω j * ((μs (σ.ι j) Q).toReal +
        ∑ k, |σ.c k - σ.c (σ.ι j)| * (ν (σ.ι j) k Q).toReal) + ∑ k, (μs k Q).toReal, ?_⟩
    intro φ hφ hsub hφ1
    have hc : HasCompactSupport φ := hQ.of_isClosed_subset (isClosed_tsupport φ) hsub
    have hW : tsupport φ ⊆ strip := hsub.trans hQW
    obtain ⟨_, _, h3, h4⟩ := hweak φ hφ hc hW
    have hμb : ∀ k, |∫ q, φ q ∂μs k| ≤ (μs k Q).toReal := fun k =>
      abs_integral_le_of_tsupport (hμ_fin k Q hQ hQW) hφ1 hsub
    have hνb : ∀ j k, |∫ q, φ q ∂ν j k| ≤ (ν j k Q).toReal := fun j k =>
      abs_integral_le_of_tsupport (hν_fin j k Q hQ hQW) hφ1 hsub
    have hterm : ∀ j, 0 ≤ σ.ω j * ((μs (σ.ι j) Q).toReal +
        ∑ k, |σ.c k - σ.c (σ.ι j)| * (ν (σ.ι j) k Q).toReal) := fun j =>
      mul_nonneg (σ.weight_nonneg j) (add_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg))
    have hsumμ : 0 ≤ ∑ k, (μs k Q).toReal := Finset.sum_nonneg fun k _ => ENNReal.toReal_nonneg
    refine ⟨fun j => ?_, ?_⟩
    · have ej : (fun q => a j q * fderiv ℝ φ q (-certClock m j, 1)) =
          fun q => σ.ω j * (a' (σ.ι j) q * fderiv ℝ φ q (-σ.c (σ.ι j), 1)) := by
        funext q
        rw [σ.clock j]
        simp only [ha]
        ring
      rw [ej, integral_const_mul, h3 (σ.ι j), abs_mul, abs_of_nonneg (σ.weight_nonneg j)]
      have hin : |(∫ q, φ q ∂μs (σ.ι j)) + ∑ k, (σ.c k - σ.c (σ.ι j)) * ∫ q, φ q ∂ν (σ.ι j) k| ≤
          (μs (σ.ι j) Q).toReal + ∑ k, |σ.c k - σ.c (σ.ι j)| * (ν (σ.ι j) k Q).toReal := by
        refine (abs_add_le _ _).trans (add_le_add (hμb _) ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hνb _ _) (abs_nonneg _)
      calc σ.ω j * |(∫ q, φ q ∂μs (σ.ι j)) + ∑ k, (σ.c k - σ.c (σ.ι j)) * ∫ q, φ q ∂ν (σ.ι j) k|
          ≤ σ.ω j * ((μs (σ.ι j) Q).toReal +
              ∑ k, |σ.c k - σ.c (σ.ι j)| * (ν (σ.ι j) k Q).toReal) :=
            mul_le_mul_of_nonneg_left hin (σ.weight_nonneg j)
        _ ≤ ∑ j, σ.ω j * ((μs (σ.ι j) Q).toReal +
              ∑ k, |σ.c k - σ.c (σ.ι j)| * (ν (σ.ι j) k Q).toReal) :=
            Finset.single_le_sum (f := fun j => σ.ω j * ((μs (σ.ι j) Q).toReal +
              ∑ k, |σ.c k - σ.c (σ.ι j)| * (ν (σ.ι j) k Q).toReal))
              (fun j _ => hterm j) (Finset.mem_univ j)
        _ ≤ _ := le_add_of_nonneg_right hsumμ
    · rw [h4]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hμb k).trans ?_)
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hterm j)
  · -- closure inequalities
    filter_upwards [hblow, P.rates] with q hq1 hq2 h0 h1 x z s B F hx hz hsq hB hF
    have hbu : IsBlowup σ P.f (σ.plane q) (fun k => a' k q) (D q) :=
      ⟨hs, hs_pos, hs_lim, hq1⟩
    have := hq2 h0 h1 (fun k => a' k q) (D q) hbu x z B F hx hz hB hF
    rw [hsq]
    exact this
  · -- the wedge
    have hx : Measurable fun q => a 0 q := measurable_const.mul (ha_meas _)
    have hxb : ∀ q, 0 ≤ a 0 q ∧ a 0 q ≤ 1 := by
      intro q
      refine ⟨mul_nonneg (σ.weight_nonneg 0) (ha_bd _ q).1, ?_⟩
      calc σ.ω 0 * a' (σ.ι 0) q ≤ σ.ω 0 * σ.d (σ.ι 0).castSucc :=
            mul_le_mul_of_nonneg_left (ha_bd _ q).2 (σ.weight_nonneg 0)
        _ ≤ 1 := σ.weight_cap 0
    have hblowX : ∀ᵐ q ∂volume.restrict strip, ∃ hs : ℕ → ℝ, (∀ l, 0 < hs l) ∧
        Tendsto hs atTop (𝓝 0) ∧
        Tendsto (fun l => (P.f (σ.plane q + hs l • σ.eX) - P.f (σ.plane q)) / hs l) atTop
          (𝓝 (a 0 q)) := by
      filter_upwards [hblow] with q hq
      refine ⟨hs, hs_pos, hs_lim, ?_⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hq 1 (ε / 2) one_pos (half_pos hε))
      refine ⟨N, fun l hl => ?_⟩
      have := hN l hl σ.eX σ.eX_mem_cone (le_of_eq σ.norm_eX)
      rw [σ.sum_eX] at this
      rw [Real.dist_eq]
      have e0 : a 0 q = a' (σ.ι 0) q := by simp [ha, σ.first_weight]
      rw [e0]
      linarith
    exact wedge_of_blowup hm σ P.lip P.mix P.b hx hxb hblowX P.xgain

end Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticCertificate
