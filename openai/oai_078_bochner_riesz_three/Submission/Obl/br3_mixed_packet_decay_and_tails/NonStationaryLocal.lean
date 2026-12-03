/- Adapted from this LOT tree, o083 session x0307, commit 82e536d,
   Submission/Obl/br3_intermediate_packet_decomposition/NonStationaryLocal.lean. Original attributions are retained below. -/
import Mathlib
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.NonStationary

/-!
Adapted from session x0099, root branch x0099, commit 4874a23,
Submission/Obl/Root/NonStationaryLocal.lean, developed in this LOT tree.

# Non-stationary phase with hypotheses near the support only

The same estimate as `NonStationary.norm_integral_phaseExp_mul_le`, but the lower bound
`1 ≤ ∂ₑθ` and the bounds on the derivatives of order at least two of the phase are only assumed
on an open set `U` containing the support of the amplitude. This is needed for the mixed Gram
entries of the packet decomposition, whose phases grow away from the window.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff Nat

namespace Submission.Obl.br3_mixed_packet_decay_and_tails.NonStationaryLocal

open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.NonStationary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

theorem contDiffOn_recipSlope {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {e : E}
    (hslope : ∀ z ∈ U, 1 ≤ fderiv ℝ θ z e) : ContDiffOn ℝ ∞ (recipSlope θ e) U :=
  (contDiff_slope hθ e).contDiffOn.inv fun z hz => by linarith [hslope z hz]

theorem contDiffOn_recipSlope_complex {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {e : E}
    (hslope : ∀ z ∈ U, 1 ≤ fderiv ℝ θ z e) :
    ContDiffOn ℝ ∞ (fun y => (recipSlope θ e y : ℂ)) U :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_recipSlope hθ hslope)

/-- Bounds on the derivatives of the reciprocal slope at points of `U`. -/
theorem norm_iteratedFDeriv_recipSlope_le (hU : IsOpen U) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ)
    {e : E} (he : ‖e‖ ≤ 1) (hslope : ∀ z ∈ U, 1 ≤ fderiv ℝ θ z e) {K : ℕ → ℝ}
    (hK : ∀ k z, 2 ≤ k → z ∈ U → ‖iteratedFDeriv ℝ k θ z‖ ≤ K k) (n : ℕ) {z : E} (hz : z ∈ U) :
    ‖iteratedFDeriv ℝ n (recipSlope θ e) z‖ ≤ n ! * n ! * slopeConst K n ^ n := by
  rw [← iteratedFDerivWithin_of_isOpen n hU hz]
  have hinv : ContDiffOn ℝ ∞ (fun x : ℝ => x⁻¹) (Ici 1) := by
    intro x hx
    exact (contDiffAt_inv ℝ (by simp at hx; positivity)).contDiffWithinAt
  have hmaps : MapsTo (fun z => fderiv ℝ θ z e) U (Ici 1) := fun z hz => hslope z hz
  have h := norm_iteratedFDerivWithin_comp_le (n := n) (N := ∞) hinv
    (contDiff_slope hθ e).contDiffOn (by exact_mod_cast le_top) (uniqueDiffOn_Ici 1)
    hU.uniqueDiffOn hmaps hz (C := n !) (D := slopeConst K n)
    (fun i hi => (norm_iteratedFDerivWithin_inv_le i (hslope z hz)).trans
      (by exact_mod_cast Nat.factorial_le hi))
    (fun i hi1 hin => by
      rw [iteratedFDerivWithin_of_isOpen i hU hz]
      have h1 := norm_iteratedFDeriv_fderiv_apply_le_real hθ e i z
      have h2 := hK (i + 1) z (by omega) hz
      have h3 : K (i + 1) ≤ slopeConst K n := by
        refine (le_abs_self _).trans ((?_ : |K (i + 1)| ≤ _).trans (le_max_right _ _))
        exact Finset.single_le_sum (f := fun j => |K j|) (fun j _ => abs_nonneg _)
          (Finset.mem_range.mpr (by omega))
      have h4 : slopeConst K n ≤ slopeConst K n ^ i :=
        le_self_pow₀ (one_le_slopeConst K n) (by omega)
      calc ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ θ y e) z‖
          ≤ ‖e‖ * ‖iteratedFDeriv ℝ (i + 1) θ z‖ := h1
        _ ≤ 1 * K (i + 1) := mul_le_mul he h2 (norm_nonneg _) zero_le_one
        _ ≤ slopeConst K n ^ i := by linarith)
  exact h

theorem norm_iteratedFDeriv_recipSlope_complex_le (hU : IsOpen U) {θ : E → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {e : E} (he : ‖e‖ ≤ 1) (hslope : ∀ z ∈ U, 1 ≤ fderiv ℝ θ z e)
    {K : ℕ → ℝ} (hK : ∀ k z, 2 ≤ k → z ∈ U → ‖iteratedFDeriv ℝ k θ z‖ ≤ K k) (n : ℕ) {z : E}
    (hz : z ∈ U) :
    ‖iteratedFDeriv ℝ n (fun y => (recipSlope θ e y : ℂ)) z‖ ≤ recipConst K n := by
  have hat : ContDiffAt ℝ ∞ (recipSlope θ e) z :=
    (contDiffOn_recipSlope hθ hslope).contDiffAt (hU.mem_nhds hz)
  have h := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := recipSlope θ e) (x := z)
    (i := n) hat (by exact_mod_cast le_top)
  have heq : (⇑Complex.ofRealLI ∘ recipSlope θ e) = fun y => (recipSlope θ e y : ℂ) := by
    ext y; simp
  rw [heq] at h
  rw [h]
  exact norm_iteratedFDeriv_recipSlope_le hU hθ he hslope hK n hz

/-- The product of an amplitude supported in `U` with the reciprocal slope is smooth. -/
theorem contDiff_mul_recipSlope (hU : IsOpen U) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {e : E}
    (hslope : ∀ z ∈ U, 1 ≤ fderiv ℝ θ z e) {g : E → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgU : tsupport g ⊆ U) : ContDiff ℝ ∞ (fun y => g y * (recipSlope θ e y : ℂ)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ U
  · exact hg.contDiffAt.mul ((contDiffOn_recipSlope_complex hθ hslope).contDiffAt
      (hU.mem_nhds hz))
  · have hz' : z ∉ tsupport g := fun h => hz (hgU h)
    have hev : (fun y => g y * (recipSlope θ e y : ℂ)) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz'] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Leibniz bound for the product at points of `U`. -/
theorem norm_iteratedFDeriv_mul_recipSlope_le (hU : IsOpen U) {θ : E → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {e : E} (he : ‖e‖ ≤ 1) (hslope : ∀ z ∈ U, 1 ≤ fderiv ℝ θ z e)
    {K : ℕ → ℝ} (hK : ∀ k z, 2 ≤ k → z ∈ U → ‖iteratedFDeriv ℝ k θ z‖ ≤ K k) {g : E → ℂ}
    (hg : ContDiff ℝ ∞ g) (n : ℕ) {z : E} (hz : z ∈ U) :
    ‖iteratedFDeriv ℝ n (fun y => g y * (recipSlope θ e y : ℂ)) z‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i g z‖ *
        recipConst K (n - i) := by
  rw [← iteratedFDerivWithin_of_isOpen n hU hz]
  have h := norm_iteratedFDerivWithin_mul_le hg.contDiffOn
    (contDiffOn_recipSlope_complex hθ hslope) hU.uniqueDiffOn hz (n := n)
    (by exact_mod_cast le_top)
  refine h.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [iteratedFDerivWithin_of_isOpen i hU hz, iteratedFDerivWithin_of_isOpen (n - i) hU hz]
  exact mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_recipSlope_complex_le hU hθ he hslope hK (n - i) hz)
    (mul_nonneg (by positivity) (norm_nonneg _))

theorem contDiff_ibpOp (hU : IsOpen U) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {e : E}
    (hslope : ∀ z ∈ U, 1 ≤ fderiv ℝ θ z e) {g : E → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgU : tsupport g ⊆ U) : ContDiff ℝ ∞ (ibpOp θ e g) :=
  ((contDiff_mul_recipSlope hU hθ hslope hg hgU).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiff_const

/-- Derivative bounds for one integration-by-parts step, at points of `U`. -/
theorem norm_iteratedFDeriv_ibpOp_le (hU : IsOpen U) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {e : E}
    (he : ‖e‖ ≤ 1) (hslope : ∀ z ∈ U, 1 ≤ fderiv ℝ θ z e) {K : ℕ → ℝ}
    (hK : ∀ k z, 2 ≤ k → z ∈ U → ‖iteratedFDeriv ℝ k θ z‖ ≤ K k) {g : E → ℂ}
    (hg : ContDiff ℝ ∞ g) (hgU : tsupport g ⊆ U) {B : ℕ → ℝ}
    (hB : ∀ k z, z ∈ U → ‖iteratedFDeriv ℝ k g z‖ ≤ B k) (k : ℕ) {z : E} (hz : z ∈ U) :
    ‖iteratedFDeriv ℝ k (ibpOp θ e g) z‖ ≤
      ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) * B i * recipConst K (k + 1 - i) := by
  have hp := contDiff_mul_recipSlope hU hθ hslope hg hgU
  have h1 := norm_iteratedFDeriv_fderiv_apply_le hp e k z
  have h2 := norm_iteratedFDeriv_mul_recipSlope_le hU hθ he hslope hK hg (k + 1) hz
  calc ‖iteratedFDeriv ℝ k (ibpOp θ e g) z‖
      ≤ ‖e‖ * ‖iteratedFDeriv ℝ (k + 1) (fun y => g y * (recipSlope θ e y : ℂ)) z‖ := h1
    _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) (fun y => g y * (recipSlope θ e y : ℂ)) z‖ :=
        mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ ≤ ∑ i ∈ Finset.range (k + 1 + 1), ((k + 1).choose i : ℝ) * ‖iteratedFDeriv ℝ i g z‖ *
          recipConst K (k + 1 - i) := by rw [one_mul]; exact h2
    _ ≤ ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) * B i * recipConst K (k + 1 - i) := by
        apply Finset.sum_le_sum
        intro i _
        have hrc : 0 ≤ recipConst K (k + 1 - i) := by
          unfold recipConst
          exact mul_nonneg (by positivity)
            (pow_nonneg (le_trans zero_le_one (one_le_slopeConst K _)) _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hB i z hz) (by positivity)) hrc

theorem contDiff_ibpIter (hU : IsOpen U) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {e : E}
    (hslope : ∀ z ∈ U, 1 ≤ fderiv ℝ θ z e) {g : E → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgU : tsupport g ⊆ U) (m : ℕ) : ContDiff ℝ ∞ (ibpIter θ e m g) := by
  induction m with
  | zero => simpa [ibpIter] using hg
  | succ m ih =>
    rw [ibpIter_succ]
    exact contDiff_ibpOp hU hθ hslope ih ((tsupport_ibpIter_subset θ e g m).trans hgU)

/-- Uniform bounds for all derivatives of the iterated operator, at points of `U`. -/
theorem exists_bound_ibpIter (K B : ℕ → ℝ) (m : ℕ) :
    ∃ C : ℕ → ℝ, ∀ (U : Set E) (θ : E → ℝ) (e : E) (g : E → ℂ), IsOpen U → ContDiff ℝ ∞ θ →
      ‖e‖ ≤ 1 → (∀ z ∈ U, 1 ≤ fderiv ℝ θ z e) →
      (∀ k z, 2 ≤ k → z ∈ U → ‖iteratedFDeriv ℝ k θ z‖ ≤ K k) →
      ContDiff ℝ ∞ g → tsupport g ⊆ U → (∀ k z, z ∈ U → ‖iteratedFDeriv ℝ k g z‖ ≤ B k) →
      ∀ k z, z ∈ U → ‖iteratedFDeriv ℝ k (ibpIter θ e m g) z‖ ≤ C k := by
  induction m with
  | zero => exact ⟨B, fun U θ e g _ _ _ _ _ _ _ hB k z hz => by simpa [ibpIter] using hB k z hz⟩
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨fun k => ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) * C i *
      recipConst K (k + 1 - i), fun U θ e g hU hθ he hslope hK hg hgU hB k z hz => ?_⟩
    rw [ibpIter_succ]
    exact norm_iteratedFDeriv_ibpOp_le hU hθ he hslope hK (contDiff_ibpIter hU hθ hslope hg hgU m)
      ((tsupport_ibpIter_subset θ e g m).trans hgU) (hC U θ e g hU hθ he hslope hK hg hgU hB) k hz

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- One integration by parts along `e`, local version. -/
theorem integral_phaseExp_mul_eq (hU : IsOpen U) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {e : E}
    (hslope : ∀ z ∈ U, 1 ≤ fderiv ℝ θ z e) {g : E → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgs : HasCompactSupport g) (hgU : tsupport g ⊆ U) {lam : ℝ} (hlam : lam ≠ 0) :
    ∫ z, phaseExp lam θ z * g z ∂μ =
      (Complex.I / lam) * ∫ z, phaseExp lam θ z * ibpOp θ e g z ∂μ := by
  set G : E → ℂ := fun y => g y * (recipSlope θ e y : ℂ) with hG
  have hGc : ContDiff ℝ ∞ G := contDiff_mul_recipSlope hU hθ hslope hg hgU
  have hGs : HasCompactSupport G := hgs.mul_right
  have hf : ContDiff ℝ ∞ (phaseExp lam θ) := contDiff_phaseExp lam hθ
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
    (f := phaseExp lam θ) (g := G) (v := e) ?_ ?_ ?_
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hGc.differentiable (by simp) x)
  rotate_left
  · apply Continuous.integrable_of_hasCompactSupport
    · exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul hGc.continuous
    · exact hGs.mul_left
  · apply Continuous.integrable_of_hasCompactSupport
    · exact hf.continuous.mul ((hGc.continuous_fderiv (by simp)).clm_apply continuous_const)
    · exact (hGs.fderiv_apply ℝ e).mul_left
  · exact (hf.continuous.mul hGc.continuous).integrable_of_hasCompactSupport hGs.mul_left
  have hleft : (fun z => phaseExp lam θ z * fderiv ℝ G z e) =
      fun z => phaseExp lam θ z * ibpOp θ e g z := by
    ext z; simp [ibpOp, G]
  have hright : (fun z => fderiv ℝ (phaseExp lam θ) z e * G z) =
      fun z => (Complex.I * lam) * (phaseExp lam θ z * g z) := by
    ext z
    rw [fderiv_phaseExp_apply lam hθ z e]
    by_cases hz : z ∈ U
    · have hs : (fderiv ℝ θ z e) ≠ 0 := by linarith [hslope z hz]
      have hsC : ((fderiv ℝ θ z e : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
      simp only [G, recipSlope]
      push_cast
      field_simp
    · have hz' : g z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hgU h)
      simp [G, hz']
  rw [hleft, hright, integral_const_mul] at hibp
  rw [hibp]
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  set X := ∫ z, phaseExp lam θ z * g z ∂μ
  rw [show Complex.I / (lam : ℂ) * -(Complex.I * lam * X) =
      -(Complex.I * Complex.I) * ((lam : ℂ) / lam) * X by ring, Complex.I_mul_I, div_self hlamC]
  ring

theorem integral_phaseExp_mul_eq_iter (hU : IsOpen U) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {e : E}
    (hslope : ∀ z ∈ U, 1 ≤ fderiv ℝ θ z e) {g : E → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgs : HasCompactSupport g) (hgU : tsupport g ⊆ U) {lam : ℝ} (hlam : lam ≠ 0) (M : ℕ) :
    ∫ z, phaseExp lam θ z * g z ∂μ =
      (Complex.I / lam) ^ M * ∫ z, phaseExp lam θ z * ibpIter θ e M g z ∂μ := by
  induction M with
  | zero => simp [ibpIter]
  | succ M ih =>
    rw [ih, integral_phaseExp_mul_eq μ hU hθ hslope (contDiff_ibpIter hU hθ hslope hg hgU M)
      (hgs.mono' ((subset_tsupport _).trans (tsupport_ibpIter_subset θ e g M)))
      ((tsupport_ibpIter_subset θ e g M).trans hgU) hlam, ← ibpIter_succ, pow_succ]
    ring

/-- **Non-stationary phase with hypotheses on a neighbourhood of the support.** -/
theorem norm_integral_phaseExp_mul_le (K B : ℕ → ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set E) (θ : E → ℝ) (e : E) (a : E → ℂ), IsOpen U →
      ContDiff ℝ ∞ θ → ‖e‖ ≤ 1 → (∀ z ∈ U, 1 ≤ fderiv ℝ θ z e) →
      (∀ k z, 2 ≤ k → z ∈ U → ‖iteratedFDeriv ℝ k θ z‖ ≤ K k) →
      ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ U →
      (∀ k z, z ∈ U → ‖iteratedFDeriv ℝ k a z‖ ≤ B k) →
      ∀ lam : ℝ, lam ≠ 0 →
        ‖∫ z, phaseExp lam θ z * a z ∂μ‖ ≤ C * μ.real (tsupport a) * (|lam|⁻¹) ^ M := by
  obtain ⟨Cb, hCb⟩ := exists_bound_ibpIter (E := E) K B M
  refine ⟨max (Cb 0) 0, le_max_right _ _,
    fun U θ e a hU hθ he hslope hK ha has haU hB lam hlam => ?_⟩
  rw [integral_phaseExp_mul_eq_iter μ hU hθ hslope ha has haU hlam M, norm_mul]
  have hsupp : ∀ z ∉ tsupport a, phaseExp lam θ z * ibpIter θ e M a z = 0 := by
    intro z hz
    have : z ∉ tsupport (ibpIter θ e M a) := fun h => hz (tsupport_ibpIter_subset θ e a M h)
    simp [image_eq_zero_of_notMem_tsupport this]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hfin : μ (tsupport a) < ⊤ := has.isCompact.measure_lt_top
  have hbound : ∀ z ∈ tsupport a, ‖phaseExp lam θ z * ibpIter θ e M a z‖ ≤ max (Cb 0) 0 := by
    intro z hz
    rw [norm_mul, norm_phaseExp, one_mul]
    have h0 := hCb U θ e a hU hθ he hslope hK ha haU hB 0 z (haU hz)
    rw [norm_iteratedFDeriv_zero] at h0
    exact h0.trans (le_max_left _ _)
  have hint := norm_setIntegral_le_of_norm_le_const hfin hbound
  have hI : ‖(Complex.I / lam) ^ M‖ = (|lam|⁻¹) ^ M := by
    rw [norm_pow, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_div]
  rw [hI]
  calc (|lam|⁻¹) ^ M * ‖∫ z in tsupport a, phaseExp lam θ z * ibpIter θ e M a z ∂μ‖
      ≤ (|lam|⁻¹) ^ M * (max (Cb 0) 0 * μ.real (tsupport a)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = max (Cb 0) 0 * μ.real (tsupport a) * (|lam|⁻¹) ^ M := by ring

end Submission.Obl.br3_mixed_packet_decay_and_tails.NonStationaryLocal
