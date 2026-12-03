import Mathlib

/-!
Adapted from session x0099, root branch x0099, commit 5fb5ede,
Submission/Lib/BR3GramDecay/NonStationary.lean. Developed in this LOT tree.

# Non-stationary phase along a fixed direction

Let `θ` be a smooth real phase on a finite-dimensional real space whose derivative in a fixed
direction `e` is at least one, and whose derivatives of order at least two are bounded. Then the
oscillatory integral `∫ exp (i λ θ) a` of a smooth compactly supported amplitude `a` with bounded
derivatives is `O(|λ|⁻ᴹ)` for every `M`, uniformly over these classes. The proof integrates by
parts `M` times along `e`, with the operator `g ↦ ∂ₑ (g / ∂ₑ θ)`.

This is the analytic input of the packet Gram decay (Lemma 9.2 of the supplied paper).
-/

open MeasureTheory
open scoped ContDiff Nat

namespace Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.NonStationary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The reciprocal of the derivative of the phase in the direction `e`. -/
noncomputable def recipSlope (θ : E → ℝ) (e : E) (z : E) : ℝ := (fderiv ℝ θ z e)⁻¹

/-- One integration-by-parts step: `g ↦ ∂ₑ (g / ∂ₑ θ)`. -/
noncomputable def ibpOp (θ : E → ℝ) (e : E) (g : E → ℂ) (z : E) : ℂ :=
  fderiv ℝ (fun y => g y * (recipSlope θ e y : ℂ)) z e

/-- The directional derivative of a smooth phase is smooth. -/
theorem contDiff_slope {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (e : E) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ θ z e) :=
  (hθ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_recipSlope {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {e : E}
    (hslope : ∀ z, 1 ≤ fderiv ℝ θ z e) : ContDiff ℝ ∞ (recipSlope θ e) := by
  unfold recipSlope
  exact (contDiff_slope hθ e).inv fun z => by linarith [hslope z]

/-- Norm of the evaluation map at `e`. -/
theorem norm_apply_clm_le (e : E) :
    ‖ContinuousLinearMap.apply ℝ ℂ e‖ ≤ ‖e‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg e) fun L => by
    simpa [mul_comm] using L.le_opNorm e

theorem norm_apply_clm_le_real (e : E) :
    ‖ContinuousLinearMap.apply ℝ ℝ e‖ ≤ ‖e‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg e) fun L => by
    simpa [mul_comm] using L.le_opNorm e

/-- Derivatives of `z ↦ (fderiv F z) e` are bounded by those of `F` of one higher order. -/
theorem norm_iteratedFDeriv_fderiv_apply_le {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (e : E) (k : ℕ)
    (z : E) :
    ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ F y e) z‖ ≤
      ‖e‖ * ‖iteratedFDeriv ℝ (k + 1) F z‖ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (m := ∞) (by simp)
  have h := (ContinuousLinearMap.apply ℝ ℂ e).norm_iteratedFDeriv_comp_left
    (f := fderiv ℝ F) (x := z) (n := k) hd.contDiffAt (by exact_mod_cast le_top)
  have heq : (⇑(ContinuousLinearMap.apply ℝ ℂ e) ∘ fderiv ℝ F) = fun y => fderiv ℝ F y e := by
    ext y; simp
  rw [heq, norm_iteratedFDeriv_fderiv] at h
  exact h.trans (mul_le_mul_of_nonneg_right (norm_apply_clm_le e) (norm_nonneg _))

/-- Same estimate for real-valued functions. -/
theorem norm_iteratedFDeriv_fderiv_apply_le_real {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (e : E)
    (k : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ F y e) z‖ ≤
      ‖e‖ * ‖iteratedFDeriv ℝ (k + 1) F z‖ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (m := ∞) (by simp)
  have h := (ContinuousLinearMap.apply ℝ ℝ e).norm_iteratedFDeriv_comp_left
    (f := fderiv ℝ F) (x := z) (n := k) hd.contDiffAt (by exact_mod_cast le_top)
  have heq : (⇑(ContinuousLinearMap.apply ℝ ℝ e) ∘ fderiv ℝ F) = fun y => fderiv ℝ F y e := by
    ext y; simp
  rw [heq, norm_iteratedFDeriv_fderiv] at h
  exact h.trans (mul_le_mul_of_nonneg_right (norm_apply_clm_le_real e) (norm_nonneg _))

/-- Derivatives of the inverse function on `[1, ∞)`. -/
theorem norm_iteratedFDerivWithin_inv_le (i : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    ‖iteratedFDerivWithin ℝ i (fun x : ℝ => x⁻¹) (Set.Ici 1) y‖ ≤ i ! := by
  have hy0 : y ≠ 0 := by positivity
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici 1)
    ((contDiffAt_inv ℝ hy0).of_le le_top) hy,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
  have h : deriv^[i] (fun x : ℝ => x⁻¹) y = (-1) ^ i * i ! * y ^ (-1 - i : ℤ) :=
    iter_deriv_inv i y
  rw [h, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_natCast]
  have hpos : 0 < y := by linarith
  have : ‖y ^ (-1 - (i : ℤ))‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (zpow_pos hpos _)]
    exact zpow_le_one_of_nonpos₀ hy (by omega)
  calc (i ! : ℝ) * ‖y ^ (-1 - (i : ℤ))‖ ≤ (i ! : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = i ! := mul_one _

/-- The constant controlling derivatives of the slope up to order `n`. -/
noncomputable def slopeConst (K : ℕ → ℝ) (n : ℕ) : ℝ :=
  max 1 (∑ i ∈ Finset.range (n + 2), |K i|)

theorem one_le_slopeConst (K : ℕ → ℝ) (n : ℕ) : 1 ≤ slopeConst K n := le_max_left _ _

/-- Bounds on derivatives of the reciprocal slope, uniform over the phase class. -/
theorem norm_iteratedFDeriv_recipSlope_le {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {e : E}
    (he : ‖e‖ ≤ 1) (hslope : ∀ z, 1 ≤ fderiv ℝ θ z e) {K : ℕ → ℝ}
    (hK : ∀ k z, 2 ≤ k → ‖iteratedFDeriv ℝ k θ z‖ ≤ K k) (n : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ n (recipSlope θ e) z‖ ≤ n ! * n ! * slopeConst K n ^ n := by
  have hrange : Set.range (fun z => fderiv ℝ θ z e) ⊆ Set.Ici 1 := by
    rintro _ ⟨z, rfl⟩; exact hslope z
  have hinv : ContDiffOn ℝ ∞ (fun x : ℝ => x⁻¹) (Set.Ici 1) := by
    intro x hx
    exact (contDiffAt_inv ℝ (by simp at hx; positivity)).contDiffWithinAt
  have h := norm_iteratedFDeriv_comp_le' (n := n) (N := ∞) hrange (uniqueDiffOn_Ici 1) hinv
    (contDiff_slope hθ e) (by exact_mod_cast le_top) z (C := n !) (D := slopeConst K n)
    (fun i hi => (norm_iteratedFDerivWithin_inv_le i (hslope z)).trans
      (by exact_mod_cast Nat.factorial_le hi))
    (fun i hi1 hin => by
      have h1 := norm_iteratedFDeriv_fderiv_apply_le_real hθ e i z
      have h2 := hK (i + 1) z (by omega)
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

/-- The complexified reciprocal slope has the same derivative bounds. -/
theorem norm_iteratedFDeriv_recipSlope_complex_le {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {e : E}
    (he : ‖e‖ ≤ 1) (hslope : ∀ z, 1 ≤ fderiv ℝ θ z e) {K : ℕ → ℝ}
    (hK : ∀ k z, 2 ≤ k → ‖iteratedFDeriv ℝ k θ z‖ ≤ K k) (n : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ n (fun y => (recipSlope θ e y : ℂ)) z‖ ≤
      n ! * n ! * slopeConst K n ^ n := by
  have h := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := recipSlope θ e) (x := z)
    (i := n) (contDiff_recipSlope hθ hslope).contDiffAt (by exact_mod_cast le_top)
  have heq : (⇑Complex.ofRealLI ∘ recipSlope θ e) = fun y => (recipSlope θ e y : ℂ) := by
    ext y; simp
  rw [heq] at h
  rw [h]
  exact norm_iteratedFDeriv_recipSlope_le hθ he hslope hK n z

/-- The bound on the derivatives of `recipSlope` used in the iteration. -/
noncomputable def recipConst (K : ℕ → ℝ) (n : ℕ) : ℝ := n ! * n ! * slopeConst K n ^ n

theorem contDiff_ibpOp {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {e : E}
    (hslope : ∀ z, 1 ≤ fderiv ℝ θ z e) {g : E → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (ibpOp θ e g) := by
  have hw : ContDiff ℝ ∞ (fun y => (recipSlope θ e y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_recipSlope hθ hslope)
  have hp : ContDiff ℝ ∞ (fun y => g y * (recipSlope θ e y : ℂ)) := hg.mul hw
  exact (hp.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem tsupport_ibpOp_subset (θ : E → ℝ) (e : E) (g : E → ℂ) :
    tsupport (ibpOp θ e g) ⊆ tsupport g := by
  refine (tsupport_fderiv_apply_subset ℝ e).trans ?_
  exact tsupport_mul_subset_left

theorem hasCompactSupport_ibpOp (θ : E → ℝ) (e : E) {g : E → ℂ} (hg : HasCompactSupport g) :
    HasCompactSupport (ibpOp θ e g) :=
  hg.mono' ((subset_tsupport _).trans (tsupport_ibpOp_subset θ e g))

/-- Derivative bounds for one integration-by-parts step. -/
theorem norm_iteratedFDeriv_ibpOp_le {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {e : E}
    (he : ‖e‖ ≤ 1) (hslope : ∀ z, 1 ≤ fderiv ℝ θ z e) {K : ℕ → ℝ}
    (hK : ∀ k z, 2 ≤ k → ‖iteratedFDeriv ℝ k θ z‖ ≤ K k) {g : E → ℂ} (hg : ContDiff ℝ ∞ g)
    {B : ℕ → ℝ} (hB : ∀ k z, ‖iteratedFDeriv ℝ k g z‖ ≤ B k) (k : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ k (ibpOp θ e g) z‖ ≤
      ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) * B i * recipConst K (k + 1 - i) := by
  have hw : ContDiff ℝ ∞ (fun y => (recipSlope θ e y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_recipSlope hθ hslope)
  have hp : ContDiff ℝ ∞ (fun y => g y * (recipSlope θ e y : ℂ)) := hg.mul hw
  have h1 := norm_iteratedFDeriv_fderiv_apply_le hp e k z
  have h2 := norm_iteratedFDeriv_mul_le (n := k + 1) hg hw z (by exact_mod_cast le_top)
  calc ‖iteratedFDeriv ℝ k (ibpOp θ e g) z‖
      ≤ ‖e‖ * ‖iteratedFDeriv ℝ (k + 1) (fun y => g y * (recipSlope θ e y : ℂ)) z‖ := h1
    _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) (fun y => g y * (recipSlope θ e y : ℂ)) z‖ :=
        mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ ≤ ∑ i ∈ Finset.range (k + 1 + 1), ((k + 1).choose i : ℝ) *
          ‖iteratedFDeriv ℝ i g z‖ *
          ‖iteratedFDeriv ℝ (k + 1 - i) (fun y => (recipSlope θ e y : ℂ)) z‖ := by
        rw [one_mul]; exact h2
    _ ≤ ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) * B i *
          recipConst K (k + 1 - i) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul (mul_le_mul_of_nonneg_left (hB i z) (by positivity))
          (norm_iteratedFDeriv_recipSlope_complex_le hθ he hslope hK _ z) (norm_nonneg _)
        exact mul_nonneg (by positivity) ((norm_nonneg _).trans (hB i z))

/-- Iterated integration-by-parts operator. -/
noncomputable def ibpIter (θ : E → ℝ) (e : E) (m : ℕ) (g : E → ℂ) : E → ℂ :=
  (ibpOp θ e)^[m] g

theorem ibpIter_succ (θ : E → ℝ) (e : E) (m : ℕ) (g : E → ℂ) :
    ibpIter θ e (m + 1) g = ibpOp θ e (ibpIter θ e m g) := by
  simp only [ibpIter, Function.iterate_succ_apply']

theorem contDiff_ibpIter {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {e : E}
    (hslope : ∀ z, 1 ≤ fderiv ℝ θ z e) {g : E → ℂ} (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    ContDiff ℝ ∞ (ibpIter θ e m g) := by
  induction m with
  | zero => simpa [ibpIter] using hg
  | succ m ih => rw [ibpIter_succ]; exact contDiff_ibpOp hθ hslope ih

theorem tsupport_ibpIter_subset (θ : E → ℝ) (e : E) (g : E → ℂ) (m : ℕ) :
    tsupport (ibpIter θ e m g) ⊆ tsupport g := by
  induction m with
  | zero => simp [ibpIter]
  | succ m ih => rw [ibpIter_succ]; exact (tsupport_ibpOp_subset θ e _).trans ih

/-- Uniform bounds for all derivatives of the iterated operator. -/
theorem exists_bound_ibpIter (K B : ℕ → ℝ) (m : ℕ) :
    ∃ C : ℕ → ℝ, ∀ (θ : E → ℝ) (e : E) (g : E → ℂ), ContDiff ℝ ∞ θ → ‖e‖ ≤ 1 →
      (∀ z, 1 ≤ fderiv ℝ θ z e) → (∀ k z, 2 ≤ k → ‖iteratedFDeriv ℝ k θ z‖ ≤ K k) →
      ContDiff ℝ ∞ g → (∀ k z, ‖iteratedFDeriv ℝ k g z‖ ≤ B k) →
      ∀ k z, ‖iteratedFDeriv ℝ k (ibpIter θ e m g) z‖ ≤ C k := by
  induction m with
  | zero => exact ⟨B, fun θ e g _ _ _ _ _ hB k z => by simpa [ibpIter] using hB k z⟩
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨fun k => ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) * C i *
      recipConst K (k + 1 - i), fun θ e g hθ he hslope hK hg hB k z => ?_⟩
    rw [ibpIter_succ]
    exact norm_iteratedFDeriv_ibpOp_le hθ he hslope hK (contDiff_ibpIter hθ hslope hg m)
      (hC θ e g hθ he hslope hK hg hB) k z

/-- The phase factor `exp (i λ θ)`. -/
noncomputable def phaseExp (lam : ℝ) (θ : E → ℝ) (z : E) : ℂ :=
  Complex.exp (Complex.I * ((lam * θ z : ℝ) : ℂ))

theorem contDiff_phaseExp (lam : ℝ) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (phaseExp lam θ) := by
  unfold phaseExp
  have h1 : ContDiff ℝ ∞ (fun z => ((lam * θ z : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hθ)
  exact (contDiff_const.mul h1).cexp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem norm_phaseExp (lam : ℝ) (θ : E → ℝ) (z : E) : ‖phaseExp lam θ z‖ = 1 := by
  unfold phaseExp
  rw [Complex.norm_exp]
  simp

theorem fderiv_phaseExp_apply (lam : ℝ) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (z e : E) :
    fderiv ℝ (phaseExp lam θ) z e =
      Complex.I * ((lam * fderiv ℝ θ z e : ℝ) : ℂ) * phaseExp lam θ z := by
  have hθd : HasFDerivAt θ (fderiv ℝ θ z) z :=
    (hθ.differentiable (by simp) z).hasFDerivAt
  have h1 : HasFDerivAt (fun y => ((lam * θ y : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (lam • fderiv ℝ θ z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (hθd.const_mul lam)
  have h2 : HasFDerivAt (fun y => Complex.I * ((lam * θ y : ℝ) : ℂ))
      (Complex.I • Complex.ofRealCLM.comp (lam • fderiv ℝ θ z)) z := h1.const_mul Complex.I
  have h3 := h2.cexp
  unfold phaseExp
  rw [h3.fderiv]
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
    Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  push_cast
  ring

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- One integration by parts along `e`. -/
theorem integral_phaseExp_mul_eq {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {e : E}
    (hslope : ∀ z, 1 ≤ fderiv ℝ θ z e) {g : E → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgs : HasCompactSupport g) {lam : ℝ} (hlam : lam ≠ 0) :
    ∫ z, phaseExp lam θ z * g z ∂μ =
      (Complex.I / lam) * ∫ z, phaseExp lam θ z * ibpOp θ e g z ∂μ := by
  have hw : ContDiff ℝ ∞ (fun y => (recipSlope θ e y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_recipSlope hθ hslope)
  set G : E → ℂ := fun y => g y * (recipSlope θ e y : ℂ) with hG
  have hGc : ContDiff ℝ ∞ G := hg.mul hw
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
  -- rewrite the two sides
  have hleft : (fun z => phaseExp lam θ z * fderiv ℝ G z e) =
      fun z => phaseExp lam θ z * ibpOp θ e g z := by
    ext z; simp [ibpOp, G]
  have hright : (fun z => fderiv ℝ (phaseExp lam θ) z e * G z) =
      fun z => (Complex.I * lam) * (phaseExp lam θ z * g z) := by
    ext z
    rw [fderiv_phaseExp_apply lam hθ z e]
    have hs : (fderiv ℝ θ z e) ≠ 0 := by linarith [hslope z]
    have hsC : ((fderiv ℝ θ z e : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
    simp only [G, recipSlope]
    push_cast
    field_simp
  rw [hleft, hright, integral_const_mul] at hibp
  rw [hibp]
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  set X := ∫ z, phaseExp lam θ z * g z ∂μ
  rw [show Complex.I / (lam : ℂ) * -(Complex.I * lam * X) =
      -(Complex.I * Complex.I) * ((lam : ℂ) / lam) * X by ring, Complex.I_mul_I, div_self hlamC]
  ring

/-- `M` integrations by parts along `e`. -/
theorem integral_phaseExp_mul_eq_iter {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {e : E}
    (hslope : ∀ z, 1 ≤ fderiv ℝ θ z e) {g : E → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgs : HasCompactSupport g) {lam : ℝ} (hlam : lam ≠ 0) (M : ℕ) :
    ∫ z, phaseExp lam θ z * g z ∂μ =
      (Complex.I / lam) ^ M * ∫ z, phaseExp lam θ z * ibpIter θ e M g z ∂μ := by
  induction M with
  | zero => simp [ibpIter]
  | succ M ih =>
    rw [ih, integral_phaseExp_mul_eq μ hθ hslope (contDiff_ibpIter hθ hslope hg M)
      (hgs.mono' ((subset_tsupport _).trans (tsupport_ibpIter_subset θ e g M))) hlam,
      ← ibpIter_succ, pow_succ]
    ring

/-- **Non-stationary phase.** For every order `M` there is a constant, depending only on the
derivative bounds of the phase and amplitude, such that the oscillatory integral is at most that
constant times the measure of the support of the amplitude times `|λ|⁻ᴹ`. -/
theorem norm_integral_phaseExp_mul_le (K B : ℕ → ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ : E → ℝ) (e : E) (a : E → ℂ), ContDiff ℝ ∞ θ → ‖e‖ ≤ 1 →
      (∀ z, 1 ≤ fderiv ℝ θ z e) → (∀ k z, 2 ≤ k → ‖iteratedFDeriv ℝ k θ z‖ ≤ K k) →
      ContDiff ℝ ∞ a → HasCompactSupport a → (∀ k z, ‖iteratedFDeriv ℝ k a z‖ ≤ B k) →
      ∀ lam : ℝ, lam ≠ 0 →
        ‖∫ z, phaseExp lam θ z * a z ∂μ‖ ≤ C * μ.real (tsupport a) * (|lam|⁻¹) ^ M := by
  obtain ⟨Cb, hCb⟩ := exists_bound_ibpIter (E := E) K B M
  refine ⟨max (Cb 0) 0, le_max_right _ _, fun θ e a hθ he hslope hK ha has hB lam hlam => ?_⟩
  rw [integral_phaseExp_mul_eq_iter μ hθ hslope ha has hlam M, norm_mul]
  have hsupp : ∀ z ∉ tsupport a, phaseExp lam θ z * ibpIter θ e M a z = 0 := by
    intro z hz
    have : z ∉ tsupport (ibpIter θ e M a) := fun h => hz (tsupport_ibpIter_subset θ e a M h)
    simp [image_eq_zero_of_notMem_tsupport this]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hfin : μ (tsupport a) < ⊤ := has.isCompact.measure_lt_top
  have hbound : ∀ z ∈ tsupport a, ‖phaseExp lam θ z * ibpIter θ e M a z‖ ≤ max (Cb 0) 0 := by
    intro z _
    rw [norm_mul, norm_phaseExp, one_mul]
    have h0 := hCb θ e a hθ he hslope hK ha hB 0 z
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

end Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.NonStationary
