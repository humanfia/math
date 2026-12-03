import Submission.Obl.br3_restricted_root_packet_bounds.IntegralDerivatives

namespace Submission.Obl.br3_restricted_root_packet_bounds

open MeasureTheory Set
open scoped ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The partial spatial derivative is jointly smooth. -/
theorem contDiff_spatialDerivative (ζ : E → E → E)
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) :
    ContDiff ℝ ∞ (Function.uncurry (fun v => fderiv ℝ (ζ v))) := by
  have haux : ContDiff ℝ ∞ (fun q : (E × E) × E => ζ q.1.1 q.2) :=
    hζ.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  exact haux.fderiv contDiff_snd (by simp)

/-- A bounded linear functional evaluates the signed quadratic form in a
fixed direction. -/
noncomputable def quadraticEval (σ : ℝ) (e : E) : (E →L[ℝ] E) →L[ℝ] ℝ :=
  σ • (InnerProductSpace.toDual ℝ E e).comp (ContinuousLinearMap.apply ℝ E e)

theorem quadraticEval_apply (σ : ℝ) (e : E) (M : E →L[ℝ] E) :
    quadraticEval σ e M = σ * inner ℝ (M e) e := by
  simp [quadraticEval, real_inner_comm]

theorem norm_quadraticEval_le {σ : ℝ} (hσ : |σ| = 1) {e : E} (he : ‖e‖ = 1) :
    ‖quadraticEval σ e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro M
  rw [quadraticEval_apply, norm_mul, Real.norm_eq_abs, hσ, one_mul, one_mul]
  calc
    _ ≤ ‖M e‖ * ‖e‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖M‖ * ‖e‖) * ‖e‖ := mul_le_mul_of_nonneg_right (M.le_opNorm e) (norm_nonneg _)
    _ = _ := by rw [he]; ring

/-- The packet-coordinate affine map has norm at most one when the
packet radius is at most one. -/
noncomputable def rootAffineLinear (ρ : ℝ) : E →L[ℝ] E × E :=
  (ρ • ContinuousLinearMap.id ℝ E).prod ((-ρ / 2) • ContinuousLinearMap.id ℝ E)

theorem norm_rootAffineLinear_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ‖rootAffineLinear (E := E) ρ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  change max ‖ρ • z‖ ‖(-ρ / 2) • z‖ ≤ 1 * ‖z‖
  simp only [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hρ,
    show |(2 : ℝ)| = 2 by norm_num, one_mul, max_le_iff]
  constructor <;> nlinarith [norm_nonneg z]

/-- A gradient difference is an integral of its spatial derivative
along the connecting segment. -/
theorem zeta_sub_eq_integral_spatialDerivative (ζ : E → E → E)
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) (v p q : E) :
    ζ v p - ζ v q = ∫ t in (0 : ℝ)..1,
      fderiv ℝ (ζ v) (q + t • (p - q)) (p - q) := by
  have hs : ContDiff ℝ ∞ (ζ v) := hζ.comp (contDiff_const.prodMk contDiff_id)
  have hp (t : ℝ) : HasDerivAt (fun t : ℝ => q + t • (p - q)) (p - q) t := by
    simpa using ((hasDerivAt_id t).smul_const (p - q)).const_add q
  have hd (t : ℝ) := ((hs.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hp t)
  have hcont : Continuous (fun t : ℝ => fderiv ℝ (ζ v) (q + t • (p - q)) (p - q)) :=
    ((hs.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ => hd t) (hcont.intervalIntegrable 0 1)
  simpa using hi.symm

/-- The directional derivative of the normalized equal-time packet phase. -/
noncomputable def rootDirection (ζ : E → E → E) (σ ρ : ℝ) (X Y V : E) : E → ℝ :=
  fun z => (σ / ‖X - Y‖ ^ 2) *
    inner ℝ (ζ (V + ρ • z) (X - (1 / 2 : ℝ) • (V + ρ • z)) -
      ζ (V + ρ • z) (Y - (1 / 2 : ℝ) • (V + ρ • z))) (X - Y)

/-- The normalized derivative is an average of signed quadratic forms;
the spatial separation cancels exactly. -/
theorem rootDirection_eq_integral (ζ : E → E → E)
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) (σ ρ : ℝ) (X Y V z : E) :
    rootDirection ζ σ ρ X Y V z =
      ∫ t in (0 : ℝ)..1, quadraticEval σ (‖X - Y‖⁻¹ • (X - Y))
        (fderiv ℝ (ζ (V + ρ • z))
          (Y - (1 / 2 : ℝ) • (V + ρ • z) + t • (X - Y))) := by
  let v := V + ρ • z
  let Δ := X - Y
  let q := Y - (1 / 2 : ℝ) • v
  let R : E →L[ℝ] ℝ := (σ / ‖Δ‖ ^ 2) • InnerProductSpace.toDual ℝ E Δ
  have hsub : (X - (1 / 2 : ℝ) • v) - (Y - (1 / 2 : ℝ) • v) = Δ := by
    dsimp [Δ]
    abel
  have hi := zeta_sub_eq_integral_spatialDerivative ζ hζ v
    (X - (1 / 2 : ℝ) • v) (Y - (1 / 2 : ℝ) • v)
  rw [hsub] at hi
  have hM : Continuous (fun t : ℝ => fderiv ℝ (ζ v) (q + t • Δ) Δ) := by
    have hs : ContDiff ℝ ∞ (ζ v) := hζ.comp (contDiff_const.prodMk contDiff_id)
    exact ((hs.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  calc
    _ = R (ζ v (X - (1 / 2 : ℝ) • v) - ζ v (Y - (1 / 2 : ℝ) • v)) := by
      change (σ / ‖Δ‖ ^ 2) * inner ℝ
        (ζ v (X - (1 / 2 : ℝ) • v) - ζ v (Y - (1 / 2 : ℝ) • v)) Δ =
          (σ / ‖Δ‖ ^ 2) * inner ℝ Δ
            (ζ v (X - (1 / 2 : ℝ) • v) - ζ v (Y - (1 / 2 : ℝ) • v))
      rw [real_inner_comm]
    _ = R (∫ t in (0 : ℝ)..1, fderiv ℝ (ζ v) (q + t • Δ) Δ) := by rw [hi]
    _ = ∫ t in (0 : ℝ)..1, R (fderiv ℝ (ζ v) (q + t • Δ) Δ) :=
      (R.intervalIntegral_comp_comm (hM.intervalIntegrable 0 1)).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [quadraticEval_apply]
      simp only [R, ContinuousLinearMap.smul_apply, InnerProductSpace.toDual_apply_apply,
        smul_eq_mul, map_smul, real_inner_smul_left, real_inner_smul_right]
      dsimp only [v, Δ, q]
      rw [real_inner_comm (X - Y)]
      simp only [div_eq_mul_inv, inv_pow]
      ring

/-- All derivatives of the normalized phase direction are uniformly
bounded by the given derivatives of the spatial derivative of `ζ`. -/
theorem norm_iteratedFDeriv_rootDirection_le (ζ : E → E → E)
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) (B : ℕ → ℝ)
    (hB : ∀ n q, ‖iteratedFDeriv ℝ n
      (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤ B n)
    {σ ρ : ℝ} (hσ : |σ| = 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {X Y : E} (hXY : X ≠ Y) (V : E) (n : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ n (rootDirection ζ σ ρ X Y V) z‖ ≤ B n := by
  let M : E × E → E →L[ℝ] E := Function.uncurry (fun v => fderiv ℝ (ζ v))
  have hM : ContDiff ℝ ∞ M := contDiff_spatialDerivative ζ hζ
  let e := ‖X - Y‖⁻¹ • (X - Y)
  have he : ‖e‖ = 1 := by
    have hne : ‖X - Y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hXY)
    simp [e, norm_smul, inv_mul_cancel₀ hne]
  let Q := quadraticEval σ e
  have hQ : ‖Q‖ ≤ 1 := norm_quadraticEval_le hσ he
  have hN : ContDiff ℝ ∞ (Q ∘ M) := Q.contDiff.comp hM
  have hNB (k : ℕ) (q : E × E) : ‖iteratedFDeriv ℝ k (Q ∘ M) q‖ ≤ B k := by
    calc
      _ ≤ ‖Q‖ * ‖iteratedFDeriv ℝ k M q‖ :=
        Q.norm_iteratedFDeriv_comp_left hM.contDiffAt (by simp)
      _ ≤ 1 * ‖iteratedFDeriv ℝ k M q‖ :=
        mul_le_mul_of_nonneg_right hQ (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hB k q
  let F : ℝ → E → ℝ := fun t y => Q (M
    (V + ρ • y, Y - (1 / 2 : ℝ) • (V + ρ • y) + t • (X - Y)))
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := by
    apply Q.contDiff.comp
    apply hM.comp
    exact (contDiff_const.add (contDiff_const.smul contDiff_snd)).prodMk
      ((contDiff_const.sub (contDiff_const.smul
        (contDiff_const.add (contDiff_const.smul contDiff_snd)))).add
          (contDiff_fst.smul contDiff_const))
  have hFB (k : ℕ) (y : E) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ k (F t) y‖ ≤ B k := by
    have hf : F t = fun y => (Q ∘ M)
        ((V, Y - (1 / 2 : ℝ) • V + t • (X - Y)) + rootAffineLinear ρ y) := by
      funext y
      have haff : (V + ρ • y, Y - (1 / 2 : ℝ) • (V + ρ • y) + t • (X - Y)) =
          (V, Y - (1 / 2 : ℝ) • V + t • (X - Y)) + rootAffineLinear ρ y := by
        apply Prod.ext
        · rfl
        · change Y - (1 / 2 : ℝ) • (V + ρ • y) + t • (X - Y) =
            (Y - (1 / 2 : ℝ) • V + t • (X - Y)) + (-ρ / 2) • y
          module
      exact congrArg (fun q => Q (M q)) haff
    rw [hf]
    exact norm_iteratedFDeriv_comp_affine_le (Q ∘ M) hN (rootAffineLinear ρ)
      (norm_rootAffineLinear_le hρ hρ1) _ B hNB k y
  have hr : rootDirection ζ σ ρ X Y V = fun y => ∫ t in (0 : ℝ)..1, F t y := by
    funext y
    exact rootDirection_eq_integral ζ hζ σ ρ X Y V y
  rw [hr]
  exact norm_iteratedFDeriv_intervalIntegral_le F hF B hFB n z

end Submission.Obl.br3_restricted_root_packet_bounds
