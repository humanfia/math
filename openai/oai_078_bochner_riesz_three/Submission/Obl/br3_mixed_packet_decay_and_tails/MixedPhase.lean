/- Adapted from this LOT tree, o083 session x0307, commit 82e536d,
   Submission/Obl/br3_intermediate_packet_decomposition/MixedPhase.lean. Original attributions are retained below. -/
import Mathlib
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.GramPhase
import Submission.Obl.br3_restricted_root_packet_bounds.IntegralDerivatives

/-!
The divided difference of phase gradients at two different times. Its
operator factor has uniform jets even though the phase itself may contain
an uncontrolled term depending only on velocity.
-/

open MeasureTheory Set
open scoped ContDiff Nat RealInnerProductSpace

namespace Submission.Obl.br3_mixed_packet_decay_and_tails.MixedPhase

set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

abbrev E := EuclideanSpace ℝ (Fin 2)

open Submission.Obl.br3_restricted_root_packet_bounds
open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay
open GramPhase

noncomputable def path (cr c s : ℝ) (V X Y : E) (q : E × ℝ) : E × E :=
  (V + s • q.1,
    X + q.2 • (Y - X) - (cr + q.2 * (c - cr)) • (V + s • q.1))

noncomputable def meanDerivative (ζ : E → E → E) (cr c s : ℝ)
    (V X Y z : E) : E →L[ℝ] E :=
  ∫ t in (0 : ℝ)..1, pDeriv ζ (path cr c s V X Y (z, t))

noncomputable def displacement (cr c : ℝ) (V X Y : E) : E :=
  Y - X - (c - cr) • V

noncomputable def gradientDifference (ζ : E → E → E) (cr c s : ℝ)
    (V X Y z : E) : E :=
  ζ (V + s • z) (Y - c • (V + s • z)) -
    ζ (V + s • z) (X - cr • (V + s • z))

theorem contDiff_path (cr c s : ℝ) (V X Y : E) :
    ContDiff ℝ ∞ (path cr c s V X Y) := by
  unfold path
  fun_prop

theorem interpolated_time_mem {cr c t : ℝ} (hcr : cr ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    cr + t * (c - cr) ∈ Icc (0 : ℝ) 1 := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hcr.1, mul_nonneg ht.1 hc.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hcr.2),
      mul_nonneg ht.1 (sub_nonneg.mpr hc.2)]

theorem path_eq_affine (cr c s : ℝ) (V X Y : E) (t : ℝ) (z : E) :
    path cr c s V X Y (z, t) =
      (V, X + t • (Y - X) - (cr + t * (c - cr)) • V) +
        pathLin (cr + t * (c - cr)) s z := by
  apply Prod.ext
  · rfl
  · simp only [path, pathLin, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.id_apply, Prod.snd_add]
    module

theorem contDiff_meanDerivative {ζ : E → E → E}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) (cr c s : ℝ) (V X Y : E) :
    ContDiff ℝ ∞ (meanDerivative ζ cr c s V X Y) := by
  exact EulerCompactParameterIntegral.integral_contDiff 0 1 zero_le_one _
    ((contDiff_pDeriv hζ).comp (contDiff_path cr c s V X Y))

/-- Averaging the spatial derivative along the mixed-time segment preserves
every uniform derivative bound. -/
theorem norm_iteratedFDeriv_meanDerivative_le {ζ : E → E → E}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) (B : ℕ → ℝ)
    (hB : ∀ k q, ‖iteratedFDeriv ℝ k (pDeriv ζ) q‖ ≤ B k)
    {cr c s : ℝ} (hcr : cr ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (V X Y : E) (k : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ k (meanDerivative ζ cr c s V X Y) z‖ ≤ B k := by
  apply ParamIntegral.norm_iteratedFDeriv_intervalIntegral_le k
    (fun q => pDeriv ζ (path cr c s V X Y q))
    ((contDiff_pDeriv hζ).comp (contDiff_path cr c s V X Y)) (B k)
  intro w t ht
  have hL : ‖pathLin (cr + t * (c - cr)) s‖ ≤ 1 :=
    (norm_pathLin_le (interpolated_time_mem hcr hc ht) hs).trans hs1
  have heq : (fun w => pDeriv ζ (path cr c s V X Y (w, t))) =
      fun w => pDeriv ζ
        ((V, X + t • (Y - X) - (cr + t * (c - cr)) • V) +
          pathLin (cr + t * (c - cr)) s w) :=
    funext fun w => congrArg (pDeriv ζ) (path_eq_affine cr c s V X Y t w)
  rw [heq]
  exact norm_iteratedFDeriv_comp_affine_le (pDeriv ζ) (contDiff_pDeriv hζ)
    _ hL _ B hB k w

/-- The only additional factor at different times is affine in the rescaled
velocity. -/
theorem gradientDifference_eq {ζ : E → E → E}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) (cr c s : ℝ) (V X Y z : E) :
    gradientDifference ζ cr c s V X Y z =
      meanDerivative ζ cr c s V X Y z
        (displacement cr c V X Y - ((c - cr) * s) • z) := by
  let v := V + s • z
  let d := Y - c • v - (X - cr • v)
  have hd : d = displacement cr c V X Y - ((c - cr) * s) • z := by
    dsimp [d, displacement, v]
    module
  have hpath (t : ℝ) :
      X - cr • v + t • d = (path cr c s V X Y (z, t)).2 := by
    dsimp [path, d, v]
    module
  have hf := GramPhase.gradDiff_eq_integral hζ (0 : ℝ) (0 : ℝ) v
    (Y - c • v) (X - cr • v) (0 : E)
  simp only [gradDiff, zero_smul, add_zero, diffIntegrand, pathPoint, sub_zero] at hf
  change gradientDifference ζ cr c s V X Y z = _ at hf
  rw [hf]
  have hcont : Continuous (fun t : ℝ => pDeriv ζ (path cr c s V X Y (z, t))) :=
    ((contDiff_pDeriv hζ).comp (contDiff_path cr c s V X Y)).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hcomm := (ContinuousLinearMap.apply ℝ E d).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 1)
  simp only [ContinuousLinearMap.apply_apply] at hcomm
  rw [← hd]
  change _ = (∫ t in (0 : ℝ)..1, pDeriv ζ (path cr c s V X Y (z, t))) d
  rw [← hcomm]
  apply intervalIntegral.integral_congr
  intro t ht
  have hp : (v, X - cr • v + t • d) = path cr c s V X Y (z, t) :=
    Prod.ext rfl (hpath t)
  exact congrArg (fun q : E × E => pDeriv ζ q d) hp

theorem norm_iteratedFDeriv_affine_le {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : U →L[ℝ] W) (b : W) (k : ℕ) (z : U) :
    ‖iteratedFDeriv ℝ k (fun w => b + L w) z‖ ≤ max ‖b + L z‖ ‖L‖ := by
  cases k with
  | zero => simp only [norm_iteratedFDeriv_zero]; exact le_max_left _ _
  | succ k =>
    have hd : fderiv ℝ (fun w => b + L w) = fun _ => L := by
      funext w
      exact (L.hasFDerivAt.const_add b).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    cases k with
    | zero => simp only [norm_iteratedFDeriv_zero]; exact le_max_right _ _
    | succ k =>
      simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact le_max_of_le_left (norm_nonneg _)

noncomputable def normalizedDisplacement (cr c s : ℝ) (V X Y z : E) : E :=
  ‖displacement cr c V X Y‖⁻¹ • displacement cr c V X Y -
    ((c - cr) * s / ‖displacement cr c V X Y‖) • z

theorem contDiff_normalizedDisplacement (cr c s : ℝ) (V X Y : E) :
    ContDiff ℝ ∞ (normalizedDisplacement cr c s V X Y) := by
  unfold normalizedDisplacement
  fun_prop

theorem norm_iteratedFDeriv_normalizedDisplacement_le {cr c s R : ℝ}
    (V X Y : E) (hR : 1 ≤ R) (hd : 0 < ‖displacement cr c V X Y‖)
    (ha : |(c - cr) * s| ≤ ‖displacement cr c V X Y‖)
    (k : ℕ) {z : E} (hz : ‖z‖ ≤ R) :
    ‖iteratedFDeriv ℝ k (normalizedDisplacement cr c s V X Y) z‖ ≤ R + 1 := by
  let d := displacement cr c V X Y
  let a := (c - cr) * s / ‖d‖
  let L : E →L[ℝ] E := -a • ContinuousLinearMap.id ℝ E
  have ha1 : |a| ≤ 1 := by
    dsimp [a, d]
    rw [abs_div, abs_of_pos hd]
    exact (div_le_one hd).mpr ha
  have hL : ‖L‖ ≤ 1 := by
    simpa [L, norm_smul, Real.norm_eq_abs] using ha1
  have hd1 : ‖‖d‖⁻¹ • d‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (ne_of_gt hd)]
  have hfun : normalizedDisplacement cr c s V X Y =
      fun w => ‖d‖⁻¹ • d + L w := by
    funext w
    simp [normalizedDisplacement, d, a, L, sub_eq_add_neg]
  rw [hfun]
  apply (norm_iteratedFDeriv_affine_le L _ k z).trans
  apply max_le
  · calc
      ‖‖d‖⁻¹ • d + L z‖ ≤ ‖‖d‖⁻¹ • d‖ + ‖L z‖ := norm_add_le _ _
      _ ≤ 1 + 1 * ‖z‖ := add_le_add (le_of_eq hd1)
        ((L.le_opNorm z).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
      _ ≤ R + 1 := by linarith
  · linarith

noncomputable def gradientMajorant (B : ℕ → ℝ) (R : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i * (R + 1)

/-- Uniform local jets of the normalized mixed gradient. The averaging
operator has global bounds, while its affine argument is bounded on the
fixed window ball. -/
theorem norm_iteratedFDeriv_normalized_gradient_le {ζ : E → E → E}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) (B : ℕ → ℝ)
    (hB : ∀ k q, ‖iteratedFDeriv ℝ k (pDeriv ζ) q‖ ≤ B k)
    {cr c s R : ℝ} (hcr : cr ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hR : 1 ≤ R) (V X Y : E)
    (hd : 0 < ‖displacement cr c V X Y‖)
    (ha : |(c - cr) * s| ≤ ‖displacement cr c V X Y‖)
    (k : ℕ) {z : E} (hz : ‖z‖ ≤ R) :
    ‖iteratedFDeriv ℝ k (fun w =>
      meanDerivative ζ cr c s V X Y w (normalizedDisplacement cr c s V X Y w)) z‖ ≤
        gradientMajorant B R k := by
  apply (norm_iteratedFDeriv_clm_apply
    (contDiff_meanDerivative hζ cr c s V X Y)
    (contDiff_normalizedDisplacement cr c s V X Y) z (by simp)).trans
  apply Finset.sum_le_sum
  intro i hi
  have hBi : 0 ≤ B i := (norm_nonneg _).trans (hB i 0)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_meanDerivative_le hζ B hB hcr hc hs hs1 V X Y i z)
      (by positivity))
    (norm_iteratedFDeriv_normalizedDisplacement_le V X Y hR hd ha (k - i) hz)
    (norm_nonneg _) (mul_nonneg (by positivity) hBi)

/-- Signed definiteness survives the operator average. -/
theorem inner_meanDerivative_ge {ζ : E → E → E}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) {a₀ σ : ℝ}
    (hdef : ∀ v p u : E, a₀ * ‖u‖ ^ 2 ≤ σ * ⟪fderiv ℝ (ζ v) p u, u⟫)
    (cr c s : ℝ) (V X Y z u : E) :
    a₀ * ‖u‖ ^ 2 ≤ σ * ⟪meanDerivative ζ cr c s V X Y z u, u⟫ := by
  let Q : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (σ • innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ E u)
  have hcont : Continuous (fun t : ℝ => pDeriv ζ (path cr c s V X Y (z, t))) :=
    ((contDiff_pDeriv hζ).comp (contDiff_path cr c s V X Y)).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hcomm := Q.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 1)
  have heq : σ * ⟪meanDerivative ζ cr c s V X Y z u, u⟫ =
      ∫ t in (0 : ℝ)..1, σ * ⟪pDeriv ζ (path cr c s V X Y (z, t)) u, u⟫ := by
    simpa only [Q, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      smul_apply, innerSL_apply_apply, smul_eq_mul, meanDerivative,
      real_inner_comm u] using hcomm.symm
  rw [heq]
  have hint : IntervalIntegrable (fun t : ℝ =>
      σ * ⟪pDeriv ζ (path cr c s V X Y (z, t)) u, u⟫) volume 0 1 :=
    (continuous_const.mul ((hcont.clm_apply continuous_const).inner continuous_const)).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (intervalIntegrable_const (c := a₀ * ‖u‖ ^ 2)) hint (fun t _ => hdef _ _ u)
  simpa using hm

/-- The mixed-time displacement differs from its central value by at most
one window radius. This is the entire error in the definite direction. -/
theorem directional_error_le {ζ : E → E → E}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) {a₀ σ A cr c s : ℝ}
    (hdef : ∀ v p u : E, a₀ * ‖u‖ ^ 2 ≤ σ * ⟪fderiv ℝ (ζ v) p u, u⟫)
    (hσ : |σ| = 1) (V X Y z : E)
    (hM : ‖meanDerivative ζ cr c s V X Y z‖ ≤ A) :
    a₀ * ‖displacement cr c V X Y‖ ^ 2 ≤
      σ * ⟪gradientDifference ζ cr c s V X Y z, displacement cr c V X Y⟫ +
        A * (|(c - cr) * s| * ‖z‖) * ‖displacement cr c V X Y‖ := by
  let d := displacement cr c V X Y
  let a := (c - cr) * s
  let M := meanDerivative ζ cr c s V X Y z
  have hb := inner_meanDerivative_ge hζ hdef cr c s V X Y z d
  have heq : σ * ⟪M d, d⟫ =
      σ * ⟪gradientDifference ζ cr c s V X Y z, d⟫ + σ * ⟪M (a • z), d⟫ := by
    rw [gradientDifference_eq hζ cr c s V X Y z]
    change σ * ⟪M d, d⟫ = σ * ⟪M (d - a • z), d⟫ + σ * ⟪M (a • z), d⟫
    rw [map_sub, inner_sub_left]
    ring
  have herr : |σ * ⟪M (a • z), d⟫| ≤ A * (|a| * ‖z‖) * ‖d‖ := by
    calc
      _ = |⟪M (a • z), d⟫| := by rw [abs_mul, hσ, one_mul]
      _ ≤ ‖M (a • z)‖ * ‖d‖ := abs_real_inner_le_norm _ _
      _ ≤ (A * ‖a • z‖) * ‖d‖ :=
        mul_le_mul_of_nonneg_right
          ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _)))
          (norm_nonneg _)
      _ = _ := by rw [norm_smul, Real.norm_eq_abs]
  rw [heq] at hb
  exact hb.trans (add_le_add le_rfl ((le_abs_self _).trans herr))

/-- Keeping the scale factors in the operator estimate is useful when an
arbitrary linear Fourier modulation is added to the phase. -/
theorem norm_iteratedFDeriv_meanDerivative_scale_le {ζ : E → E → E}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) (B : ℕ → ℝ)
    (hB : ∀ k q, ‖iteratedFDeriv ℝ k (pDeriv ζ) q‖ ≤ B k)
    {cr c s : ℝ} (hcr : cr ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hs : 0 ≤ s) (V X Y : E) (k : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ k (meanDerivative ζ cr c s V X Y) z‖ ≤ B k * s ^ k := by
  apply ParamIntegral.norm_iteratedFDeriv_intervalIntegral_le k
    (fun q => pDeriv ζ (path cr c s V X Y q))
    ((contDiff_pDeriv hζ).comp (contDiff_path cr c s V X Y)) (B k * s ^ k)
  intro w t ht
  let L := pathLin (cr + t * (c - cr)) s
  let b : E × E := (V, X + t • (Y - X) - (cr + t * (c - cr)) • V)
  have hL : ‖L‖ ≤ s := norm_pathLin_le (interpolated_time_mem hcr hc ht) hs
  have hfun : (fun w => pDeriv ζ (path cr c s V X Y (w, t))) =
      (fun q => pDeriv ζ (q + b)) ∘ L := by
    funext w
    rw [Function.comp_apply, add_comm]
    exact congrArg (pDeriv ζ) (path_eq_affine cr c s V X Y t w)
  have hM : ContDiff ℝ ∞ (fun q => pDeriv ζ (q + b)) :=
    (contDiff_pDeriv hζ).comp (contDiff_id.add contDiff_const)
  rw [hfun, L.iteratedFDeriv_comp_right hM w (by simp), iteratedFDeriv_comp_add_right']
  have hn := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k (pDeriv ζ) (L w + b)) (fun _ : Fin k => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hn
  apply hn.trans
  exact mul_le_mul (hB k _) (pow_le_pow_left₀ (norm_nonneg _) hL k)
    (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (hB k 0))

theorem norm_iteratedFDeriv_affine_scale_le {s R L a : ℝ} {d : E}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hR : 0 ≤ R) (hd : ‖d‖ ≤ L)
    (ha : |a| ≤ s) (k : ℕ) {z : E} (hz : ‖z‖ ≤ R) :
    ‖iteratedFDeriv ℝ k (fun w => d - a • w) z‖ ≤ (L + R + 1) * s ^ k := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hd
  have hC : 1 ≤ L + R + 1 := by linarith
  cases k with
  | zero =>
    simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    calc
      _ ≤ ‖d‖ + ‖a • z‖ := norm_sub_le _ _
      _ = ‖d‖ + |a| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ L + 1 * R := by gcongr; exact ha.trans hs1
      _ ≤ _ := by linarith
  | succ k =>
    have hf : fderiv ℝ (fun w : E => d - a • w) =
        fun _ => -a • ContinuousLinearMap.id ℝ E := by
      funext w
      have heq : (0 : E →L[ℝ] E) - a • ContinuousLinearMap.id ℝ E =
          (-a) • ContinuousLinearMap.id ℝ E := by module
      have hfun : (fun u : E => d - a • u) =
          ((fun _ : E => d) - a • (id : E → E)) := by funext u; rfl
      rw [hfun]
      exact (((hasFDerivAt_const (𝕜 := ℝ) d w).sub
        ((hasFDerivAt_id w).const_smul a)).fderiv).trans heq
    rw [← norm_iteratedFDeriv_fderiv, hf]
    cases k with
    | zero =>
      simp only [norm_iteratedFDeriv_zero, norm_smul, Real.norm_eq_abs, abs_neg,
        ContinuousLinearMap.norm_id, mul_one, Nat.zero_add, pow_one]
      exact ha.trans (le_mul_of_one_le_left hs hC)
    | succ k =>
      simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      positivity

/-- All derivatives of the mixed gradient retain their natural scale. -/
theorem norm_iteratedFDeriv_gradientDifference_scale_le {ζ : E → E → E}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) (B : ℕ → ℝ)
    (hB : ∀ k q, ‖iteratedFDeriv ℝ k (pDeriv ζ) q‖ ≤ B k)
    {cr c s R L : ℝ} (hcr : cr ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hR : 0 ≤ R) (V X Y : E)
    (hd : ‖displacement cr c V X Y‖ ≤ L) (k : ℕ) {z : E} (hz : ‖z‖ ≤ R) :
    ‖iteratedFDeriv ℝ k (gradientDifference ζ cr c s V X Y) z‖ ≤
      gradientMajorant B (L + R) k * s ^ k := by
  have hδ : |c - cr| ≤ 1 := abs_le.mpr ⟨by linarith [hc.1, hcr.2], by linarith [hc.2, hcr.1]⟩
  have ha : |(c - cr) * s| ≤ s := by
    rw [abs_mul, abs_of_nonneg hs]
    simpa using mul_le_mul_of_nonneg_right hδ hs
  have hfun : gradientDifference ζ cr c s V X Y = fun w =>
      meanDerivative ζ cr c s V X Y w
        (displacement cr c V X Y - ((c - cr) * s) • w) :=
    funext (gradientDifference_eq hζ cr c s V X Y)
  rw [hfun]
  have hdc : ContDiff ℝ ∞ (fun w : E =>
      displacement cr c V X Y - ((c - cr) * s) • w) := by fun_prop
  apply (norm_iteratedFDeriv_clm_apply
    (contDiff_meanDerivative hζ cr c s V X Y) hdc z (by simp)).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (B i * s ^ i) * ((L + R + 1) * s ^ (k - i)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (norm_iteratedFDeriv_meanDerivative_scale_le hζ B hB hcr hc hs V X Y i z)
          (by positivity))
        (norm_iteratedFDeriv_affine_scale_le hs hs1 hR hd ha (k - i) hz)
        (norm_nonneg _) (by
          have hBi : 0 ≤ B i := (norm_nonneg _).trans (hB i 0)
          positivity)
    _ = gradientMajorant B (L + R) k * s ^ k := by
      rw [gradientMajorant, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
      calc
        _ = ((k.choose i : ℝ) * B i * (L + R + 1)) * (s ^ i * s ^ (k - i)) := by ring
        _ = _ := by rw [← pow_add, show i + (k - i) = k by omega]

end Submission.Obl.br3_mixed_packet_decay_and_tails.MixedPhase
