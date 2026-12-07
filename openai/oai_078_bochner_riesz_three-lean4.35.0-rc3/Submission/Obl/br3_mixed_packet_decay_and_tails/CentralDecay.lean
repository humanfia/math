/- Adapted from this LOT tree, o083 session x0307, commit 82e536d,
   Submission/Obl/br3_intermediate_packet_decomposition/CentralDecay.lean. Original attributions are retained below. -/
import Submission.Obl.br3_mixed_packet_decay_and_tails.NonStationaryLocal

open MeasureTheory Set Metric
open scoped ContDiff RealInnerProductSpace

namespace Submission.Obl.br3_mixed_packet_decay_and_tails.CentralDecay

open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.NonStationary

abbrev E := EuclideanSpace ℝ (Fin 2)

/-- Uniform local jet bounds give decay in the central gradient. A linear
Fourier modulation changes that gradient without changing any higher jet. -/
theorem exists_central_gradient_decay (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
    (K B : ℕ → ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ : E → ℝ) (g : E) (a : E → ℂ),
      ContDiff ℝ ∞ θ → fderiv ℝ θ 0 = innerSL ℝ g →
      (∀ k z, 2 ≤ k → ‖z‖ ≤ R₀ + 1 → ‖iteratedFDeriv ℝ k θ z‖ ≤ K k) →
      ContDiff ℝ ∞ a → (∀ z, a z ≠ 0 → ‖z‖ ≤ R₀) →
      (∀ k z, ‖iteratedFDeriv ℝ k a z‖ ≤ B k) →
      ‖∫ z, Complex.exp (Complex.I * (θ z : ℂ)) * a z‖ ≤
        C * ((1 + ‖g‖)⁻¹) ^ m := by
  obtain ⟨CN, hCN0, hCN⟩ := NonStationaryLocal.norm_integral_phaseExp_mul_le
    (E := E) volume (fun k => |K k|) B m
  let L := 2 * (|K 2| * (R₀ + 1) + 1)
  let vol : ℝ := volume.real (closedBall (0 : E) R₀)
  have hvol0 : 0 ≤ vol := measureReal_nonneg
  have hL : 2 ≤ L := by
    dsimp [L]
    nlinarith [mul_nonneg (abs_nonneg (K 2)) (show 0 ≤ R₀ + 1 by linarith)]
  refine ⟨vol * max (CN * 4 ^ m) ((1 + L) ^ m * max (B 0) 0), by positivity, ?_⟩
  intro θ g a hθ hcentral hK ha hsupp hB
  have hsuppa : tsupport a ⊆ closedBall (0 : E) R₀ := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    simpa using hsupp z hz
  have hcompact : HasCompactSupport a :=
    (isCompact_closedBall 0 R₀).of_isClosed_subset (isClosed_tsupport _) hsuppa
  have hvolsupp : volume.real (tsupport a) ≤ vol :=
    measureReal_mono hsuppa measure_closedBall_lt_top.ne
  by_cases hsmall : ‖g‖ ≤ L
  · have hbound : ‖∫ z, Complex.exp (Complex.I * (θ z : ℂ)) * a z‖ ≤ max (B 0) 0 * vol := by
      have hz : ∀ z ∉ closedBall (0 : E) R₀,
          Complex.exp (Complex.I * (θ z : ℂ)) * a z = 0 := by
        intro z hz
        simp [image_eq_zero_of_notMem_tsupport (fun h => hz (hsuppa h))]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      apply norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
      intro z hz
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
      have hb := hB 0 z
      rw [norm_iteratedFDeriv_zero] at hb
      exact hb.trans (le_max_left _ _)
    have hinv : (1 + L)⁻¹ ^ m ≤ (1 + ‖g‖)⁻¹ ^ m := by
      apply pow_le_pow_left₀ (by positivity)
      exact inv_anti₀ (by positivity) (by linarith)
    calc
      _ ≤ max (B 0) 0 * vol := hbound
      _ = vol * ((1 + L) ^ m * max (B 0) 0) * (1 + L)⁻¹ ^ m := by
        rw [inv_pow]
        field_simp
      _ ≤ vol * max (CN * 4 ^ m) ((1 + L) ^ m * max (B 0) 0) * (1 + ‖g‖)⁻¹ ^ m :=
        mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) hvol0)
          hinv (by positivity) (by positivity)
  · have hgL : L < ‖g‖ := lt_of_not_ge hsmall
    have hg : 0 < ‖g‖ := by linarith
    let e : E := ‖g‖⁻¹ • g
    let μ := ‖g‖ / 2
    let φ : E → ℝ := fun z => μ⁻¹ * θ z
    have hμ : 0 < μ := by dsimp [μ]; positivity
    have hμ1 : 1 ≤ μ := by dsimp [μ]; linarith
    have he : ‖e‖ = 1 := by
      simp [e, norm_smul, inv_mul_cancel₀ hg.ne']
    have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul hθ
    have hfφ (z : E) : fderiv ℝ φ z = μ⁻¹ • fderiv ℝ θ z :=
      (((hθ.differentiable (by simp) z).hasFDerivAt).const_mul μ⁻¹).fderiv
    have hcentral' : fderiv ℝ θ 0 e = ‖g‖ := by
      rw [hcentral, innerSL_apply_apply]
      simp only [e, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have hDf : ContDiff ℝ ∞ (fderiv ℝ θ) := hθ.fderiv_right (by simp)
    have hvariation {z : E} (hz : ‖z‖ ≤ R₀ + 1) :
        ‖fderiv ℝ θ z - fderiv ℝ θ 0‖ ≤ |K 2| * ‖z‖ := by
      have hv := (convex_closedBall (0 : E) (R₀ + 1)).norm_image_sub_le_of_norm_fderiv_le
        (x := (0 : E)) (y := z)
        (fun w hw => hDf.differentiable (by simp) w)
        (fun w hw => by
          rw [← norm_iteratedFDeriv_one (fderiv ℝ θ), norm_iteratedFDeriv_fderiv]
          exact (hK 2 w le_rfl (by simpa using hw)).trans (le_abs_self _))
        (by simpa using (show (0 : ℝ) ≤ R₀ + 1 by linarith))
        (by simpa using hz)
      simpa using hv
    have hslope : ∀ z ∈ ball (0 : E) (R₀ + 1), 1 ≤ fderiv ℝ φ z e := by
      intro z hz
      have hz' : ‖z‖ ≤ R₀ + 1 := by simpa using (ball_subset_closedBall hz)
      have hv := hvariation hz'
      have heval : |fderiv ℝ θ z e - fderiv ℝ θ 0 e| ≤ |K 2| * (R₀ + 1) := by
        calc
          _ = ‖(fderiv ℝ θ z - fderiv ℝ θ 0) e‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖fderiv ℝ θ z - fderiv ℝ θ 0‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (|K 2| * ‖z‖) * 1 := mul_le_mul hv he.le (norm_nonneg _) (by positivity)
          _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hz' (abs_nonneg (K 2))
      rw [hfφ, smul_apply, smul_eq_mul, inv_mul_eq_div,
        le_div_iff₀ hμ, one_mul]
      rw [hcentral'] at heval
      have := (abs_le.mp heval).1
      dsimp [μ, L] at *
      linarith
    have hKφ : ∀ k z, 2 ≤ k → z ∈ ball (0 : E) (R₀ + 1) →
        ‖iteratedFDeriv ℝ k φ z‖ ≤ |K k| := by
      intro k z hk hz
      have hz' : ‖z‖ ≤ R₀ + 1 := by simpa using (ball_subset_closedBall hz)
      have hφeq : φ = μ⁻¹ • θ := rfl
      rw [hφeq, iteratedFDeriv_const_smul_apply
        (hθ.contDiffAt.of_le (by simp)), norm_smul, Real.norm_of_nonneg (by positivity)]
      have hi : μ⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hμ1
      exact (mul_le_mul hi ((hK k z hk hz').trans (le_abs_self _))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hsU : tsupport a ⊆ ball (0 : E) (R₀ + 1) := by
      intro z hz
      have h := hsuppa hz
      simp only [mem_closedBall, dist_zero_right] at h
      simpa using (show ‖z‖ < R₀ + 1 by linarith)
    have hNS := hCN (ball (0 : E) (R₀ + 1)) φ e a isOpen_ball hφ he.le
      hslope hKφ ha hcompact hsU (fun k z hz => hB k z) μ hμ.ne'
    have heq : (fun z => phaseExp μ φ z * a z) =
        fun z => Complex.exp (Complex.I * (θ z : ℂ)) * a z := by
      funext z
      simp only [phaseExp, φ]
      rw [mul_inv_cancel_left₀ hμ.ne']
    rw [heq] at hNS
    have hμinv : |μ|⁻¹ ^ m ≤ 4 ^ m * (1 + ‖g‖)⁻¹ ^ m := by
      have hi : |μ|⁻¹ ≤ 4 * (1 + ‖g‖)⁻¹ := by
        rw [abs_of_pos hμ]
        rw [inv_le_comm₀ hμ (by positivity), mul_inv, inv_inv]
        rw [show (4 : ℝ)⁻¹ * (1 + ‖g‖) = (1 + ‖g‖) / 4 by ring,
          div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
        dsimp [μ]
        linarith
      simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hi m
    calc
      _ ≤ CN * volume.real (tsupport a) * |μ|⁻¹ ^ m := hNS
      _ ≤ CN * vol * (4 ^ m * (1 + ‖g‖)⁻¹ ^ m) := by gcongr
      _ = vol * (CN * 4 ^ m) * (1 + ‖g‖)⁻¹ ^ m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hvol0) (by positivity)

end Submission.Obl.br3_mixed_packet_decay_and_tails.CentralDecay
