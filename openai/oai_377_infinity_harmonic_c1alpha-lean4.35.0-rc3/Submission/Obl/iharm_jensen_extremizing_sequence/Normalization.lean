import Submission.Obl.iharm_jensen_extremizing_sequence.Definitions
import Submission.Obl.iharm_constant_slope_comparison.Frame

open Filter
open scoped Topology

namespace Submission.Obl.iharm_jensen_extremizing_sequence

open Submission.Seed.IHarm Submission.Lib.IHarmTransform

lemma subsolution_isotropic_rescale {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ξ : (V →L[ℝ] ℝ) → V} {v : V → ℝ}
    (hv : IsDirSubsolution ξ Set.univ v) {R : ℝ} (hR : 0 < R) (b : V) :
    IsDirSubsolution ξ Set.univ (fun z => v (R • z + b) / R) := by
  let M : V ≃L[ℝ] V := (Units.mk0 R hR.ne') • ContinuousLinearEquiv.refl ℝ V
  have hM (z : V) : M z = R • z := by simp [M]
  have hM' (z : V) : M.symm z = R⁻¹ • z := by simp [M]
  have hcomp (L : V →L[ℝ] ℝ) :
      (R • L).comp M.symm.toContinuousLinearMap = L := by
    ext z
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      hM', smul_apply, map_smul, smul_eq_mul]
    field_simp
  have h := dirSubsolution_pos_smul (dirSubsolution_affine_pullback hv M b) (inv_pos.mpr hR)
  apply (dirSubsolution_smul_direction_iff (ξ := ξ) (fun _ => R⁻¹)
    (fun _ => inv_ne_zero hR.ne')).mp
  convert h using 1
  · simp only [inv_inv, hcomp, hM']
  · simp only [Set.preimage_univ]
  · funext z
    simp only [hM, smul_eq_mul, div_eq_mul_inv, mul_comm]

noncomputable def translatedDilation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : E × ℝ → ℝ) (b : E × ℝ) (R : ℝ) (z : E × ℝ) : ℝ :=
  v (R • z + b) / R

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma fitted_translatedDilation {C0 : ℝ} {v : E × ℝ → ℝ}
    (hv : Fitted C0 v) {R : ℝ} (hR : 0 < R) (b : E × ℝ) :
    Fitted C0 (translatedDilation v b R) := by
  have hsub : IsDirSubsolution direction Set.univ v := by
    intro z _ φ hφ he hu
    exact (hv.2.1 z φ hφ he).1 hu
  have hneg : IsDirSubsolution (fun L => direction (-L)) Set.univ (fun z => -v z) := by
    apply dirSubsolution_neg_iff.mpr
    intro z _ φ hφ he hl
    exact (hv.2.1 z φ hφ he).2 hl
  have hsub' := subsolution_isotropic_rescale hsub hR b
  have hneg' : IsDirSubsolution (fun L => direction (-L)) Set.univ
      (fun z => -translatedDilation v b R z) := by
    convert subsolution_isotropic_rescale hneg hR b using 1
    funext z
    simp [translatedDilation, neg_div]
  refine ⟨?_, ?_, ?_⟩
  · unfold translatedDilation
    exact (hv.1.comp (by fun_prop)).div_const R
  · intro z φ hφ he
    exact ⟨hsub' z (Set.mem_univ z) φ hφ he,
      (dirSubsolution_neg_iff.mp hneg') z (Set.mem_univ z) φ hφ he⟩
  · intro x t r hr
    obtain ⟨p, a, hf⟩ := hv.2.2 (R • x + b.1) (R * t + b.2) (R * r) (mul_pos hR hr)
    refine ⟨p, a, ?_⟩
    intro h ℓ hℓ hh
    have htime : |R * ℓ| ≤ R * r := by
      rw [abs_mul, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_left hℓ hR.le
    have hbox : ‖R • h - (R * ℓ) • p‖ ≤ R * r := by
      rw [mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_left hh hR.le
    have hf' := div_le_div_of_nonneg_right (hf (R • h) (R * ℓ) htime hbox) hR.le
    have hright : C0 * (R * r) / R = C0 * r := by field_simp
    rw [hright] at hf'
    let Δ := v (R • x + b.1 + R • h, R * t + b.2 + R * ℓ) -
      v (R • x + b.1, R * t + b.2) - inner ℝ p (R • h) -
        (a - ‖p‖ ^ 2 / 2) * (R * ℓ)
    have hΔ : translatedDilation v b R (x + h, t + ℓ) -
        translatedDilation v b R (x, t) - inner ℝ p h -
          (a - ‖p‖ ^ 2 / 2) * ℓ = Δ / R := by
      change v (R • (x + h) + b.1, R * (t + ℓ) + b.2) / R -
        v (R • x + b.1, R * t + b.2) / R - inner ℝ p h -
          (a - ‖p‖ ^ 2 / 2) * ℓ = _
      dsimp [Δ]
      simp only [smul_add, mul_add, inner_smul_right]
      rw [show R • x + R • h + b.1 = R • x + b.1 + R • h by abel,
        show R * t + R * ℓ + b.2 = R * t + b.2 + R * ℓ by ring]
      field_simp
    rw [hΔ, abs_div, abs_of_pos hR]
    exact hf'

lemma exists_centered_fittedFrame {C0 : ℝ} {v : E × ℝ → ℝ}
    (hv : Fitted C0 v) (x : E) (t R : ℝ) (hR : 0 < R) :
    ∃ (p : E) (a : ℝ), Fitted C0 (fittedFrame v x t R p a) ∧
      Centered C0 (fittedFrame v x t R p a) := by
  let w := translatedDilation v (x, t) R
  have hw : Fitted C0 w := fitted_translatedDilation hv hR (x, t)
  obtain ⟨p, a, hf⟩ := hw.2.2 0 0 1 zero_lt_one
  have hframe : Fitted C0 (Submission.Obl.iharm_constant_slope_comparison.fittedFrame w p a) :=
    Submission.Obl.iharm_constant_slope_comparison.admissible_fittedFrame hw p a
  have hcenter : Centered C0
      (Submission.Obl.iharm_constant_slope_comparison.fittedFrame w p a) :=
    Submission.Obl.iharm_constant_slope_comparison.fittedFrame_center p a
      (by simpa only [zero_add, mul_one] using hf)
  have heq : Submission.Obl.iharm_constant_slope_comparison.fittedFrame w p a =
      fittedFrame v x t R p a := by
    funext z
    simp [Submission.Obl.iharm_constant_slope_comparison.fittedFrame, w,
      translatedDilation, fittedFrame, sub_div, add_comm]
  exact ⟨p, a, heq ▸ hframe, heq ▸ hcenter⟩

end Submission.Obl.iharm_jensen_extremizing_sequence
