import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_displacement_homeomorph, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Displacement.lean:23-103, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o273/x0477, hs_level_loop_theorem_smooth_neat_surface_disk/Displacement.lean.
/-- **Small displacements**: `y ↦ y + χ y • a` is a homeomorphism with smooth inverse for every
small enough `a`. -/
theorem exists_displacement_homeomorph {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hcs : HasCompactSupport χ) :
    ∃ δ > 0, ∀ a : E, ‖a‖ < δ → ∃ Ψ : E ≃ₜ E, (∀ y, Ψ y = y + χ y • a) ∧
      ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ.symm := by
  obtain ⟨C, hC⟩ := hχ.lipschitzWith_of_hasCompactSupport hcs (by simp)
  refine ⟨1 / ((C : ℝ) + 1), by positivity, fun a ha => ?_⟩
  set f : E → E := fun y => y + χ y • a
  have hf : ContDiff ℝ ∞ f := contDiff_id.add (hχ.smul contDiff_const)
  have hCa : (C : ℝ) * ‖a‖ < 1 := by
    have h1 : (C : ℝ) * ‖a‖ ≤ ((C : ℝ) + 1) * ‖a‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg a)
    have h2 : ((C : ℝ) + 1) * ‖a‖ < 1 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (C : ℝ) + 1)] at ha
      linarith
    linarith
  set c : ℝ≥0 := C * ‖a‖₊
  have hc1 : (c : ℝ) < 1 := by simpa [c] using hCa
  have happrox : ApproximatesLinearOn f
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ c := by
    intro x _ y _
    have hxy : f x - f y - (x - y) = (χ x - χ y) • a := by
      simp only [f, sub_smul]
      abel
    rw [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply, hxy, norm_smul]
    have hl := hC.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at hl
    calc ‖χ x - χ y‖ * ‖a‖ ≤ (C * ‖x - y‖) * ‖a‖ := by
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hl (norm_nonneg a)
      _ = (c : ℝ) * ‖x - y‖ := by simp [c]; ring
  have hcond : Subsingleton E ∨ c < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    right
    have hn : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := by
      ext
      simp
    rw [hn, inv_one]
    exact_mod_cast hc1
  let Ψ := happrox.toHomeomorph f hcond
  have hΨ : ∀ y, Ψ y = f y := fun y => rfl
  refine ⟨Ψ, hΨ, ?_, ?_⟩
  · have : (Ψ : E → E) = f := funext hΨ
    rw [this]
    exact hf
  · -- the inverse is smooth: the derivative `1 + a ⊗ Dχ` is invertible
    rw [contDiff_iff_contDiffAt]
    intro x
    set y := Ψ.symm x
    have hDf : HasFDerivAt f (ContinuousLinearMap.id ℝ E +
        (fderiv ℝ χ y).smulRight a) y :=
      (hasFDerivAt_id y).add
        ((hχ.differentiable (by simp)).differentiableAt.hasFDerivAt.smul_const a)
    set T : E →L[ℝ] E := (fderiv ℝ χ y).smulRight a
    have hT : ‖T‖ < 1 := by
      have h1 : ‖T‖ ≤ ‖fderiv ℝ χ y‖ * ‖a‖ := by
        simp only [T]
        rw [ContinuousLinearMap.norm_smulRight_apply]
      have h2 : ‖fderiv ℝ χ y‖ ≤ C := norm_fderiv_le_of_lipschitz ℝ hC
      calc ‖T‖ ≤ ‖fderiv ℝ χ y‖ * ‖a‖ := h1
        _ ≤ C * ‖a‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg a)
        _ < 1 := hCa
    have hneg : ‖-T‖ < 1 := by rw [norm_neg]; exact hT
    let u : (E →L[ℝ] E)ˣ := Units.oneSub (-T) hneg
    have hu : (u : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + T := by
      simp only [u, Units.val_oneSub, sub_neg_eq_add]
      rfl
    let L : E ≃L[ℝ] E := ContinuousLinearEquiv.unitsEquiv ℝ E u
    have hL : (L : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + T := by
      rw [← hu]
      rfl
    let e := Ψ.toOpenPartialHomeomorph
    have hxt : x ∈ e.target := by simp [e]
    have hed : HasFDerivAt e (L : E →L[ℝ] E) (e.symm x) := by
      rw [hL]
      exact hDf
    have hec : ContDiffAt ℝ ∞ e (e.symm x) := by
      have : (e : E → E) = f := funext hΨ
      rw [this]
      exact hf.contDiffAt
    exact e.contDiffAt_symm hxt hed hec

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
