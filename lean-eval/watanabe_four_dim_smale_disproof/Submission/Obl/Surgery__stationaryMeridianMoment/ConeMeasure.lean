import Submission.Obl.Surgery__stationaryMeridianMoment.Area.StationaryConeChart
import Submission.Obl.Surgery__stationaryMeridianMoment.End
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The stationary cap and the product measure on its rays -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.ConeMeasure
open Area.StationaryConeChart Area.GreenRectangle
open Submission.Lib.SurgeryVertex Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section

private def lastThree : Local 3 ≃ᵐ ℝ × ℂ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr Complex.measurableEquivPi.symm)

private theorem lastThree_volume : MeasurePreserving lastThree :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
    ((MeasurePreserving.id (μ := (volume : Measure ℝ))).prod Complex.volume_preserving_equiv_pi.symm)

def layout : X ≃ᵐ ℂ × Q :=
  (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr lastThree)).trans MeasurableEquiv.prodAssoc.symm).trans
    MeasurableEquiv.prodComm

theorem volume_layout : MeasurePreserving layout :=
  (((volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0).trans
    ((MeasurePreserving.id (μ := (volume : Measure ℝ))).prod lastThree_volume)).trans
    volume_preserving_prodAssoc.symm).trans Measure.measurePreserving_swap

theorem layout_apply (x : X) : layout x = (slopeL x,qt x) := by
  apply Prod.ext
  · change (x 2 : ℂ) + (x 3 : ℂ)*Complex.I = slopeL x
    apply Complex.ext <;> simp [slopeL,proj,Complex.equivRealProdCLM_symm_apply,Complex.mul_re,Complex.mul_im]
  · rfl

def insert (w : ℂ) (q : Q) : X := ![q.1,q.2,w.re,w.im]

theorem slope_insert (w : ℂ) (q : Q) : slopeL (insert w q) = w := by apply Complex.ext <;> rfl

theorem layout_symm (z : ℂ × Q) : layout.symm z = insert z.1 z.2 :=
  layout.symm_apply_eq.mpr (by rw [layout_apply,slope_insert]; rfl)

theorem insert_smooth : ContDiff ℝ ∞ (fun z : ℂ × Q ↦ insert z.1 z.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_snd.fst
  · exact contDiff_snd.snd
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst

variable (S : Stationary)

theorem insert_mem {z : ℂ × Q} : insert z.1 z.2 ∈ domain S ↔ z ∈ cap S ×ˢ box := by
  change qt (insert z.1 z.2) ∈ box ∧ slopeL (insert z.1 z.2) ∈ cap S ↔ _
  rw [slope_insert]
  exact and_comm

theorem fubini (g : X → ℝ)
    (hf : IntegrableOn (fun z : ℂ × Q ↦ g (insert z.1 z.2)) (cap S ×ˢ box)) :
    (∫ x in domain S, g x) = ∫ w in cap S, ∫ q in box, g (insert w q) := by
  have he : layout.symm ⁻¹' domain S = cap S ×ˢ box := by
    ext z
    simp only [mem_preimage,layout_symm,insert_mem]
  rw [← volume_layout.symm.setIntegral_preimage_emb layout.symm.measurableEmbedding g,he]
  simp only [layout_symm]
  exact setIntegral_prod _ hf

def weight (w : ℂ) := (Readouts.scale S)^2 * Radial.density (Readouts.scale S • w)

theorem weight_smooth : ContDiff ℝ ∞ (weight S) :=
  contDiff_const.mul (Radial.smooth_density.comp ((Readouts.scale S • ContinuousLinearMap.id ℝ ℂ).contDiff))

theorem weight_mass : (∫ w in cap S, weight S w) = 1 := by
  have hL := Readouts.scale_pos S
  have hout : ∀ w ∈ (univ : Set ℂ) \ cap S, weight S w = 0 := by
    rintro w ⟨_,h⟩
    have hb : 1/4 < S.push.R * ‖w‖ := lt_of_not_ge h
    have hw : 1/4 ≤ ‖Readouts.scale S • w‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hL]
      exact hb.le.trans (mul_le_mul_of_nonneg_right (Readouts.scale_room S) (norm_nonneg _))
    rw [weight,Radial.density_zero hw,mul_zero]
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _) hout,
    setIntegral_univ]
  unfold weight
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume _ _ (hR := hL.le),
    Complex.finrank_real_complex,Radial.integral_density,smul_eq_mul,mul_one,mul_inv_cancel₀ (pow_ne_zero 2 hL.ne')]

theorem integral_chart (g : X → ℝ) (h : ∀ x ∈ physical S \ chart S '' domain S, g x = 0) :
    (∫ x in physical S, g x) = ∫ x in domain S, (fderiv ℝ (chart S) x).det * g (chart S x) := by
  have hm : MeasurableSet (physical S) := Coordinates.measurable_domain S
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm
    (show chart S '' domain S ⊆ physical S from fun _ ⟨x,hx,e⟩ ↦ e ▸ chart_mem S hx) h,
    integral_image_eq_integral_abs_det_fderiv_smul volume (domain_closed S).measurableSet
      (fun x _ ↦ ((smooth_chart S).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) (chart_inj S)]
  apply setIntegral_congr_fun (domain_closed S).measurableSet
  intro x hx
  dsimp only
  rw [abs_of_pos (det_pos S hx), smul_eq_mul]

end
end Submission.Obl.Surgery__stationaryMeridianMoment.ConeMeasure
