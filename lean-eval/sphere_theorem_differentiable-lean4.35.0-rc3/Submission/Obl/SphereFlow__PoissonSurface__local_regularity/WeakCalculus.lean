import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.WeakDerivatives

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

theorem integrable_partial_test {f ψ : R2 → ℝ}
    (hf : LocallyIntegrable f volume) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x => f x * ψ x) :=
  integrable_mul_test (hf.locallyIntegrableOn univ) hψ hψc (subset_univ _)

theorem memLp_smooth_mul_compact {a f : R2 → ℝ}
    (ha : Continuous a) (hf : MemLp f 2 volume) (hfc : HasCompactSupport f) :
    MemLp (fun x => a x * f x) 2 volume := by
  obtain ⟨C, hC⟩ := (hfc.image ha).isBounded.subset_closedBall (0 : ℝ)
  apply hf.of_le_mul (c := C) (ha.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  change ‖a x * f x‖ ≤ C * ‖f x‖
  by_cases hx : x ∈ tsupport f
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using hC (mem_image_of_mem a hx)) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

theorem HasWeakPartial.congr {f g f' g' : R2 → ℝ} {i : Fin 2}
    (h : HasWeakPartial f g i) (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
    HasWeakPartial f' g' i := by
  intro ψ hψ hψc
  calc
    (∫ x, f' x * pderiv i ψ x) = ∫ x, f x * pderiv i ψ x := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx using by rw [hx]
    _ = -∫ x, g x * ψ x := h ψ hψ hψc
    _ = -∫ x, g' x * ψ x := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hg] with x hx using by rw [hx]

theorem HasWeakPartial.unique {f g h : R2 → ℝ} {i : Fin 2}
    (hg : HasWeakPartial f g i) (hh : HasWeakPartial f h i)
    (hgL : LocallyIntegrable g volume) (hhL : LocallyIntegrable h volume) :
    g =ᵐ[volume] h := by
  apply ae_eq_of_integral_contDiff_smul_eq hgL hhL
  intro ψ hψ hψc
  have h₁ := hg ψ hψ hψc
  have h₂ := hh ψ hψ hψc
  simp only [smul_eq_mul]
  simp_rw [mul_comm (ψ _)]
  linarith only [h₁, h₂]

theorem HasWeakPartial.zero (i : Fin 2) : HasWeakPartial 0 0 i := by
  intro ψ hψ hψc
  simp

theorem HasWeakPartial.smooth {f : R2 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (i : Fin 2) :
    HasWeakPartial f (pderiv i f) i := by
  intro ψ hψ hψc
  have h := pderiv_ibp hf hψ hfc i
  linarith only [h]

theorem HasWeakPartial.add {f g f' g' : R2 → ℝ} {i : Fin 2}
    (h : HasWeakPartial f g i) (h' : HasWeakPartial f' g' i)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hf' : LocallyIntegrable f' volume) (hg' : LocallyIntegrable g' volume) :
    HasWeakPartial (fun x => f x + f' x) (fun x => g x + g' x) i := by
  intro ψ hψ hψc
  simp_rw [add_mul]
  rw [integral_add (integrable_partial_test hf (pderiv_smooth hψ i).continuous
      (pderiv_support hψc i))
    (integrable_partial_test hf' (pderiv_smooth hψ i).continuous (pderiv_support hψc i)),
    integral_add (integrable_partial_test hg hψ.continuous hψc)
      (integrable_partial_test hg' hψ.continuous hψc), h ψ hψ hψc, h' ψ hψ hψc]
  ring

theorem HasWeakPartial.neg {f g : R2 → ℝ} {i : Fin 2}
    (h : HasWeakPartial f g i) :
    HasWeakPartial (fun x => -f x) (fun x => -g x) i := by
  intro ψ hψ hψc
  simp only [neg_mul, integral_neg]
  rw [h ψ hψ hψc]

theorem HasWeakPartial.mul_smooth {f g a : R2 → ℝ} {i : Fin 2}
    (h : HasWeakPartial f g i)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    HasWeakPartial (fun x => a x * f x)
      (fun x => pderiv i a x * f x + a x * g x) i := by
  intro ψ hψ hψc
  have h₁ := integrable_partial_test hf
    (ha.continuous.mul (pderiv_smooth hψ i).continuous) (pderiv_support hψc i).mul_left
  have h₂ := integrable_partial_test hf
    ((pderiv_smooth ha i).continuous.mul hψ.continuous) hψc.mul_left
  have h₃ := integrable_partial_test hg (ha.continuous.mul hψ.continuous) hψc.mul_left
  simp only [Pi.mul_apply] at h₁ h₂ h₃
  have hh := h (fun x => a x * ψ x) (ha.mul hψ) hψc.mul_left
  simp_rw [pderiv_mul ha hψ i, mul_add] at hh
  rw [integral_add h₂ h₁] at hh
  have hleft : (fun x => a x * f x * pderiv i ψ x) =
      (fun x => f x * (a x * pderiv i ψ x)) := by funext x; ring
  have hright : (fun x => (pderiv i a x * f x + a x * g x) * ψ x) =
      (fun x => f x * (pderiv i a x * ψ x) + g x * (a x * ψ x)) := by funext x; ring
  rw [hleft, hright, integral_add h₂ h₃]
  linarith only [hh]

theorem HasWeakPartial.swap {f gi gj h : R2 → ℝ} {i j : Fin 2}
    (hi : HasWeakPartial f gi i) (hj : HasWeakPartial f gj j)
    (hh : HasWeakPartial gi h j) : HasWeakPartial gj h i := by
  intro ψ hψ hψc
  have h₁ := hi (pderiv j ψ) (pderiv_smooth hψ j) (pderiv_support hψc j)
  have h₂ := hj (pderiv i ψ) (pderiv_smooth hψ i) (pderiv_support hψc i)
  have h₃ := hh ψ hψ hψc
  rw [pderiv_comm hψ i j] at h₁
  linarith only [h₁, h₂, h₃]

theorem HasWeakPartial.ae_eq_zero_off_support {f g : R2 → ℝ} {i : Fin 2}
    (h : HasWeakPartial f g i) (hg : LocallyIntegrable g volume) :
    ∀ᵐ x, x ∉ tsupport f → g x = 0 := by
  apply (isClosed_tsupport f).isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hg.locallyIntegrableOn _)
  intro ψ hψ hψc hψs
  have hzero : (fun x => f x * pderiv i ψ x) = 0 := by
    funext x
    by_cases hx : x ∈ tsupport f
    · have hnot : x ∉ tsupport ψ := fun hh => hψs hh hx
      have hd := fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot
      simp [pderiv, B1.pd, hd]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hh := h ψ hψ hψc
  rw [hzero] at hh
  have hz : (∫ x, g x * ψ x) = 0 := by simpa using hh.symm
  simpa only [smul_eq_mul, mul_comm] using hz

theorem HasWeakPartial.compact_representative {f g : R2 → ℝ} {i : Fin 2}
    (h : HasWeakPartial f g i) (hg : MemLp g 2 volume) (hfc : HasCompactSupport f) :
    ∃ g' : R2 → ℝ, MemLp g' 2 volume ∧ HasCompactSupport g' ∧
      g =ᵐ[volume] g' ∧ HasWeakPartial f g' i := by
  let g' := (tsupport f).indicator g
  have hge : g =ᵐ[volume] g' := by
    filter_upwards [h.ae_eq_zero_off_support (hg.locallyIntegrable (by norm_num))] with x hx
    by_cases hxf : x ∈ tsupport f
    · simp [g', hxf]
    · simp [g', hxf, hx hxf]
  refine ⟨g', hg.ae_eq hge, ?_, hge, h.congr (Filter.EventuallyEq.refl _ _) hge⟩
  exact HasCompactSupport.of_support_subset_isCompact hfc support_indicator_subset

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
