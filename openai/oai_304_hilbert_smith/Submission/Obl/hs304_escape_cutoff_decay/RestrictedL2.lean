-- Adapted from this LOT tree, x0339, commit a174047, Submission/Obl/hs304_lie_of_nss/RestrictedL2.lean.
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Restrict

/-! Isometric transport between a restricted real L2 space and the corresponding subtype. -/

namespace Submission.Obl.hs304_escape_cutoff_decay

open MeasureTheory

noncomputable section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (s : Set X) (hs : MeasurableSet s)

include hs

/-- Subtype inclusion preserves the induced measure and the restricted ambient measure. -/
theorem subtypeMeasurePreserving :
    MeasurePreserving ((↑) : s → X) (μ.comap ((↑) : s → X)) (μ.restrict s) :=
  ⟨measurable_subtype_coe, map_comap_subtype_coe hs μ⟩

lemma isFiniteMeasure_subtype [IsFiniteMeasure (μ.restrict s)] :
    IsFiniteMeasure (μ.comap ((↑) : s → X)) := by
  have H : (μ.restrict s).comap ((↑) : s → X) = μ.comap ((↑) : s → X) := by
    rw [(MeasurableEmbedding.subtype_coe hs).comap_restrict]
    simp
  rw [← H]
  infer_instance

/-- Pull an ambient restricted L2 function back to the subtype. -/
def restrictedL2Isometry :
    Lp ℝ 2 (μ.restrict s) →ₗᵢ[ℝ] Lp ℝ 2 (μ.comap ((↑) : s → X)) :=
  Lp.compMeasurePreservingₗᵢ ℝ ((↑) : s → X) (subtypeMeasurePreserving μ s hs)

lemma restrictedL2Isometry_ae (f : Lp ℝ 2 (μ.restrict s)) :
    restrictedL2Isometry μ s hs f =ᵐ[μ.comap ((↑) : s → X)] (fun x : s => f x) :=
  Lp.coeFn_compMeasurePreserving f (subtypeMeasurePreserving μ s hs)

lemma restrictedL2Isometry_surjective :
    Function.Surjective (restrictedL2Isometry μ s hs) := by
  classical
  intro f
  let F : X → ℝ := Function.extend ((↑) : s → X) f (fun _ => 0)
  have hF : MemLp F 2 (μ.restrict s) := by
    rw [← map_comap_subtype_coe hs μ,
      (MeasurableEmbedding.subtype_coe hs).memLp_map_measure_iff]
    simpa only [Function.comp_def, F, Subtype.val_injective.extend_apply] using Lp.memLp f
  refine ⟨hF.toLp F, Lp.ext ?_⟩
  have H := (subtypeMeasurePreserving μ s hs).quasiMeasurePreserving.ae_eq_comp hF.coeFn_toLp
  filter_upwards [restrictedL2Isometry_ae μ s hs (hF.toLp F), H] with x hx hF'
  apply hx.trans (hF'.trans ?_)
  exact Subtype.val_injective.extend_apply (f : s → ℝ) (fun _ : X => 0) x

/-- The restricted ambient L2 space and subtype L2 space are linearly isometric. -/
def restrictedL2Equiv :
    Lp ℝ 2 (μ.restrict s) ≃ₗᵢ[ℝ] Lp ℝ 2 (μ.comap ((↑) : s → X)) :=
  LinearIsometryEquiv.ofSurjective (restrictedL2Isometry μ s hs)
    (restrictedL2Isometry_surjective μ s hs)

lemma restrictedL2Equiv_ae (f : Lp ℝ 2 (μ.restrict s)) :
    restrictedL2Equiv μ s hs f =ᵐ[μ.comap ((↑) : s → X)] (fun x : s => f x) :=
  restrictedL2Isometry_ae μ s hs f

lemma restrictedL2Equiv_symm_ae (f : Lp ℝ 2 (μ.comap ((↑) : s → X))) :
    ∀ᵐ x ∂μ.restrict s, ∀ hx : x ∈ s,
      (restrictedL2Equiv μ s hs).symm f x = f ⟨x, hx⟩ := by
  apply (ae_restrict_iff_subtype hs).mpr
  have H := restrictedL2Equiv_ae μ s hs ((restrictedL2Equiv μ s hs).symm f)
  rw [LinearIsometryEquiv.apply_symm_apply] at H
  filter_upwards [H] with x hx
  intro hx'
  exact hx.symm

/-- Extend a restricted L2 function by zero outside its measurable set. -/
def extendRestrictedL2 (f : Lp ℝ 2 (μ.restrict s)) : Lp ℝ 2 μ :=
  ((memLp_indicator_iff_restrict hs).mpr (Lp.memLp f)).toLp (s.indicator f)

lemma extendRestrictedL2_ae (f : Lp ℝ 2 (μ.restrict s)) :
    extendRestrictedL2 μ s hs f =ᵐ[μ] s.indicator f :=
  MemLp.coeFn_toLp _

/-- Extension by zero is a linear isometry into the ambient L2 space. -/
def zeroExtendRestrictedL2 : Lp ℝ 2 (μ.restrict s) →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun := extendRestrictedL2 μ s hs
  map_add' f g := by
    apply Lp.ext
    have H := (ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_add f g)
    filter_upwards [extendRestrictedL2_ae μ s hs (f + g),
      Lp.coeFn_add (extendRestrictedL2 μ s hs f) (extendRestrictedL2 μ s hs g),
      extendRestrictedL2_ae μ s hs f, extendRestrictedL2_ae μ s hs g, H] with x h1 h2 hf hg hx
    rw [h1, h2]
    simp only [Pi.add_apply]
    rw [hf, hg]
    by_cases hxs : x ∈ s
    · simpa only [Set.indicator_of_mem hxs, Pi.add_apply] using hx
    · simp only [Set.indicator_of_notMem hxs, add_zero]
  map_smul' c f := by
    change extendRestrictedL2 μ s hs (c • f) = c • extendRestrictedL2 μ s hs f
    apply Lp.ext
    have H := (ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_smul c f)
    filter_upwards [extendRestrictedL2_ae μ s hs (c • f),
      Lp.coeFn_smul c (extendRestrictedL2 μ s hs f),
      extendRestrictedL2_ae μ s hs f, H] with x h1 h2 hf hx
    rw [h1, h2]
    simp only [Pi.smul_apply]
    rw [hf]
    by_cases hxs : x ∈ s
    · simpa only [Set.indicator_of_mem hxs, Pi.smul_apply] using hx
    · simp only [Set.indicator_of_notMem hxs, smul_zero]
  norm_map' f := by
    change ‖extendRestrictedL2 μ s hs f‖ = ‖f‖
    rw [extendRestrictedL2, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs]
    rfl

lemma zeroExtendRestrictedL2_ae (f : Lp ℝ 2 (μ.restrict s)) :
    zeroExtendRestrictedL2 μ s hs f =ᵐ[μ] s.indicator f :=
  extendRestrictedL2_ae μ s hs f

lemma zeroExtendRestrictedL2_nonneg (f : Lp ℝ 2 (μ.restrict s))
    (hf : ∀ᵐ x ∂μ.restrict s, 0 ≤ f x) :
    ∀ᵐ x ∂μ, 0 ≤ zeroExtendRestrictedL2 μ s hs f x := by
  have H := (ae_restrict_iff' hs).mp hf
  filter_upwards [zeroExtendRestrictedL2_ae μ s hs f, H] with x hx hfx
  rw [hx]
  by_cases hxs : x ∈ s
  · simpa only [Set.indicator_of_mem hxs] using hfx hxs
  · simp only [Set.indicator_of_notMem hxs, le_refl]

lemma zeroExtendRestrictedL2_zero_off (f : Lp ℝ 2 (μ.restrict s)) :
    ∀ᵐ x ∂μ, x ∉ s → zeroExtendRestrictedL2 μ s hs f x = 0 := by
  filter_upwards [zeroExtendRestrictedL2_ae μ s hs f] with x hx hxs
  exact hx.trans (Set.indicator_of_notMem hxs _)

lemma integral_zeroExtendRestrictedL2 (f : Lp ℝ 2 (μ.restrict s)) :
    (∫ x, zeroExtendRestrictedL2 μ s hs f x ∂μ) = ∫ x, f x ∂μ.restrict s := by
  rw [integral_congr_ae (zeroExtendRestrictedL2_ae μ s hs f), integral_indicator hs]

lemma integral_mul_zeroExtendRestrictedL2 (f : Lp ℝ 2 (μ.restrict s)) (h : X → ℝ) :
    (∫ x, h x * zeroExtendRestrictedL2 μ s hs f x ∂μ) =
      ∫ x, h x * f x ∂μ.restrict s := by
  calc
    (∫ x, h x * zeroExtendRestrictedL2 μ s hs f x ∂μ) =
        ∫ x, s.indicator (fun x => h x * f x) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [zeroExtendRestrictedL2_ae μ s hs f] with x hx
      rw [hx]
      by_cases hxs : x ∈ s
      · simp only [Set.indicator_of_mem hxs]
      · simp only [Set.indicator_of_notMem hxs, mul_zero]
    _ = ∫ x, h x * f x ∂μ.restrict s := integral_indicator hs

end
end Submission.Obl.hs304_escape_cutoff_decay
