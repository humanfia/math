import Mathlib

/-! Averaging a kernel over compact fibres and identifying it by its rectangle integrals. -/

namespace Submission.Obl.E197__ordinary_rank_sections_reflection

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

variable {X Y Z T : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace T]

/-- Disintegration along a map supplies a lift even for a conull property stated
with quantifiers over kernels or arbitrary null exceptions. -/
theorem ae_lift_good [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → Y} (hf : Measurable f)
    {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) : ∀ᵐ y ∂μ.map f, ∃ x, f x = y ∧ P x := by
  let η := condDistrib id f μ
  have hj : μ.map f ⊗ₘ η = μ.map fun x ↦ (f x,x) :=
    compProd_map_condDistrib hf.aemeasurable measurable_id.aemeasurable
  have hpair : ∀ᵐ z ∂μ.map f ⊗ₘ η, f z.2 = z.1 ∧ P z.2 := by
    rw [hj]
    refine ((ae_map_iff (hf.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)).mpr
        (Eventually.of_forall fun _ ↦ rfl)).and ?_
    have hs : MeasurePreserving Prod.snd (μ.map fun x ↦ (f x,x)) μ :=
      ⟨measurable_snd, by rw [Measure.map_map measurable_snd (f := fun x ↦ (f x,x)) (hf.prodMk measurable_id)]; exact Measure.map_id⟩
    exact hs.quasiMeasurePreserving.ae hP
  exact (Measure.ae_ae_of_ae_compProd hpair).mono fun y hy ↦ hy.exists

/-- Average the translated kernels with respect to a probability on the translations. -/
def averaged (ν : Measure T) [IsProbabilityMeasure ν] (κ : Kernel X Z) (a : X × T → X)
    (ha : Measurable a) : Kernel X Z where
  toFun x := ν.bind fun t ↦ κ (a (x,t))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have he (x : X) : (ν.bind fun t ↦ κ (a (x,t))) B = ∫⁻ t, κ (a (x,t)) B ∂ν :=
      Measure.bind_apply hB ((κ.measurable.comp (ha.comp measurable_prodMk_left)).aemeasurable)
    simp_rw [he]
    exact ((κ.measurable_coe hB).comp ha).lintegral_prod_right'

theorem averaged_apply (ν : Measure T) [IsProbabilityMeasure ν] (κ : Kernel X Z)
    {a : X × T → X} (ha : Measurable a) (x : X) {B : Set Z} (hB : MeasurableSet B) :
    averaged ν κ a ha x B = ∫⁻ t, κ (a (x,t)) B ∂ν :=
  Measure.bind_apply hB ((κ.measurable.comp (ha.comp measurable_prodMk_left)).aemeasurable)

theorem finite_averaged (ν : Measure T) [IsProbabilityMeasure ν] (κ : Kernel X Z)
    [IsFiniteKernel κ] {a : X × T → X} (ha : Measurable a) :
    IsFiniteKernel (averaged ν κ a ha) := by
  refine ⟨κ.bound, κ.bound_lt_top, fun x ↦ ?_⟩
  rw [averaged_apply ν κ ha x MeasurableSet.univ]
  exact (lintegral_mono fun t ↦ κ.measure_le_bound (a (x,t)) univ).trans (by simp)

/-- If a finite kernel is constant on the fibres of a measurable projection and
has the correct rectangle integrals, it is the pullback of the projected kernel. -/
theorem ae_factor_kernel [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y]
    [MeasurableSpace.CountablyGenerated Z] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → Y} (hf : Measurable f) (k : Kernel X Z) (l : Kernel Y Z)
    [IsFiniteKernel k] [IsFiniteKernel l]
    (hconst : ∀ x x', f x = f x' → k x = k x')
    (hint : ∀ S : Set Y, MeasurableSet S → ∀ B : Set Z, MeasurableSet B →
      ∫⁻ x in f ⁻¹' S, k x B ∂μ = ∫⁻ y in S, l y B ∂μ.map f) :
    ∀ᵐ x ∂μ, k x = l (f x) := by
  let η := condDistrib id f μ
  have hj : μ.map f ⊗ₘ η = μ.map fun x ↦ (f x,x) :=
    compProd_map_condDistrib hf.aemeasurable measurable_id.aemeasurable
  have hl : k ∘ₖ η =ᵐ[μ.map f] l := by
    apply Kernel.ae_eq_of_compProd_eq
    apply Measure.ext_prod
    intro S B hS hB
    rw [Measure.compProd_apply_prod hS hB, Measure.compProd_apply_prod hS hB, ← hint S hS B hB]
    simp_rw [Kernel.comp_apply' _ _ _ hB]
    let g (p : Y × X) := k p.2 B
    have hg : Measurable g := (k.measurable_coe hB).comp measurable_snd
    have he := Measure.setLIntegral_compProd (μ := μ.map f) (κ := η) hg hS MeasurableSet.univ
    rw [hj, setLIntegral_map (g := fun x ↦ (f x,x)) (hS.prod MeasurableSet.univ) hg (hf.prodMk measurable_id)] at he
    simpa [g, prod_univ, ← preimage_comp, Function.comp_def] using he.symm
  have hfib : ∀ᵐ y ∂μ.map f, ∀ᵐ z ∂η y, f z = y := by
    apply Measure.ae_ae_of_ae_compProd (p := fun yz ↦ f yz.2 = yz.1)
    rw [hj]
    exact (ae_map_iff (hf.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)).mpr (.of_forall fun _ ↦ rfl)
  filter_upwards [ae_of_ae_map hf.aemeasurable hl, ae_of_ae_map hf.aemeasurable hfib] with x hx hfx
  rw [← hx, Kernel.comp_apply]
  have := Measure.bind_congr_right (hfx.mono fun z hz ↦ hconst z x hz)
  simpa only [Measure.bind_const, measure_univ, one_smul] using this.symm

end
end Submission.Obl.E197__ordinary_rank_sections_reflection
