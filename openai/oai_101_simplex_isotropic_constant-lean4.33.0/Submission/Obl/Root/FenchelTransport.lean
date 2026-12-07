import Submission.Obl.Root.FenchelBasic

/-! Original differentiable transport comparison: x0024, b02dfc8.
Almost-everywhere differentiability extension: x0119. -/

open MeasureTheory Filter Topology InnerProductSpace

namespace Submission.Obl.Root

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- A convex-gradient transport maximizes the source-target correlation among
maps with the same law. Equality determines the transport almost everywhere. -/
theorem fenchel_transport_comparison_ae {μ : Measure E} {φ : E → ℝ} {G : E → E}
    (hc : ConvexOn ℝ Set.univ φ) (hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ φ x)
    (hmF : AEMeasurable (gradient φ) μ) (hmG : AEMeasurable G μ)
    (hiφ : Integrable φ μ)
    (hiF : Integrable (fun x => inner ℝ x (gradient φ x)) μ)
    (hiG : Integrable (fun x => inner ℝ x (G x)) μ)
    (hmap : Measure.map (gradient φ) μ = Measure.map G μ) :
    (∫ x, inner ℝ x (G x) ∂μ) ≤ ∫ x, inner ℝ x (gradient φ x) ∂μ ∧
      ((∫ x, inner ℝ x (G x) ∂μ) = ∫ x, inner ℝ x (gradient φ x) ∂μ →
        gradient φ =ᵐ[μ] G) := by
  let dual := fun y => (fenchelConjugate φ y).toReal
  have hmC : Measurable (fenchelConjugate φ) := (lowerSemicontinuous_fenchelConjugate φ).measurable
  have hmdual : Measurable dual := measurable_ereal_toReal.comp hmC
  have hedual : ∀ᵐ x ∂μ, dual (gradient φ x) = inner ℝ x (gradient φ x) - φ x := by
    filter_upwards [hd] with x hx
    simp only [dual, fenchelConjugate_gradient hc hx, EReal.toReal_coe]
  have hiDF : Integrable (fun x => dual (gradient φ x)) μ := by
    exact (hiF.sub hiφ).congr (hedual.mono fun x hx => hx.symm)
  have hiD : Integrable dual (Measure.map (gradient φ) μ) :=
    (integrable_map_measure hmdual.aestronglyMeasurable hmF).2 hiDF
  have hiDG : Integrable (fun x => dual (G x)) μ := by
    rw [hmap] at hiD
    exact hiD.comp_aemeasurable hmG
  have hint : (∫ x, dual (G x) ∂μ) =
      (∫ x, inner ℝ x (gradient φ x) ∂μ) - ∫ x, φ x ∂μ := by
    rw [← integral_map hmG hmdual.aestronglyMeasurable, ← hmap,
      integral_map hmF hmdual.aestronglyMeasurable]
    rw [integral_congr_ae hedual]
    exact integral_sub hiF hiφ
  have hfinite : ∀ᵐ x ∂μ, fenchelConjugate φ (G x) ≠ ⊤ := by
    have hfin : ∀ᵐ y ∂Measure.map (gradient φ) μ, fenchelConjugate φ y ≠ ⊤ := by
      apply (ae_map_iff hmF (measurableSet_eq_fun hmC measurable_const).compl).2
      filter_upwards [hd] with x hx
      show fenchelConjugate φ (gradient φ x) ≠ ⊤
      rw [fenchelConjugate_gradient hc hx]
      exact EReal.coe_ne_top _
    rw [hmap] at hfin
    exact ae_of_ae_map hmG hfin
  let gap := fun x => φ x + dual (G x) - inner ℝ x (G x)
  have higap : Integrable gap μ := (hiφ.add hiDG).sub hiG
  have hgap0 : ∀ᵐ x ∂μ, 0 ≤ gap x := hfinite.mono fun x hx =>
    sub_nonneg.2 (fenchel_inequality_of_ne_top φ x (G x) hx)
  have hgapI : (∫ x, gap x ∂μ) =
      (∫ x, inner ℝ x (gradient φ x) ∂μ) - ∫ x, inner ℝ x (G x) ∂μ := by
    change (∫ x, φ x + dual (G x) - inner ℝ x (G x) ∂μ) = _
    have h := integral_sub (hiφ.add hiDG) hiG
    simp only [Pi.add_apply] at h
    rw [h, integral_add hiφ hiDG, hint]
    ring
  constructor
  · have h := integral_nonneg_of_ae hgap0
    rw [hgapI] at h
    linarith
  · intro he
    have hgzero : (∫ x, gap x ∂μ) = 0 := by rw [hgapI, he, sub_self]
    have hg := (integral_eq_zero_iff_of_nonneg_ae hgap0 higap).1 hgzero
    filter_upwards [hg, hfinite, hd] with x hx hfin hdx
    apply gradient_eq_of_fenchel_equality hdx
    rw [← EReal.coe_toReal hfin (fenchelConjugate_ne_bot φ (G x))]
    congr 1
    change φ x + (fenchelConjugate φ (G x)).toReal - inner ℝ x (G x) = 0 at hx
    linarith

/-- The everywhere differentiable specialization retains the original interface. -/
theorem fenchel_transport_comparison {μ : Measure E} {φ : E → ℝ} {G : E → E}
    (hc : ConvexOn ℝ Set.univ φ) (hd : Differentiable ℝ φ)
    (hmF : AEMeasurable (gradient φ) μ) (hmG : AEMeasurable G μ)
    (hiφ : Integrable φ μ)
    (hiF : Integrable (fun x => inner ℝ x (gradient φ x)) μ)
    (hiG : Integrable (fun x => inner ℝ x (G x)) μ)
    (hmap : Measure.map (gradient φ) μ = Measure.map G μ) :
    (∫ x, inner ℝ x (G x) ∂μ) ≤ ∫ x, inner ℝ x (gradient φ x) ∂μ ∧
      ((∫ x, inner ℝ x (G x) ∂μ) = ∫ x, inner ℝ x (gradient φ x) ∂μ →
        gradient φ =ᵐ[μ] G) :=
  fenchel_transport_comparison_ae hc (Eventually.of_forall hd) hmF hmG hiφ hiF hiG hmap

/-- Uniqueness needs differentiability only almost everywhere. -/
theorem convex_gradient_transport_unique_ae_of_ae_differentiable
    {μ : Measure E} {φ ψ : E → ℝ}
    (hcφ : ConvexOn ℝ Set.univ φ) (hcψ : ConvexOn ℝ Set.univ ψ)
    (hdφ : ∀ᵐ x ∂μ, DifferentiableAt ℝ φ x)
    (hdψ : ∀ᵐ x ∂μ, DifferentiableAt ℝ ψ x)
    (hmφ : AEMeasurable (gradient φ) μ) (hmψ : AEMeasurable (gradient ψ) μ)
    (hiφ : Integrable φ μ) (hiψ : Integrable ψ μ)
    (hiF : Integrable (fun x => inner ℝ x (gradient φ x)) μ)
    (hiG : Integrable (fun x => inner ℝ x (gradient ψ x)) μ)
    (hmap : Measure.map (gradient φ) μ = Measure.map (gradient ψ) μ) :
    gradient φ =ᵐ[μ] gradient ψ := by
  obtain ⟨hFG, heq⟩ := fenchel_transport_comparison_ae hcφ hdφ hmφ hmψ hiφ hiF hiG hmap
  have hGF := (fenchel_transport_comparison_ae hcψ hdψ hmψ hmφ hiψ hiG hiF hmap.symm).1
  exact heq (le_antisymm hFG hGF)

/-- Uniqueness of differentiable convex-gradient transports, with the precise
integrability assumptions needed by Fenchel duality. -/
theorem convex_gradient_transport_unique_ae {μ : Measure E} {φ ψ : E → ℝ}
    (hcφ : ConvexOn ℝ Set.univ φ) (hcψ : ConvexOn ℝ Set.univ ψ)
    (hdφ : Differentiable ℝ φ) (hdψ : Differentiable ℝ ψ)
    (hmφ : AEMeasurable (gradient φ) μ) (hmψ : AEMeasurable (gradient ψ) μ)
    (hiφ : Integrable φ μ) (hiψ : Integrable ψ μ)
    (hiF : Integrable (fun x => inner ℝ x (gradient φ x)) μ)
    (hiG : Integrable (fun x => inner ℝ x (gradient ψ x)) μ)
    (hmap : Measure.map (gradient φ) μ = Measure.map (gradient ψ) μ) :
    gradient φ =ᵐ[μ] gradient ψ :=
  convex_gradient_transport_unique_ae_of_ae_differentiable hcφ hcψ
    (Eventually.of_forall hdφ) (Eventually.of_forall hdψ) hmφ hmψ hiφ hiψ hiF hiG hmap

end Submission.Obl.Root
