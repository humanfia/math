import Submission.Obl.E197__balanced_arcs_of_stable_factor.Ranks

namespace Submission.Obl.E197__balanced_arcs_of_stable_factor

open Submission.Lib.RankInheritance
open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs Submission.Lib.PhaseFlows
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section

def circleArc (cut : ℝ) : Set Angle := ((↑) : ℝ → Angle) '' Ioo cut (cut + 1/2)

def arcSet (γ : Freq) (cut : ℝ) : Set Phase := characterValue γ ⁻¹' circleArc cut

theorem measurable_arcSet (γ : Freq) (cut : ℝ) : MeasurableSet (arcSet γ cut) :=
  (continuous_characterValue γ).measurable (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet

theorem halfArc_iff (ν : Measure Phase) (f : Phase → ℝ) : IsHalfArc ν f ↔
    ∃ (γ : Freq) (cut : ℝ), ν.map (characterValue γ) = volume ∧
      f =ᵐ[ν] (arcSet γ cut).indicator 1 := by
  have h (γ : Freq) (cut : ℝ) (z : Phase) :
      (arcSet γ cut).indicator (1 : Phase → ℝ) z =
      (circleArc cut).indicator (fun _ ↦ (1 : ℝ)) (characterValue γ z) :=
    Set.indicator_comp_right (s := circleArc cut) (g := fun _ ↦ (1 : ℝ)) (characterValue γ)
  constructor <;> rintro ⟨γ,cut,hu,he⟩ <;> refine ⟨γ,cut,hu,?_⟩
  · exact he.mono fun z hz ↦ hz.trans (h γ cut z).symm
  · exact he.mono fun z hz ↦ hz.trans (h γ cut z)

theorem density_indicator {m : Model} {P : Law} {c : Bool} {v : Base} {A : Set Phase}
    (h : ∀ᵐ z ∂fibre m v.2, sectionWeight m P c (v.1,z) = (density P m.haar c (v.1,z)).toReal)
    (hA : (fun z ↦ sectionWeight m P c (v.1,z)) =ᵐ[fibre m v.2] A.indicator 1) :
    (fun z ↦ density P m.haar c (v.1,z)) =ᵐ[fibre m v.2] A.indicator 1 := by
  filter_upwards [h,hA] with z hz he
  have hfin : density P m.haar c (v.1,z) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have eq := (ENNReal.ofReal_toReal hfin).symm.trans (congrArg ENNReal.ofReal (hz.symm.trans he))
  by_cases ha : z ∈ A <;> simpa [indicator_of_mem, indicator_of_notMem,ha] using eq

theorem graph_of_pure_layer {d : Model} {c : Bool} {v : Base} {A : Set Phase}
    (hA : MeasurableSet A)
    (hρ : (fun z ↦ density d.law d.haar c (v.1,z)) =ᵐ[fibre d v.2] A.indicator 1)
    (hdir : ∀ᵐ z ∂fibre d v.2, z ∈ A →
      (layerRanks d.law c).condKernel (v.1,z) = Measure.dirac (rank d c (v.1,z))) :
    colourLayer d d.law c v = ((fibre d v.2).restrict A).map (fun z ↦ (z,rank d c (v.1,z))) := by
  have hR : Measurable (fun z ↦ rank d c (v.1,z)) := (measurable_rank d c).comp measurable_prodMk_left
  apply Measure.ext_of_lintegral
  intro g hg
  rw [layer_apply, Measure.lintegral_compProd hg, lintegral_map hg (show Measurable (fun z ↦ (z,rank d c (v.1,z))) from measurable_id.prodMk hR),
    ← lintegral_indicator hA]
  apply lintegral_congr_ae
  filter_upwards [hρ,hdir] with z hz hr
  rw [Kernel.sectR_apply,massKernel_apply,show density d.law d.haar c (v.1,z) = _ from hz]
  by_cases h : z ∈ A
  · simp only [indicator_of_mem h, Pi.one_apply, one_smul,hr h]
    exact lintegral_dirac' _ (hg.comp measurable_prodMk_left)
  · simp [h]

theorem first_marginal_transport {d m : Model} {P : Law} {i : ℕ → ℕ} {c : Bool} {v : Base}
    (hp : MeasurePreserving (phaseRankMap i) (colourLayer d d.law c v) (colourLayer m P c v)) :
    (colourLayer m P c v).fst = (colourLayer d d.law c v).fst.map (project i) := by
  rw [← hp.map_eq]
  change Measure.map Prod.fst (Measure.map _ _) = Measure.map _ (Measure.map Prod.fst _)
  rw [Measure.map_map measurable_fst hp.measurable, Measure.map_map (measurable_project i) measurable_fst]
  rfl

/-- A half-arc cut out by a character visible on the factor projects to the
same cut of the retained character. -/
theorem descend_visible {d m : Model} {P : Law} {i : ℕ → ℕ} {c : Bool} {v : Base}
    {γ η : Freq} {cut : ℝ} (hchar : ∀ p ∈ d.group, characterValue γ p = characterValue η (project i p))
    (hs : ∀ᵐ z ∂fibre d v.2, z ∈ d.group)
    (hπ : MeasurePreserving (project i) (fibre d v.2) (fibre m v.2))
    (hp : MeasurePreserving (phaseRankMap i) (colourLayer d d.law c v) (colourLayer m P c v))
    (hu : (fibre d v.2).map (characterValue γ) = volume)
    (hρ : (fun z ↦ density d.law d.haar c (v.1,z)) =ᵐ[fibre d v.2] (arcSet γ cut).indicator 1)
    (hsec : ∀ᵐ z ∂fibre m v.2, sectionWeight m P c (v.1,z) = (density P m.haar c (v.1,z)).toReal) :
    IsHalfArc (fibre m v.2) (fun z ↦ sectionWeight m P c (v.1,z)) := by
  apply (halfArc_iff _ _).mpr
  refine ⟨η,cut,?_,?_⟩
  · rw [← hπ.map_eq, Measure.map_map (continuous_characterValue η).measurable hπ.measurable, ← hu]
    exact Measure.map_congr (hs.mono fun z hz ↦ (hchar _ hz).symm)
  have hB := measurable_arcSet η cut
  have hset : arcSet γ cut =ᵐ[fibre d v.2] project i ⁻¹' arcSet η cut :=
    hs.mono fun z hz ↦ (show characterValue γ z ∈ circleArc cut ↔
      characterValue η (project i z) ∈ circleArc cut by rw [hchar _ hz])
  have hmass : (fibre m v.2).withDensity (fun z ↦ density P m.haar c (v.1,z)) =
      (fibre m v.2).withDensity ((arcSet η cut).indicator 1) := by
    rw [← colourLayer_fst, first_marginal_transport hp, colourLayer_fst, withDensity_congr_ae hρ,
      withDensity_indicator_one (measurable_arcSet _ _), Measure.restrict_congr_set hset,
      ← Measure.restrict_map hπ.measurable hB,hπ.map_eq,withDensity_indicator_one hB]
  have hden := (withDensity_eq_iff_of_sigmaFinite ((measurable_density _ _ _).comp measurable_prodMk_left).aemeasurable
    (measurable_one.indicator hB).aemeasurable).mp hmass
  filter_upwards [hsec,hden] with z hz h
  change density P m.haar c (v.1,z) = _ at h
  rw [hz,h]
  by_cases ha : z ∈ arcSet η cut <;> simp [ha]

end
end Submission.Obl.E197__balanced_arcs_of_stable_factor

