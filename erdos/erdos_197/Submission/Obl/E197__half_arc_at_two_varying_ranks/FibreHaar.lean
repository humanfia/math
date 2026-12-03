import Submission.Lib.PhaseFlows
import Submission.Lib.ResidueArcs
import Submission.Lib.LayerHalfArcs

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks

open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs
open Filter MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal
noncomputable section

/-- Uniqueness of disintegration transfers translations in the kernel of the
projection to the conditional measures. -/
private theorem ae_fibre_translate (π : Phase →+ Phase) (hπ : Measurable π)
    (μ ν : Measure Phase) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel Phase Phase) [IsMarkovKernel κ]
    (hd : ν ⊗ₘ κ = μ.map (fun z ↦ (π z, z))) (a : Phase) (ha : π a = 0)
    (hp : MeasurePreserving (fun z ↦ z+a) μ μ) :
    ∀ᵐ s ∂ν, MeasurePreserving (fun z ↦ z+a) (κ s) (κ s) := by
  let F (z : Phase) := z+a
  let g (z : Phase) := (π z,z)
  have hF : Measurable F := measurable_add_const _
  have hg : Measurable g := hπ.prodMk measurable_id
  have comm : Prod.map (id : Phase → Phase) F ∘ g = g ∘ F := by
    funext z; simp [g, F, map_add, ha]
  have hk : ν ⊗ₘ (κ.map F) = ν ⊗ₘ κ := by
    rw [Measure.compProd_map hF, hd, Measure.map_map (measurable_id.prodMap hF) hg, comm,
      ← Measure.map_map hg hF, hp.map_eq]
  filter_upwards [Kernel.ae_eq_of_compProd_eq hk] with s hs
  exact ⟨hF, (Kernel.map_apply κ hF s).symm.trans hs⟩

/-- A probability measure supported on one coset and invariant under its subgroup
is the pushforward of normalized Haar measure from the subgroup. -/
private theorem translated_haar (H : AddSubgroup Phase) (haarH : Measure H)
    [IsProbabilityMeasure haarH] [haarH.IsAddLeftInvariant] (ν : Measure Phase) [IsProbabilityMeasure ν]
    (a : Phase) (hsupp : ∀ᵐ z ∂ν, z-a ∈ H)
    (hinv : ∀ h : H, MeasurePreserving (fun z : Phase ↦ z+h) ν ν) :
    MeasurePreserving (fun h : H ↦ a + h) haarH ν := by
  refine ⟨measurable_const.add measurable_subtype_coe, ?_⟩
  ext S hS
  let E := {hz : H × Phase | hz.2 + (hz.1 : Phase) ∈ S}
  have hE : MeasurableSet E := (measurable_snd.add (measurable_subtype_coe.comp measurable_fst)) hS
  have hmass : (haarH.prod ν) E = ν S := by
    rw [Measure.prod_apply hE]
    simp only [show ∀ h : H, ν (Prod.mk h ⁻¹' E) = ν S from
      fun h ↦ (hinv h).measure_preimage hS.nullMeasurableSet, lintegral_const, measure_univ, mul_one]
  rw [← hmass, Measure.prod_apply_symm hE, Measure.map_apply (f := fun h : H ↦ a + h) (by fun_prop) hS]
  let T := (fun h : H ↦ a + h) ⁻¹' S
  have hT : MeasurableSet T := (measurable_const.add measurable_subtype_coe) hS
  change haarH T = ∫⁻ z, haarH ((fun h : H ↦ (h,z)) ⁻¹' E) ∂ν
  calc
    haarH T = ∫⁻ _ : Phase, haarH T ∂ν := by simp
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hsupp] with z hz
      let b : H := ⟨z-a,hz⟩
      have he : ((fun h : H ↦ (h,z)) ⁻¹' E) = (fun h : H ↦ b+h) ⁻¹' T := by
        ext h
        change z + (h : Phase) ∈ S ↔ a + ((z-a) + (h : Phase)) ∈ S
        have : a + ((z-a) + (h : Phase)) = z+h := by abel
        rw [this]
      rw [he, (measurePreserving_add_left haarH b).measure_preimage hT.nullMeasurableSet]

/-- Disintegration of Haar along the ordinary projection yields almost
everywhere the translate of Haar on its kernel. -/
theorem ae_fibre_chart (m : Model) (π : Phase →+ Phase) (hπ : Continuous π)
    (H : AddSubgroup Phase) (hH : ∀ z, z ∈ H ↔ z ∈ m.group ∧ π z = 0)
    (u : ℝ →+ H) (hu : Continuous u) (hdense : DenseRange u)
    (haarH : Measure H) [IsProbabilityMeasure haarH] [haarH.IsAddLeftInvariant]
    [IsFiniteMeasure m.ordinaryHaar] [IsFiniteMeasure m.haar]
    (hg : IsClosed (m.group : Set Phase)) (hs : ∀ᵐ z ∂m.haar, z ∈ m.group)
    (hi : ∀ z ∈ m.group, m.haar.map (fun p ↦ z+p) = m.haar)
    (hd : m.ordinaryHaar ⊗ₘ fibre m = m.haar.map (fun z ↦ (π z,z))) :
    ∀ᵐ s ∂m.ordinaryHaar, ∃ a : Phase, a ∈ m.group ∧ π a = s ∧
      MeasurePreserving (fun h : H ↦ a + h) haarH (Submission.Lib.LayerHalfArcs.fibreLaw m s) := by
  let : IsMarkovKernel (fibre m) := fibre_markov m
  let v := H.subtype.comp (u.comp (Rat.castHom ℝ).toAddMonoidHom)
  have htr (q : ℚ) : ∀ᵐ s ∂m.ordinaryHaar, MeasurePreserving (fun z ↦ z + v q) (fibre m s) (fibre m s) := by
    have hm := (hH (v q)).mp (u (q : ℝ)).property
    exact ae_fibre_translate π hπ.measurable _ _ _ hd _ hm.2
      ⟨measurable_add_const _, by simpa only [add_comm] using hi _ hm.1⟩
  have hset : MeasurableSet {sz : Phase × Phase | sz.2 ∈ m.group ∧ π sz.2 = sz.1} :=
    (measurable_snd hg.measurableSet).inter (measurableSet_eq_fun (hπ.measurable.comp measurable_snd) measurable_fst)
  have hsupp : ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ z ∂fibre m s, z ∈ m.group ∧ π z = s := by
    apply (Measure.ae_compProd_iff hset).mp
    rw [hd]
    apply (ae_map_iff (hπ.measurable.prodMk measurable_id).aemeasurable hset).mpr
    exact hs.mono fun z hz ↦ ⟨hz,rfl⟩
  filter_upwards [ae_all_iff.mpr htr, hsupp] with s hrat hcoset
  obtain ⟨a, ha, hπa⟩ := hcoset.exists
  refine ⟨a, ha, hπa, translated_haar H haarH (fibre m s) a ?_ ?_⟩
  · exact hcoset.mono fun z ⟨hz, hπz⟩ ↦ (hH _).mpr ⟨m.group.sub_mem hz ha, by rw [map_sub, hπz, hπa, sub_self]⟩
  · intro h
    refine Submission.Lib.PhaseFlows.preserving_of_annihilators v.range _ ?_ h ?_
    · rintro _ ⟨q, rfl⟩; simpa only [add_comm] using (hrat q).map_eq
    · intro γ hγ
      have hden : DenseRange (fun q : ℚ ↦ u (q : ℝ)) := hdense.comp Rat.denseRange_cast hu
      exact hden.induction_on h (isClosed_eq
        ((Submission.Lib.PhaseFlows.continuous_characterValue _).comp continuous_subtype_val) continuous_const)
        fun q ↦ hγ _ ⟨q,rfl⟩

end
end Submission.Obl.E197__half_arc_at_two_varying_ranks
