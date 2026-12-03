import Mathlib
import ChallengeDeps
import Submission.Lib.LayerHalfArcs
import Submission.Lib.RankedDilation
import Submission.Obl.E197__half_arc_at_two_varying_ranks.FibreHaar
import Submission.Obl.E197__half_arc_at_two_varying_ranks.RankDisintegration
import Submission.Obl.E197__half_arc_at_two_varying_ranks.FlowSections
import Submission.Obl.E197__half_arc_at_two_varying_ranks.LayerPacking

open MeasureTheory ProbabilityTheory Filter Function Set
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs Submission.Lib.PhaseFibreGeometry
open Submission.Obl.E197__half_arc_at_two_varying_ranks
open Submission.Obl.E197__exists_flow_detecting_residue_arcs (ordinary_fibre_disintegration)

theorem Submission.E197.half_arc_at_two_varying_ranks : ∀ (e : Bool → ℕ → ℕ) (m : Submission.Lib.RankedDilation.Model), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full m e → ∀ᵐ s ∂Submission.Lib.RankedDilation.Model.ordinaryHaar m, ∀ᵐ x ∂ProbabilityTheory.expMeasure 1, Submission.Lib.LayerHalfArcs.BothVary m s x → ∃ (γ : ℕ →₀ ℤ) (θ : AddCircle (1 : ℝ)), Submission.Lib.LayerHalfArcs.NontrivialOnConnected m γ ∧ Submission.Lib.LayerHalfArcs.ArcAt m s x γ θ := by
  intro e m he hm
  obtain ⟨_, _, hclosed, _, hmass, hsupport, hinv, _, _, _, hbase, _, _⟩ := hm.1
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  let H := ordinaryKernel m
  let : CompactSpace H := isCompact_iff_compactSpace.mp (isClosed_ordinaryKernel hm.1).isCompact
  let μ : Measure H := Measure.addHaarMeasure ⊤
  let : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  obtain ⟨u, hu, hd⟩ := exists_dense_flow hm.1
  let flow := H.subtype.comp u
  have hflow : Continuous flow := continuous_subtype_val.comp hu
  have hchart := ae_fibre_chart m (ordinaryProjection m) (continuous_ordinaryProjection m) H
    (fun _ ↦ Iff.rfl) u hu hd μ hclosed hsupport hinv (ordinary_fibre_disintegration hm)
  have hsections (c : Bool) := ae_ordinary_fibre_of_ae_base hm
    (ae_isExtremalOrConstant_on_flow_of_isFull he.2 hm c flow hflow (fun t ↦ (u t).property.1))
  have hcommon (c : Bool) := ae_layerCommon_of_fibre_const hm c (phaseRank m c)
    (ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull he.2 hm c).1
  have hsum := ae_ordinary_fibre_of_ae_base hm (ae_phaseWeight_false_add_phaseWeight_true_eq_one hbase)
  filter_upwards [hchart, ae_all_iff.mpr hsections, ae_all_iff.mpr hcommon, hsum] with s hs hf hc hw
  obtain ⟨a, _, _, chart⟩ := hs
  have hemb : MeasurableEmbedding (fun h : H ↦ a + h) :=
    (MeasurableEquiv.addLeft a).measurableEmbedding.comp
      (MeasurableEmbedding.subtype_coe (isClosed_ordinaryKernel hm.1).measurableSet)
  filter_upwards [ae_all_iff.mpr hf, ae_all_iff.mpr hc, hw] with x hx hcx hsumx
  intro hvary
  let r (c : Bool) (h : H) := phaseRank m c (x,a+h)
  apply arc_of_fibre_reflection hm.1 s x a μ chart u hu hd r
  · intro c
    exact (measurable_phaseRank m c).comp
      (measurable_const.prodMk (measurable_const.add measurable_subtype_coe))
  · intro c
    rintro ⟨v,hv⟩
    have hnc : ¬ LayerCommon (projectLaw m.ordinaryCoordinate m.law) m.ordinaryHaar c (x,s) := by
      cases c
      · exact hvary.1
      · exact hvary.2
    apply hnc (hcx c v ?_)
    change ∀ᵐ p ∂fibreLaw m s, 0 < weight m.law m.haar c (x,p) → phaseRank m c (x,p) = v
    rw [← chart.map_eq, hemb.ae_map_iff]
    exact hv
  · intro c
    filter_upwards [chart.quasiMeasurePreserving.ae (hx c)] with h hh
    filter_upwards [hh] with t ht
    simpa only [r, flow, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply, AddSubgroup.coe_add,
      add_assoc] using ht
  · exact chart.quasiMeasurePreserving.ae (p := fun p : Phase ↦
      weight m.law m.haar false (x,p) + weight m.law m.haar true (x,p) = 1) hsumx
