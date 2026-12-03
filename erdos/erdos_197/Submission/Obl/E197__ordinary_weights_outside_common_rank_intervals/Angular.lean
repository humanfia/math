import Submission.Lib.PhaseFibreGeometry
import Submission.Obl.E197__balanced_arcs_of_full_model.RankProjection
import Submission.Obl.E197__half_arc_at_two_varying_ranks.FibreHaar
import Submission.Obl.E197__half_arc_at_two_varying_ranks.FlowSections
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.RankSupport

namespace Submission.Obl.E197__ordinary_weights_outside_common_rank_intervals

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal
open Submission.Lib RankedDilation ResidueArcs PhaseFibreGeometry
open Submission.Obl.E197__half_arc_at_two_varying_ranks
open Submission.Obl.E197__balanced_arcs_of_full_model (fibre_rank_law)
open Submission.Obl.E197__exists_flow_detecting_residue_arcs (ordinary_fibre_disintegration)

noncomputable section
abbrev ordinary (m : Model) := projectLaw m.ordinaryCoordinate m.law

local instance (m : Model) : IsMarkovKernel (fibre m) := fibre_markov m
local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

/-- A nonconstant angular rank occupies at most half of the ordinary Haar coset.
The projected colour weight is bounded by the measure of its positive support. -/
theorem common_of_above_half {e : Bool → ℕ → ℕ} {m : Model} (he : AvoidingPartition e)
    (hm : m.Full e) (c : Bool) :
    ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ x ∂expMeasure 1,
      1/2 < weight (ordinary m) m.ordinaryHaar c (x,s) →
        LayerCommon (ordinary m) m.ordinaryHaar c (x,s) := by
  let K := ordinaryKernel m
  have hK := isClosed_ordinaryKernel hm.1
  let : SecondCountableTopology (AddCircle (1 : ℝ)) := EMetric.secondCountable_of_sigmaCompact _
  let : SecondCountableTopology Phase := inferInstanceAs (SecondCountableTopology (ℕ → AddCircle (1 : ℝ)))
  let : SecondCountableTopology (ordinaryKernel m) := TopologicalSpace.Subtype.secondCountableTopology _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let H : Measure K := Measure.addHaarMeasure ⊤
  let : IsProbabilityMeasure H := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  obtain ⟨_, _, hclosed, _, hmass, hsupport, hinv, _, _, _, hbase, _⟩ := hm.1
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  obtain ⟨u, hu, hd⟩ := exists_dense_flow hm.1
  let flow := K.subtype.comp u
  have hf : Continuous flow := continuous_subtype_val.comp hu
  have charts := ae_fibre_chart m (ordinaryProjection m) (continuous_ordinaryProjection m) K
    (fun _ ↦ Iff.rfl) u hu hd H hclosed hsupport hinv (ordinary_fibre_disintegration hm)
  have reflect := ae_ordinary_fibre_of_ae_base hm
    (ae_isExtremalOrConstant_on_flow_of_isFull he.2 hm c flow hf (fun t ↦ (u t).property.1))
  have common := ae_layerCommon_of_fibre_const hm c (phaseRank m c)
    (ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull he.2 hm c).1
  have bounded := ae_ordinary_fibre_of_ae_base hm (ae_phaseWeight_le_one hbase c)
  filter_upwards [charts, reflect, common, bounded, fibre_rank_law he hm c] with s chart hr hc hb hl
  obtain ⟨a, _, _, hchart⟩ := chart
  let L (k : K) := a+(k:Phase)
  change MeasurePreserving L H (fibre m s) at hchart
  have hemb : MeasurableEmbedding L := (MeasurableEquiv.addLeft a).measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe hK.measurableSet)
  filter_upwards [hr, hc, hb, hl] with x href hcom hbound hlaw hheavy
  by_contra hnon
  let w (z : Phase) := weight m.law m.haar c (x,z)
  let r (z : Phase) := phaseRank m c (x,z)
  let S := {k : K | 0 < w (L k)}
  have hw : Measurable w := (measurable_phaseWeight m c).comp measurable_prodMk_left
  have hr : Measurable r := (measurable_phaseRank m c).comp measurable_prodMk_left
  have hS : MeasurableSet S := measurableSet_lt measurable_const (hw.comp hchart.measurable)
  have hvar : ¬ ∃ v, ∀ᵐ k ∂H.restrict S, r (L k) = v := by
    rintro ⟨v,hv⟩
    apply hnon (hcom v ?_)
    change ∀ᵐ z ∂fibre m s, 0 < w z → r z = v
    rw [← hchart.map_eq, hemb.ae_map_iff]
    exact (ae_restrict_iff' hS).mp hv
  have pack := measure_le_half_of_ae_rank_reflection_on_flow H u hu hd hS
    (hr.comp hchart.measurable) hvar (by
      filter_upwards [hchart.quasiMeasurePreserving.ae href] with k hk
      filter_upwards [hk] with t ht
      simpa only [S, mem_ofPred_eq, w, r, L, comp_apply, flow, AddMonoidHom.comp_apply,
        AddSubgroup.subtype_apply, AddSubgroup.coe_add, add_assoc] using ht)
  change ENNReal.ofReal (weight (ordinary m) m.ordinaryHaar c (x,s)) •
    (layerRanks (ordinary m) c).condKernel (x,s) =
      ((fibre m s).withDensity (fun z ↦ ENNReal.ofReal (w z))).map r at hlaw
  have mass := congrArg (fun ν : Measure ℝ ↦ ν univ) hlaw
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, Measure.map_apply hr MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at mass
  change ENNReal.ofReal (weight (ordinary m) m.ordinaryHaar c (x,s)) =
    ∫⁻ z, ENNReal.ofReal (w z) ∂fibre m s at mass
  rw [← hchart.map_eq, lintegral_map hw.ennreal_ofReal hchart.measurable] at mass
  have le : (fun k : K ↦ ENNReal.ofReal (w (L k))) ≤ᵐ[H] S.indicator (fun _ ↦ (1:ℝ≥0∞)) := by
    filter_upwards [hchart.quasiMeasurePreserving.ae hbound] with k hk
    by_cases h : k ∈ S
    · simpa only [indicator_of_mem h, ← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hk
    · rw [indicator_of_notMem h]
      exact (ENNReal.ofReal_eq_zero.mpr (le_of_not_gt h)).le
  have hle := lintegral_mono_ae le
  rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ, one_mul] at hle
  have bound := mass.le.trans (hle.trans pack.1)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)] at bound
  exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp bound)) hheavy

end
end Submission.Obl.E197__ordinary_weights_outside_common_rank_intervals
