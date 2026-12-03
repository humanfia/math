import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Lib.ResidueArcs
import Submission.Obl.E197__half_arc_at_two_varying_ranks.FibreHaar
import Submission.Obl.E197__half_arc_at_two_varying_ranks.FlowSections
import Submission.Obl.E197__balanced_arcs_of_full_model.RankProjection
import Submission.Obl.E197__balanced_arcs_of_full_model.Saturation
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.RankSupport

namespace Submission.Obl.E197__balanced_arcs_of_full_model

open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs Submission.Lib.PhaseFibreGeometry
open Submission.Obl.E197__half_arc_at_two_varying_ranks
open Submission.Obl.E197__exists_flow_detecting_residue_arcs (ordinary_fibre_disintegration)
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

private local instance (m : Model) : IsMarkovKernel (fibre m) := fibre_markov m
private local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

theorem balanced {e : Bool → ℕ → ℕ} {m : Model} (ha : AvoidingPartition e) (hm : m.Full e)
    (c : Bool) : BalancedArcs m m.law c := by
  let K := ordinaryKernel m
  have hK : IsClosed (K : Set Phase) := isClosed_ordinaryKernel hm.1
  let : SecondCountableTopology (AddCircle (1 : ℝ)) := EMetric.secondCountable_of_sigmaCompact _
  let : SecondCountableTopology Phase := inferInstanceAs (SecondCountableTopology (ℕ → AddCircle (1 : ℝ)))
  let : SecondCountableTopology (ordinaryKernel m) := TopologicalSpace.Subtype.secondCountableTopology _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  let H : Measure K := Measure.addHaarMeasure ⊤
  let : IsProbabilityMeasure H := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  let W := weight m.law m.haar c
  let R := phaseRank m c
  have hW : Measurable W := measurable_phaseWeight m c
  have hR : Measurable R := measurable_phaseRank m c
  let P := projectLaw m.ordinaryCoordinate m.law
  obtain ⟨u,hu,hd⟩ := exists_dense_flow hm.1
  let U := K.subtype.comp u
  have hU : Continuous U := continuous_subtype_val.comp hu
  have href := ae_isExtremalOrConstant_on_flow_of_isFull
    ha.2 hm c U hU (fun t ↦ (u t).property.1)
  have hle : ∀ᵐ b ∂(expMeasure 1).prod m.haar, W b ≤ 1 :=
    ae_phaseWeight_le_one (model := m)
      hm.1.2.2.2.2.2.2.2.2.2.2.1 c
  obtain ⟨_, _, hclosed, _, _, hsupport, hinv, _⟩ := hm.1
  have hchart := ae_fibre_chart m (ordinaryProjection m) (continuous_ordinaryProjection m) K
    (fun _ ↦ Iff.rfl) u hu hd H hclosed hsupport hinv (ordinary_fibre_disintegration hm)
  filter_upwards [hchart, fibre_rank_law ha hm c,
    ae_ordinary_fibre_of_ae_base hm href, ae_ordinary_fibre_of_ae_base hm hle,
    ae_ordinary_fibre_of_ae_base hm (sectionWeight_eq_weight m m.law c)] with s hcos law ref le eqw
  obtain ⟨a, _, _, hL⟩ := hcos
  change MeasurePreserving (fun k : K ↦ a + (k : Phase)) H (fibre m s) at hL
  filter_upwards [law,ref,le,eqw] with x hlaw href_x hle_x heq_x
  change weight P m.ordinaryHaar c (x,s) = 1/2 ∧ ¬ LayerCommon P m.ordinaryHaar c (x,s) → _
  rintro ⟨hhalf, hvar⟩
  let w (z : Phase) := W (x,z)
  let r (z : Phase) := R (x,z)
  have hw : Measurable w := hW.comp measurable_prodMk_left
  have hr : Measurable r := hR.comp measurable_prodMk_left
  change ENNReal.ofReal (weight P m.ordinaryHaar c (x,s)) • _ = _ at hlaw
  rw [hhalf, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hlaw
  obtain ⟨hnc,hmass⟩ := noncommon_and_mass a H (fibre m s) hL w r hw hr
    ((layerRanks P c).condKernel (x,s)) (fun h ↦ hvar (Or.inr h)) hlaw
  let L (k : K) := a+(k : Phase)
  let S := {k : K | 0 < w (L k)}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (hw.comp hL.measurable)
  have hpack := measure_le_half_of_ae_rank_reflection_on_flow H u hu hd hS
    (hr.comp hL.measurable) hnc (by
      filter_upwards [hL.quasiMeasurePreserving.ae href_x] with k hk
      filter_upwards [hk] with times ht
      change 0 < w (a + ((k + u times.1 : K) : Phase)) →
        0 < w (a + ((k + u times.2 : K) : Phase)) →
        0 < w (a + ((k + u (2 * times.2 - times.1) : K) : Phase)) → _
      simp only [Function.comp_apply, r, AddSubgroup.coe_add, ← add_assoc]
      exact ht)
  obtain ⟨γ,cut,huniform,hcut⟩ := halfArc_of_support_bound hK a H _ hL w hw
    (fun _ ↦ ENNReal.toReal_nonneg) hle_x hmass hpack.1 (fun h ↦ by
      obtain ⟨χ, t, _, hχ, hsurj, _, _, he, _⟩ := hpack.2 h
      exact ⟨χ,t,hχ,hsurj,he⟩)
  refine ⟨γ,cut,huniform,?_⟩
  filter_upwards [heq_x,hcut] with z he h
  exact he.trans h

end Submission.Obl.E197__balanced_arcs_of_full_model

theorem Submission.E197.balanced_arcs_of_full_model : ∀ (e : Bool → ℕ → ℕ) (d : Submission.Lib.RankedDilation.Model), Submission.Lib.RankedDilation.AvoidingPartition e → d.Full e → ∀ c : Bool, Submission.Lib.ResidueArcs.BalancedArcs d d.law c :=
  fun _ _ ha hm ↦ Submission.Obl.E197__balanced_arcs_of_full_model.balanced ha hm
