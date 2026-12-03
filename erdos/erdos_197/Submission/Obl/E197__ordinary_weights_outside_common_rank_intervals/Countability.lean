import Submission.Obl.E197__ordinary_weights_outside_common_rank_intervals.Angular
import Submission.Obl.E197__ordinary_weights_outside_common_rank_intervals.LocalConstancy
import Submission.Obl.E197__full_phases_linked_at_origin.FullSections
import Submission.Lib.ExclusiveFibreRanks.RankAtomicity

namespace Submission.Obl.E197__ordinary_weights_outside_common_rank_intervals

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
open Submission.Lib RankedDilation ResidueArcs
open Submission.Obl.E197__half_arc_at_two_varying_ranks
open Submission.Obl.E197__full_phases_linked_at_origin (ae_goodPhase GoodPhase)
open Submission.Obl.E197__balanced_arcs_of_full_model (fibre_rank_law)

noncomputable section
private abbrev μ := expMeasure 1
local instance : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
local instance (m : Model) : IsMarkovKernel (fibre m) := fibre_markov m
local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

/-- On almost every ordinary residue, positive common layers take only countably
many ranks. Each such rank is seen on a positive-measure part of its phase fibre. -/
theorem countable_common_ranks {e : Bool → ℕ → ℕ} {m : Model} (he : AvoidingPartition e)
    (hm : m.Full e) (c : Bool) :
    ∀ᵐ s ∂m.ordinaryHaar, ∃ D : Set ℝ, D.Countable ∧
      ∀ᵐ x ∂μ, 0 < weight (ordinary m) m.ordinaryHaar c (x,s) →
        LayerCommon (ordinary m) m.ordinaryHaar c (x,s) →
          ∃ r ∈ D, ∀ᵐ y ∂(layerRanks (ordinary m) c).condKernel (x,s), y = r := by
  classical
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  have hg := ae_ordinary_fibre_of_ae_base hm (P := fun q ↦ GoodPhase m q.2)
    (Measure.quasiMeasurePreserving_snd.ae (ae_goodPhase he hm))
  filter_upwards [hg, fibre_rank_law he hm c] with s hgs hlaw
  obtain ⟨_, hphase⟩ := hgs.exists
  let k := (layerRanks (ordinary m) c).condKernel
  let f (x : ℝ) := ∫ y, y ∂k (x,s)
  have hf : Measurable f :=
    (stronglyMeasurable_id.integral_kernel (κ := k)).measurable.comp measurable_prodMk_right
  let S := {q : Phase × ℝ | 0 < weight m.law m.haar c q.swap ∧ phaseRank m c q.swap = f q.2}
  have hS : MeasurableSet S := (measurableSet_lt (measurable_const (a := (0:ℝ)))
    ((measurable_phaseWeight m c).comp measurable_swap)).inter
      (measurableSet_eq_fun ((measurable_phaseRank m c).comp measurable_swap) (hf.comp measurable_snd))
  let T := {x : ℝ | 0 < fibre m s {z | (z,x) ∈ S}}
  have hT : MeasurableSet T := measurableSet_lt measurable_const
    (measurable_measure_prodMk_right (μ := fibre m s) hS)
  have hsections : ∀ᵐ z ∂fibre m s, ∃ C : Set ℝ, C.Countable ∧
      ∀ᵐ x ∂μ.restrict T, (z,x) ∈ S → f x ∈ C := by
    filter_upwards [hphase] with z hz
    obtain ⟨C,hC,hcov⟩ := (hz.1 c).1
    refine ⟨C,hC,ae_restrict_of_ae (exp_ac_pos.ae_le ?_)⟩
    filter_upwards [ae_restrict_of_ae hcov, ae_restrict_mem measurableSet_Ioi] with x hx hpos hzx
    exact hzx.2 ▸ hx ⟨hpos,hzx.1⟩
  obtain ⟨D,hD,hcov⟩ := ExclusiveFibreRanks.countable_rank_of_positive_sections
    (ν := μ.restrict T) hf hS (ae_restrict_mem hT) hsections
  refine ⟨D,hD,?_⟩
  filter_upwards [(ae_restrict_iff' hT).mp hcov, hlaw] with x hx hlayer hpos hcommon
  obtain ⟨v,hv⟩ := hcommon.resolve_left hpos.ne'
  have hfx : f x = v := by
    calc
      _ = ∫ _ : ℝ, v ∂k (x,s) := integral_congr_ae hv
      _ = v := by simp
  have hpure : ∀ᵐ y ∂k (x,s), y = f x := hfx.symm ▸ hv
  refine ⟨f x, hx ?_, hpure⟩
  let w (z : Phase) := weight m.law m.haar c (x,z)
  let r (z : Phase) := phaseRank m c (x,z)
  have hw : Measurable w := (measurable_phaseWeight m c).comp measurable_prodMk_left
  have hr : Measurable r := (measurable_phaseRank m c).comp measurable_prodMk_left
  have hone : k (x,s) {f x} = 1 := (mem_ae_iff_prob_eq_one (measurableSet_singleton _)).mp hpure
  change ENNReal.ofReal (weight (ordinary m) m.ordinaryHaar c (x,s)) • k (x,s) =
    ((fibre m s).withDensity (fun z ↦ ENNReal.ofReal (w z))).map r at hlayer
  have mass := congrArg (fun ρ : Measure ℝ ↦ ρ {f x}) hlayer
  simp only [smul_apply, smul_eq_mul, hone, mul_one, Measure.map_apply hr (measurableSet_singleton _)] at mass
  have hit : (fibre m s) ({z | ENNReal.ofReal (w z) ≠ 0} ∩ r ⁻¹' {f x}) ≠ 0 :=
    mt (withDensity_apply_eq_zero hw.ennreal_ofReal).mpr
      ((ENNReal.ofReal_pos.mpr hpos).trans_eq mass).ne'
  exact pos_iff_ne_zero.mpr (by simpa only [ENNReal.ofReal_ne_zero_iff] using hit)

end
end Submission.Obl.E197__ordinary_weights_outside_common_rank_intervals
