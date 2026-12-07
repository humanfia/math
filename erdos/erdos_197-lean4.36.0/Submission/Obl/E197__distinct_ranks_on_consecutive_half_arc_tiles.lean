import Mathlib
import ChallengeDeps
import Submission.Lib.LayerHalfArcs
import Submission.Lib.LayerTileRanks
import Submission.Lib.RankedDilation
import Submission.Lib.DyadicSections
import Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles.Stationarity
import Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles.Variation
set_option linter.unusedVariables false

/-!
# `Submission.E197.distinct_ranks_on_consecutive_half_arc_tiles`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/E197__distinct_ranks_on_consecutive_half_arc_tiles/`
belong to this obligation.
-/

open MeasureTheory ProbabilityTheory Filter Set
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs Submission.Lib.PhaseFibreGeometry
open Submission.Lib.DyadicSections (positiveVolume_ac_exp)
open Submission.Obl.E197__half_arc_at_two_varying_ranks
open Submission.Obl.E197__exists_flow_detecting_residue_arcs (ordinary_fibre_disintegration)
open Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles

theorem Submission.E197.distinct_ranks_on_consecutive_half_arc_tiles : ∀ (e : Bool → ℕ → ℕ) (m : Submission.Lib.RankedDilation.Model), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full m e → ∀ u : ℝ →+ Submission.Lib.RankedDilation.Phase, Continuous u → closure (Set.range u) = connectedComponentIn (m.group : Set Submission.Lib.RankedDilation.Phase) 0 → ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ p ∂Submission.Lib.LayerHalfArcs.fibreLaw m s, ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)), Submission.Lib.LayerHalfArcs.BothVary m s x → ∀ (γ : ℕ →₀ ℤ) (θ : AddCircle (1 : ℝ)) (w : ℝ), 0 < w → (∀ t : ℝ, Submission.Lib.RankedDilation.characterValue γ (u t) = ((t / (2 * w) : ℝ) : AddCircle (1 : ℝ))) → Submission.Lib.LayerHalfArcs.ArcAt m s x γ θ → ∀ c : Bool, Submission.Lib.LayerTileRanks.HasTileRanks m u p x w γ θ c := by
  intro e m ha hm u hu hd
  obtain ⟨v,hv,hvdense,hvu⟩ := lift_to_kernel hm u hu hd
  let K := ordinaryKernel m
  have hK : IsClosed (K : Set Phase) := isClosed_ordinaryKernel hm.1
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let : SecondCountableTopology (AddCircle (1 : ℝ)) := EMetric.secondCountable_of_sigmaCompact _
  let : SecondCountableTopology Phase :=
    inferInstanceAs (SecondCountableTopology (ℕ → AddCircle (1 : ℝ)))
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set Phase)
  let H : Measure K := Measure.addHaarMeasure ⊤
  let : IsProbabilityMeasure H := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  obtain ⟨_,_,hclosed,_,_,hsupport,hinv,_⟩ := hm.1
  have hchart := ae_fibre_chart m (ordinaryProjection m) (continuous_ordinaryProjection m) K
    (fun _ ↦ Iff.rfl) v hv hvdense H hclosed hsupport hinv (ordinary_fibre_disintegration hm)
  have hG (t : ℝ) : u t ∈ m.group := hvu t ▸ (v t).property.1
  have hcommon (c : Bool) := ae_layerCommon_of_fibre_const hm c (phaseRank m c)
    (ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull ha.2 hm c).1
  filter_upwards [hchart, ae_ranked_and_reflection ha hm u hu hG, ae_all_iff.mpr hcommon]
    with s hs hsite hcommon_s
  obtain ⟨a,_,_,chart⟩ := hs
  let : IsProbabilityMeasure (fibreLaw m s) := by delta fibreLaw; infer_instance
  have hpres := chart_preserves_flow H a chart hvu
  have htransfer (c : Bool) := ae_chart_rank_const (m := m) (s := s) (expMeasure 1)
    hK H a chart v hv hvdense hvu c
  have hcommon_x := (Measure.quasiMeasurePreserving_fst (μ := expMeasure 1) (ν := fibreLaw m s)).ae
    (ae_all_iff.mpr hcommon_s)
  have htiles := ae_tiles_of_line_variation u hu hpres hsite (by
    filter_upwards [ae_all_iff.mpr htransfer,hcommon_x] with z hline hx hboth c
    rintro ⟨r,hr⟩
    have hnc : ¬ LayerCommon (projectLaw m.ordinaryCoordinate m.law) m.ordinaryHaar c (z.1,s) := by
      cases c
      · exact hboth.1
      · exact hboth.2
    exact hnc (hx c r (hline c r hr)))
  filter_upwards [htiles] with p hp
  exact positiveVolume_ac_exp.ae_le hp
