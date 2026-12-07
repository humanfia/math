import Mathlib
import ChallengeDeps
import Submission.Lib.FullRankSections
import Submission.Lib.RankedDilation
import Submission.Obl.E197__half_arc_at_two_varying_ranks.ConditionalRanks

open MeasureTheory
open Submission.Lib.RankedDilation Submission.Lib.FullRankSections
open Submission.Obl.E197__half_arc_at_two_varying_ranks
  (phaseRank measurable_phaseRank ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull
   phaseColourLaw_fst_ae_iff)

theorem Submission.E197.exists_supported_rank_graph_with_independent_rule :
    ∀ (e : Bool → ℕ → ℕ) (m : Model), AvoidingPartition e → m.Full e →
      ∀ c : Bool, ∃ R : ℝ × Phase → ℝ, Measurable R ∧ OnGraph m.law c R ∧
        IndependentRule m c R := by
  intro e m he hm c
  obtain ⟨hdirac, hbetween⟩ := ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull he.2 hm c
  refine ⟨phaseRank m c, measurable_phaseRank m c, ?_, ?_⟩
  · obtain ⟨_, _, _, _, hmass, _, _, _, _, _, hbase, _, _⟩ := hm.1
    let : IsProbabilityMeasure m.haar := ⟨hmass⟩
    let ρ := layerRanks m.law c
    let : IsFiniteMeasure ρ := ((m.law : Measure Entry).restrict _).isFiniteMeasure_map _
    have hfibre : ∀ᵐ b ∂ρ.fst, ρ.condKernel b = Measure.dirac (phaseRank m c b) :=
      (phaseColourLaw_fst_ae_iff (model := m) (colour := c) hbase).2 hdirac
    have hjoint : ∀ᵐ v ∂ρ, v.2 = phaseRank m c v.1 := by
      rw [← ρ.disintegrate ρ.condKernel]
      apply Measure.ae_compProd_of_ae_ae
        (measurableSet_eq_fun measurable_snd ((measurable_phaseRank m c).comp measurable_fst))
      filter_upwards [hfibre] with b hb
      simp [hb]
    have hcolour : MeasurableSet {u : Entry | u.2.1 = c} :=
      measurable_snd.fst (measurableSet_singleton c)
    apply (ae_restrict_iff' hcolour).mp
    exact ae_of_ae_map (measurable_fst.prodMk measurable_snd.snd).aemeasurable hjoint
  · exact hbetween.mono fun _ hz hfirst hmiddle hlast ↦
      hz hlast.1 hfirst.2 hmiddle.2 hlast.2
