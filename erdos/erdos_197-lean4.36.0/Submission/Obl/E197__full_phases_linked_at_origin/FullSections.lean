import Submission.Lib.FullRankSections
import Submission.Lib.RealSiteRanks
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.RankAtomicity
import Submission.Obl.E197__full_phases_linked_at_origin.RealRule
import Submission.Obl.E197__full_phases_linked_at_origin.Sections

namespace Submission.Obl.E197__full_phases_linked_at_origin

open Filter MeasureTheory Set ProbabilityTheory
open Submission.Lib.RankedDilation Submission.Lib.FullRankSections
open Submission.Obl.E197__half_arc_at_two_varying_ranks
open RankTests
open scoped ENNReal

noncomputable section

local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

abbrev phaseSites (m : Model) (c : Bool) (p : Phase) := sites m.law m.haar c p
abbrev sectionRank (m : Model) (c : Bool) (p : Phase) (x : ℝ) := phaseRank m c (x,p)

theorem measurable_phaseSites (m : Model) (c : Bool) (p : Phase) :
    MeasurableSet (phaseSites m c p) := by
  change MeasurableSet (Ioi (0 : ℝ) ∩ (fun x : ℝ ↦ weight m.law m.haar c (x,p)) ⁻¹' Ioi 0)
  exact measurableSet_Ioi.inter (((measurable_phaseWeight m c).comp measurable_prodMk_right)
    measurableSet_Ioi)

theorem measurable_sectionRank (m : Model) (c : Bool) (p : Phase) :
    Measurable (sectionRank m c p) :=
  (measurable_phaseRank m c).comp measurable_prodMk_right

private theorem real_tests_of_extremal {S : Set ℝ} {f : ℝ → ℝ}
    (hS : MeasurableSet S) (hf : Measurable f)
    (hr : ∀ᵐ z ∂plane, z.1 ∈ S → z.2 ∈ S → 2*z.2-z.1 ∈ S →
      IsExtremalOrConstant (f z.1) (f z.2) (f (2*z.2-z.1))) : RealTests S f := by
  constructor
  · refine ⟨_, countable_setOf_pos_measure_rank_eq (support := S) hf, ?_⟩
    apply (ae_restrict_iff' hS).mp
    apply ae_measure_rank_eq_pos_of_ae_rank_reflection hS hf
    filter_upwards [hr] with z hz a b c hbetween
    rw [uIoo_eq_union] at hbetween
    rcases hz a b c with h | h | h <;>
      rcases hbetween with h' | h' <;> rcases h with ⟨h₁,h₂⟩ <;>
      rcases h' with ⟨ha,hb⟩ <;> linarith
  · filter_upwards [hr] with z hz a b c
    rcases hz a b c with h | h | h
    · exact ⟨fun _ ↦ h.2, fun _ ↦ h.1⟩
    · exact iff_of_false h.1.ne' h.2.ne
    · exact iff_of_false h.1.ne h.2.ne'

private theorem ae_real_tests {e : Bool → ℕ → ℕ} {m : Model} (he : AvoidingPartition e)
    (hm : m.Full e) (c : Bool) :
    ∀ᵐ p ∂m.haar, RealTests (phaseSites m c p) (sectionRank m c p) := by
  filter_upwards [hasRealSectionRankRule_of_isFull he.2 hm c] with p hp
  apply real_tests_of_extremal (measurable_phaseSites m c p) (measurable_sectionRank m c p)
  filter_upwards [hp] with z hz ha hb hc
  have hreflect : progressionReflection (z.1,p) (z.2,p) = (2*z.2-z.1,p) := by
    apply Prod.ext
    · change z.2+z.2-z.1 = 2*z.2-z.1
      ring
    · change p+p-p = p
      abel
  dsimp only at hz
  rw [hreflect] at hz
  exact hz ha.1 hb.1 hc.1 ha.2 hb.2 hc.2

private theorem on_graph {e : Bool → ℕ → ℕ} {m : Model} (he : AvoidingPartition e)
    (hm : m.Full e) [IsFiniteMeasure m.haar]
    (hbase : Measure.map Prod.fst (m.law : Measure Entry) = (expMeasure 1).prod m.haar)
    (c : Bool) : OnGraph m.law c (phaseRank m c) := by
  let ρ := layerRanks m.law c
  have hset : MeasurableSet {z : (ℝ × Phase) × ℝ | z.2 = phaseRank m c z.1} :=
    measurableSet_eq_fun measurable_snd ((measurable_phaseRank m c).comp measurable_fst)
  have hk := (phaseColourLaw_fst_ae_iff hbase).mpr
    (ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull he.2 hm c).1
  have h : ∀ᵐ z ∂ρ.fst, ∀ᵐ r ∂ρ.condKernel z, r = phaseRank m c z := by
    filter_upwards [hk] with z hz
    change ∀ᵐ r ∂(layerRanks m.law c).condKernel z, r = phaseRank m c z
    rw [hz]
    simp
  have hl := (Measure.ae_compProd_iff hset).mpr h
  rw [Measure.disintegrate] at hl
  exact (ae_restrict_iff' (measurable_snd.fst (measurableSet_singleton c))).mp
    ((ae_map_iff (measurable_fst.prodMk measurable_snd.snd).aemeasurable hset).mp hl)

private theorem ae_band_stable {e : Bool → ℕ → ℕ} {m : Model} (he : AvoidingPartition e)
    (hm : m.Full e) [IsFiniteMeasure m.haar]
    (hbase : Measure.map Prod.fst (m.law : Measure Entry) = (expMeasure 1).prod m.haar)
    (c : Bool) (b : ℚ) :
    ∀ᵐ p ∂m.haar, (∃ r, ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) b),
      x ∈ phaseSites m c p → sectionRank m c p x = r) →
      p ∈ stable m.law m.haar c (Ioo 0 (b : ℝ)) := by
  filter_upwards [Submission.Lib.RealSiteRanks.ae_stable_site_rank hbase (measurable_phaseRank m c)
    (on_graph he hm hbase c) (I := Ioo (0 : ℝ) b) measurableSet_Ioo] with p hp h
  obtain ⟨r,hr⟩ := h
  exact hp.2 r ((ae_restrict_iff' measurableSet_Ioo).mp hr)

def GoodPhase (m : Model) (p : Phase) : Prop :=
  (∀ c, RealTests (phaseSites m c p) (sectionRank m c p)) ∧
  (∀ᵐ x ∂(volume : Measure ℝ), 0 < x →
    weight m.law m.haar false (x,p) + weight m.law m.haar true (x,p) = 1) ∧
  ∀ (c : Bool) (b : ℚ), (∃ r, ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) b),
    x ∈ phaseSites m c p → sectionRank m c p x = r) →
    p ∈ stable m.law m.haar c (Ioo 0 (b : ℝ))

theorem ae_goodPhase {e : Bool → ℕ → ℕ} {m : Model} (he : AvoidingPartition e)
    (hm : m.Full e) : ∀ᵐ p ∂m.haar, GoodPhase m p := by
  obtain ⟨_, _, _, _, hmass, _, _, _, _, _, hbase, _, _⟩ := hm.1
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  have hw := ae_phaseWeight_false_add_phaseWeight_true_eq_one hbase
  have hswap := (Measure.measurePreserving_swap (μ := m.haar) (ν := expMeasure 1)).quasiMeasurePreserving
  have hrow := Measure.ae_ae_of_ae_prod (hswap.ae hw)
  have hbands (c : Bool) := ae_all_iff.mpr (ae_band_stable he hm hbase c)
  filter_upwards [ae_all_iff.mpr (ae_real_tests he hm), hrow, ae_all_iff.mpr hbands] with p hp hw' hI
  exact ⟨hp, (ae_restrict_iff' measurableSet_Ioi).mp
    (Submission.Lib.DyadicSections.positiveVolume_ac_exp.ae_le hw'), hI⟩

end
end Submission.Obl.E197__full_phases_linked_at_origin
