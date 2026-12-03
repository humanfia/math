import Submission.Lib.RankedDilation
import Submission.Lib.RankInheritance

/-!
# Measurable common ranks

The atomlessness argument adapts the supplied
`Analysis/Combinatorics/ArithmeticProgression/CommonRanks.lean` to the
ordinary marginal of a ranked dilation model.
-/

open Filter MeasureTheory ProbabilityTheory Set
open Submission.Lib.RankedDilation Submission.Lib.RankInheritance

namespace Submission.Obl.E197__two_common_ranks_null_on_wide_bands
noncomputable section

local instance (P : Law) (c : Bool) (band : Set ℝ) : IsFiniteMeasure (bandRanks P c band) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

private theorem map_snd_bandRanks_le (model : Model)
    (colour : Bool) (band : Set ℝ) :
    Measure.map Prod.snd (bandRanks (projectLaw model.ordinaryCoordinate model.law) colour band) ≤
      rankMarginal (model.law : Measure Entry) colour := by
  let projection := (fun u : Entry ↦ ((u.1.1, project model.ordinaryCoordinate u.1.2), u.2))
  have hphase : Measurable (project model.ordinaryCoordinate) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hprojection : Measurable projection := by
    dsimp only [projection]
    fun_prop
  let colourSet : Set Entry := {entry | entry.2.1 = colour}
  have hcolour : MeasurableSet colourSet :=
    measurable_snd.fst (measurableSet_singleton colour)
  have hrank : Measurable (fun entry : Entry ↦ entry.2.2) :=
    measurable_snd.snd
  rw [bandRanks, Measure.map_map measurable_snd (by fun_prop)]
  calc
    _ ≤ Measure.map (fun entry : Entry ↦ entry.2.2)
          (((projectLaw model.ordinaryCoordinate model.law) : Measure Entry).restrict colourSet) :=
        Measure.map_mono (Measure.restrict_mono_set _ (s := {entry : Entry | entry.1.1 ∈ band ∧ entry.2.1 = colour}) fun _ hmem ↦ hmem.2) hrank
    _ = rankMarginal (model.law : Measure Entry) colour := by
      change Measure.map _ ((Measure.map projection _).restrict colourSet) = _
      rw [Measure.restrict_map hprojection hcolour, Measure.map_map hrank hprojection]
      rfl

private theorem map_snd_bandRanks_singleton {model : Model}
    {enumeration : Bool → ℕ → ℕ} (hmodel : model.Realizes enumeration) (colour : Bool)
    (band : Set ℝ) (value : ℝ) :
    Measure.map Prod.snd (bandRanks (projectLaw model.ordinaryCoordinate model.law) colour band) {value} = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcolour, _⟩ := hmodel
  obtain ⟨_, _, hmarginal⟩ := hcolour colour
  apply le_antisymm _ bot_le
  refine (Measure.le_iff'.mp (map_snd_bandRanks_le model colour band) _).trans ?_
  rw [hmarginal, Measure.restrict_apply (measurableSet_singleton value)]
  exact (measure_mono inter_subset_left).trans_eq (measure_singleton value)

theorem exists_measurable_commonRank
    {model : Model} {enumeration : Bool → ℕ → ℕ}
    (hmodel : model.Realizes enumeration) (colour : Bool) (band : Set ℝ) :
    let domain := common (projectLaw model.ordinaryCoordinate model.law) model.ordinaryHaar colour band
    let joint := bandRanks (projectLaw model.ordinaryCoordinate model.law) colour band
    ∃ rank : Phase → ℝ, Measurable rank ∧ MeasurableSet domain ∧
      (∀ phase ∈ domain, ∀ᵐ observed ∂joint.condKernel phase, observed = rank phase) ∧
      ∀ value : ℝ, Measure.map rank (model.ordinaryHaar.restrict domain) {value} = 0 := by
  let domain := common (projectLaw model.ordinaryCoordinate model.law) model.ordinaryHaar colour band
  let joint := bandRanks (projectLaw model.ordinaryCoordinate model.law) colour band
  let density := joint.fst.rnDeriv model.ordinaryHaar
  have hdensity : Measurable density := Measure.measurable_rnDeriv _ _
  let rank := bandRankField (projectLaw model.ordinaryCoordinate model.law) colour band
  have hrank : Measurable rank := measurable_bandRankField
  have hdomain : MeasurableSet domain := measurableSet_common
  have hcond (phase : Phase) (hphase : phase ∈ domain) :
      ∀ᵐ observed ∂joint.condKernel phase, observed = rank phase :=
    ae_eq_bandRankField hphase.2
  refine ⟨rank, hrank, hdomain, hcond, ?_⟩
  intro value
  let level := rank ⁻¹' {value} ∩ domain
  have hlevel : MeasurableSet level := (hrank (measurableSet_singleton value)).inter hdomain
  have hint := Measure.setLIntegral_condKernel_eq_measure_prod (ρ := joint)
    MeasurableSet.univ (measurableSet_singleton value)
  rw [Measure.restrict_univ, show (univ ×ˢ ({value} : Set ℝ) : Set (Phase × ℝ)) =
    Prod.snd ⁻¹' {value} by ext; simp, ← Measure.map_apply measurable_snd
    (measurableSet_singleton value)] at hint
  have hzero : ∀ᵐ phase ∂joint.fst, joint.condKernel phase {value} = 0 :=
    (lintegral_eq_zero_iff (joint.condKernel.measurable_coe (measurableSet_singleton value))).mp
      (hint.trans (map_snd_bandRanks_singleton hmodel colour band value))
  have hnull : joint.fst level = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hzero] with phase hphase hmem
    have heq : rank phase = value := hmem.1
    have hfull : joint.condKernel phase {value} = 1 :=
      (mem_ae_iff_prob_eq_one (measurableSet_singleton value)).mp (heq ▸ hcond phase hmem.2)
    exact zero_ne_one (hphase.symm.trans hfull)
  have hweighted : model.ordinaryHaar.withDensity density level = 0 :=
    le_antisymm ((Measure.le_iff'.mp (Measure.withDensity_rnDeriv_le _ _) _).trans_eq hnull) bot_le
  rw [withDensity_apply _ hlevel] at hweighted
  have hdensityZero := (lintegral_eq_zero_iff hdensity).mp hweighted
  have hempty : ∀ᵐ phase ∂model.ordinaryHaar.restrict level, False := by
    filter_upwards [ae_restrict_mem hlevel, hdensityZero] with phase hmem heq
    exact (ne_of_gt (show 0 < density phase from hmem.2.1)) heq
  rw [Measure.map_apply hrank (measurableSet_singleton value),
    Measure.restrict_apply (hrank (measurableSet_singleton value))]
  simpa only [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using hempty


end
end Submission.Obl.E197__two_common_ranks_null_on_wide_bands
