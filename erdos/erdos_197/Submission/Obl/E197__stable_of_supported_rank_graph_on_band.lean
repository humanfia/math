import Mathlib
import ChallengeDeps
import Submission.Lib.FullRankSections
import Submission.Lib.RankedDilation
import Submission.Lib.RealSiteRanks
set_option linter.unusedVariables false

/-!
# `Submission.E197.stable_of_supported_rank_graph_on_band`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.E197__stable_of_supported_rank_graph_on_band`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/E197__stable_of_supported_rank_graph_on_band/`
belong to this obligation.
-/

theorem Submission.E197.stable_of_supported_rank_graph_on_band : ∀ (P : Submission.Lib.RankedDilation.Law) (h : MeasureTheory.Measure Submission.Lib.RankedDilation.Phase) (c : Bool) (R : ℝ × Submission.Lib.RankedDilation.Phase → ℝ) (I : Set ℝ), h Set.univ = 1 → MeasureTheory.Measure.map Prod.fst (P : MeasureTheory.Measure Submission.Lib.RankedDilation.Entry) = (ProbabilityTheory.expMeasure 1).prod h → Measurable R → Submission.Lib.FullRankSections.OnGraph P c R → MeasurableSet I → ∀ᵐ p ∂h, (∃ r : ℝ, ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict I, x ∈ Submission.Lib.FullRankSections.sites P h c p → R (x,p) = r) → p ∈ Submission.Lib.RankedDilation.stable P h c I := by
  intro P h c R I hmass hbase hR hgraph hI
  let : MeasureTheory.IsProbabilityMeasure h := ⟨hmass⟩
  filter_upwards [Submission.Lib.RealSiteRanks.ae_stable_site_rank hbase hR hgraph hI] with p hp
  rintro ⟨r, hr⟩
  exact hp.2 r ((MeasureTheory.ae_restrict_iff' hI).mp hr)
