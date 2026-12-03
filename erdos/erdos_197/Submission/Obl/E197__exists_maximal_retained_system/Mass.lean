import Submission.Lib.RankInheritance

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Submission.Obl.E197__exists_maximal_retained_system

open Submission.Lib.RankedDilation Submission.Lib.RankInheritance

theorem stabilityMass_mono {e : Bool → ℕ → ℕ} {m d : Model}
    (hd : d.Full e) (hm : m.Full e) (hdesc : Descends d m) :
    m.stabilityMass ≤ d.stabilityMass := by
  obtain ⟨i, -, hacc⟩ := hdesc
  obtain ⟨_, _, _, _, hmprob, _, _, _, _, _, hmbase, _, _⟩ := hm.1
  obtain ⟨_, _, _, _, hdprob, _, _, _, _, _, hdbase, _, _⟩ := hd.1
  have : IsProbabilityMeasure m.haar := ⟨hmprob⟩
  have : IsProbabilityMeasure d.haar := ⟨hdprob⟩
  have hdphase := phase_marginal_of_base hdbase
  have hp : MeasurePreserving (project i) d.haar m.haar := by
    refine ⟨measurable_project _, ?_⟩
    rw [← hdphase, ← phase_projectLaw]
    exact phase_marginal_accumulates hmbase hacc
  have hdom (c : Bool) :=
    pullback_domains hdphase hp c Set.univ MeasurableSet.univ
  have hinherit := inherits_univ_of_accumulates hmbase hacc
  have hst (c : Bool) : m.haar (stable m.law m.haar c univ) ≤ d.haar (stable d.law d.haar c univ) := by
    refine (measure_mono_ae ((hinherit c).mono fun _ h ↦ h.2)).trans ?_
    rw [← hp.measure_preimage measurableSet_stable.nullMeasurableSet]
    exact measure_mono_ae (hdom c).2
  have hab (c : Bool) : m.haar (absent m.law m.haar c univ) ≤ d.haar (absent d.law d.haar c univ) := by
    refine (measure_mono_ae ((hinherit c).mono fun _ h ↦ h.1)).trans ?_
    rw [← hp.measure_preimage measurableSet_absent.nullMeasurableSet]
    exact measure_mono_ae (hdom c).1
  exact add_le_add (add_le_add (add_le_add (hst false) (hst true)) (hab false)) (hab true)

end Submission.Obl.E197__exists_maximal_retained_system
