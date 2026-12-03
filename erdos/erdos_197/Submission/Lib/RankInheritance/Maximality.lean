-- Adapted from: here:o009
import Submission.Lib.RankInheritance.Domains

namespace Submission.Lib.RankInheritance

open Submission.Lib.RankedDilation
open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
noncomputable section

theorem measurable_project (i : ℕ → ℕ) : Measurable (project i) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

def projectEntry (i : ℕ → ℕ) (u : Entry) : Entry := ((u.1.1, project i u.1.2), u.2)

theorem measurable_projectEntry (i : ℕ → ℕ) : Measurable (projectEntry i) :=
  (measurable_fst.fst.prodMk ((measurable_project i).comp measurable_fst.snd)).prodMk measurable_snd

theorem phase_projectLaw (P : Law) (i : ℕ → ℕ) :
    Measure.map (fun u : Entry ↦ u.1.2) (projectLaw i P) =
      (Measure.map (fun u : Entry ↦ u.1.2) P).map (project i) := by
  change Measure.map _ (Measure.map (projectEntry i) _) = _
  rw [Measure.map_map measurable_fst.snd (measurable_projectEntry i),
    Measure.map_map (measurable_project i) measurable_fst.snd]
  rfl

/-- Passing from a projected law to the full phase preserves absence and rank graphs. -/
theorem pullback_domains {P : Law} {μ ν : Measure Phase} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {i : ℕ → ℕ} (hphase : Measure.map (fun u : Entry ↦ u.1.2) P = μ)
    (hfactor : MeasurePreserving (project i) μ ν) (c : Bool) (I : Set ℝ) (hI : MeasurableSet I) :
    project i ⁻¹' absent (projectLaw i P) ν c I ≤ᵐ[μ] absent P μ c I ∧
      project i ⁻¹' stable (projectLaw i P) ν c I ≤ᵐ[μ] stable P μ c I := by
  have hν : Measure.map (fun u : Entry ↦ u.1.2) (projectLaw i P) = ν := by
    rw [phase_projectLaw, hphase, hfactor.map_eq]
  constructor
  · apply (absent_on_iff (hfactor.measurable measurableSet_absent) hI hphase).mpr
    have h := (absent_on_iff measurableSet_absent hI hν).mp
      (Eventually.of_forall (fun _ h ↦ h) :
       absent (projectLaw i P) ν c I ≤ᵐ[ν] absent (projectLaw i P) ν c I)
    exact ae_of_ae_map (measurable_projectEntry i).aemeasurable h
  · apply (stable_on_iff (hfactor.measurable measurableSet_stable) hI hphase).mpr
    obtain ⟨R, hR, h⟩ := (stable_on_iff measurableSet_stable hI hν).mp
      (Eventually.of_forall (fun _ h ↦ h) :
       stable (projectLaw i P) ν c I ≤ᵐ[ν] stable (projectLaw i P) ν c I)
    exact ⟨R ∘ project i, hR.comp hfactor.measurable,
      ae_of_ae_map (measurable_projectEntry i).aemeasurable h⟩

private theorem measure_reverse_of_maximal {μ ν : Measure Phase}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S Z U V : Bool → Set Phase}
    (hS : ∀ c, μ (S c) ≤ ν (U c)) (hZ : ∀ c, μ (Z c) ≤ ν (V c))
    (htotal : ν (U false) + ν (U true) + ν (V false) + ν (V true) ≤
      μ (S false) + μ (S true) + μ (Z false) + μ (Z true)) (c : Bool) :
    ν (U c) ≤ μ (S c) ∧ ν (V c) ≤ μ (Z c) := by
  have hreal := ENNReal.toReal_mono (by finiteness) htotal
  simp (disch := finiteness) only [ENNReal.toReal_add] at hreal
  have hS' (c : Bool) := ENNReal.toReal_mono (measure_ne_top _ _) (hS c)
  have hZ' (c : Bool) := ENNReal.toReal_mono (measure_ne_top _ _) (hZ c)
  cases c <;> constructor <;>
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp <;>
    linarith [hS' false, hS' true, hZ' false, hZ' true]

theorem maximal_inherits_of_descendant {m d : Model} {e : Bool → ℕ → ℕ}
    (hm : m.Full e) (hd : d.Full e) (hmax : m.Maximal e) (hdesc : Descends d m)
    {i : ℕ → ℕ} (hpres : MeasurePreserving (project i) d.haar m.haar)
    {I : Set ℝ} (hI : MeasurableSet I) (hinherit : Inherits m.law (projectLaw i d.law) m.haar I) :
    Inherits m.law m.law m.haar I := by
  obtain ⟨_, _, _, _, hmprob, _, _, _, _, _, hmbase, _, _⟩ := hm.1
  obtain ⟨_, _, _, _, hdprob, _, _, _, _, _, hdbase, _, _⟩ := hd.1
  let : IsProbabilityMeasure m.haar := ⟨hmprob⟩
  let : IsProbabilityMeasure d.haar := ⟨hdprob⟩
  have hmphase := phase_marginal_of_base hmbase
  have hdphase := phase_marginal_of_base hdbase
  let mS (c : Bool) (J : Set ℝ) := stable m.law m.haar c J
  let mZ (c : Bool) (J : Set ℝ) := absent m.law m.haar c J
  let dS (c : Bool) := stable d.law d.haar c univ
  let dZ (c : Bool) := absent d.law d.haar c univ
  have hband (c : Bool) : m.haar (mS c I) ≤ d.haar (dS c) ∧ m.haar (mZ c I) ≤ d.haar (dZ c) := by
    have hp := pullback_domains hdphase hpres c univ MeasurableSet.univ
    have h := hinherit c
    constructor
    · refine (measure_mono_ae (h.mono fun _ hh ↦ hh.2)).trans ?_
      rw [← hpres.measure_preimage measurableSet_stable.nullMeasurableSet]
      exact measure_mono_ae hp.2
    · refine (measure_mono_ae (h.mono fun _ hh ↦ hh.1)).trans ?_
      rw [← hpres.measure_preimage measurableSet_absent.nullMeasurableSet]
      exact measure_mono_ae hp.1
  have hsmall (c : Bool) := domains_antitone (c := c) (subset_univ I) hI MeasurableSet.univ hmphase
  have hS (c : Bool) : m.haar (mS c univ) ≤ d.haar (dS c) :=
    (measure_mono_ae (hsmall c).2).trans (hband c).1
  have hZ (c : Bool) : m.haar (mZ c univ) ≤ d.haar (dZ c) :=
    (measure_mono_ae (hsmall c).1).trans (hband c).2
  intro c
  have hreverse := measure_reverse_of_maximal hS hZ (hmax d hd hdesc) c
  have hz := ae_eq_of_ae_subset_of_measure_ge (hsmall c).1
    ((hband c).2.trans hreverse.2) measurableSet_absent.nullMeasurableSet (measure_ne_top _ _)
  have hs := ae_eq_of_ae_subset_of_measure_ge (hsmall c).2
    ((hband c).1.trans hreverse.1) measurableSet_stable.nullMeasurableSet (measure_ne_top _ _)
  filter_upwards [hz, hs] with p hp hsp
  exact ⟨hp.mpr, hsp.mpr⟩

end
end Submission.Lib.RankInheritance
