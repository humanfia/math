-- Adapted from: here:o011
import Submission.Lib.RankInheritance.Maximality

/-!
Persistence of absence and supported rank fields on a band descends to the projected phase law.
-/

namespace Submission.Lib.ProjectedRankPersistence

open Filter MeasureTheory Set Submission.Lib.RankedDilation
open Submission.Lib.RankInheritance
open scoped ENNReal
noncomputable section

/-- Persistence of absence and a single supported rank in one law descends through
any coordinate projection. The full-phase rank field agrees with the projected
band rank wherever the band has mass. -/
theorem inherits_projectLaw {P : Law} {μ ν : Measure Phase} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {i : ℕ → ℕ} (hphase : Measure.map (fun u : Entry ↦ u.1.2) P = μ)
    (hπ : MeasurePreserving (project i) μ ν) {I : Set ℝ} (hI : MeasurableSet I)
    (hi : Inherits P P μ I) : Inherits (projectLaw i P) (projectLaw i P) ν I := by
  let Q := projectLaw i P
  have hphaseQ : Measure.map (fun u : Entry ↦ u.1.2) Q = ν := by
    rw [phase_projectLaw, hphase, hπ.map_eq]
  intro c
  have hback := pullback_domains hphase hπ c I hI
  have absent_global {A : Set Phase} (hA : MeasurableSet A) (h : A ≤ᵐ[μ] absent P μ c I) :
      ∀ᵐ u ∂(P : Measure Entry), u.1.1 ∈ (univ : Set ℝ) ∧ u.2.1 = c → u.1.2 ∉ A :=
    (absent_on_iff hA .univ hphase).mp ((h.and (hi c)).mono fun _ hp ha ↦ hp.2.1 (hp.1 ha))
  have hz : absent Q ν c I ≤ᵐ[ν] absent Q ν c univ := by
    apply (absent_on_iff measurableSet_absent .univ hphaseQ).mpr
    have h := absent_global (hπ.measurable measurableSet_absent) hback.1
    exact (ae_map_iff (measurable_projectEntry i).aemeasurable
      (((measurable_fst.fst MeasurableSet.univ).inter (measurable_snd.fst (measurableSet_singleton c))).imp
        (measurable_fst.snd measurableSet_absent.compl))).mpr h
  have hs : stable Q ν c I ≤ᵐ[ν] stable Q ν c univ := by
    let A := stable Q ν c I
    have hA : MeasurableSet A := measurableSet_stable
    let S := project i ⁻¹' A
    have hS : MeasurableSet S := hπ.measurable hA
    obtain ⟨R, hR, hRI⟩ := (stable_on_iff hA hI hphaseQ (c := c)).mp
      (.of_forall (fun _ h ↦ h) : A ≤ᵐ[ν] stable Q ν c I)
    have hRfull : ∀ᵐ u ∂(P : Measure Entry), u.1.1 ∈ I ∧ u.2.1 = c → u.1.2 ∈ S →
        u.2.2 = R (project i u.1.2) := ae_of_ae_map (measurable_projectEntry i).aemeasurable hRI
    obtain ⟨F, hF, hFU⟩ := (stable_on_iff hS .univ hphase (c := c)).mp
      ((hback.2.and (hi c)).mono fun _ hp h ↦ hp.2.2 (hp.1 h))
    let B := {p ∈ S | F p ≠ R (project i p)}
    have hB : MeasurableSet B := hS.inter (measurableSet_eq_fun hF (hR.comp hπ.measurable)).compl
    have hbad : B ≤ᵐ[μ] absent P μ c I := by
      apply (absent_on_iff hB hI hphase).mpr
      filter_upwards [hFU, hRfull] with u hF' hR' hm hmem
      exact hmem.2 ((hF' ⟨mem_univ _, hm.2⟩ hmem.1).symm.trans (hR' hm hmem.1))
    apply (stable_on_iff hA .univ hphaseQ).mpr
    refine ⟨R, hR, ?_⟩
    have hm : MeasurableSet {u : Entry | u.1.1 ∈ (univ : Set ℝ) ∧ u.2.1 = c →
        u.1.2 ∈ A → u.2.2 = R u.1.2} :=
      ((measurable_fst.fst MeasurableSet.univ).inter (measurable_snd.fst (measurableSet_singleton c))).imp
        ((measurable_fst.snd hA).imp (measurableSet_eq_fun measurable_snd.snd (hR.comp measurable_fst.snd)))
    apply (ae_map_iff (measurable_projectEntry i).aemeasurable hm).mpr
    filter_upwards [hFU, absent_global hB hbad] with u hF' hB' he hmem
    exact (hF' he hmem).trans (by_contra fun hn ↦ hB' he ⟨hmem, hn⟩)
  exact hz.and hs

/-- A common ordinary rank on an initial interval persists on the positive axis. -/
theorem common_of_initial_band {m : Model} {e : Bool → ℕ → ℕ}
    (hm : m.Realizes e) (hreg : m.Regular) {b : ℚ} (hb : 0 < b) (c : Bool) :
    common (projectLaw m.ordinaryCoordinate m.law) m.ordinaryHaar c (Ioo 0 (b : ℝ)) ≤ᵐ[m.ordinaryHaar]
      common (projectLaw m.ordinaryCoordinate m.law) m.ordinaryHaar c (Ioi 0) := by
  let : IsProbabilityMeasure m.haar := ⟨hm.2.2.2.2.1⟩
  let π := project m.ordinaryCoordinate
  have hπ : MeasurePreserving π m.haar m.ordinaryHaar := ⟨measurable_project _, rfl⟩
  let : IsProbabilityMeasure m.ordinaryHaar := by
    change IsProbabilityMeasure (m.haar.map _)
    infer_instance
  have hphase := phase_marginal_of_base hm.2.2.2.2.2.2.2.2.2.2.1
  have hphaseQ : Measure.map (fun u : Entry ↦ u.1.2) (projectLaw m.ordinaryCoordinate m.law) =
      m.ordinaryHaar := by rw [phase_projectLaw, hphase]; rfl
  have h := inherits_projectLaw hphase hπ measurableSet_Ioo (hreg.1 b hb) c
  have hsub := domains_antitone (c := c) (Ioo_subset_Ioi_self : Ioo (0 : ℝ) (b : ℝ) ⊆ Ioi 0)
    measurableSet_Ioo measurableSet_Ioi hphaseQ
  have hpos := domains_antitone (c := c) (subset_univ (Ioi (0 : ℝ))) measurableSet_Ioi .univ hphaseQ
  filter_upwards [h, hsub.1, hpos.2] with s hs hzero hstable hcommon
  exact (hstable (hs.2 (Or.inr hcommon))).resolve_left (fun hbad ↦ hcommon.1.ne' (hzero hbad))

end
end Submission.Lib.ProjectedRankPersistence
