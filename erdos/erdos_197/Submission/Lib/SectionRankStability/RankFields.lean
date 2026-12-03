-- Adapted from: here:o009
import Submission.Lib.RankInheritance

namespace Submission.Lib.SectionRankStability

open Submission.Lib.RankedDilation Submission.Lib.RankInheritance
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

/-- Promotion in a single model preserves the value of any measurable rank field,
including on phase domains where the colour disappears. -/
theorem promote_rank_field {P : Law} {μ : Measure Phase} [IsFiniteMeasure μ]
    {I : Set ℝ} (hI : MeasurableSet I) (hphase : Measure.map (fun u : Entry ↦ u.1.2) P = μ)
    (hpromote : Inherits P P μ I) {S : Set Phase} (hS : MeasurableSet S)
    {R : Phase → ℝ} (hR : Measurable R) {c : Bool}
    (hgraph : ∀ᵐ u ∂(P : Measure Entry), u.1.1 ∈ I ∧ u.2.1 = c → u.1.2 ∈ S → u.2.2 = R u.1.2) :
    ∀ᵐ u ∂(P : Measure Entry), u.2.1 = c → u.1.2 ∈ S → u.2.2 = R u.1.2 := by
  have h₀ := (stable_on_iff hS hI hphase).mpr ⟨R, hR, hgraph⟩
  have h₁ : S ≤ᵐ[μ] stable P μ c univ :=
    (h₀.and (hpromote c)).mono fun _ h ↦ h.2.2 ∘ h.1
  obtain ⟨r, hr, hglobal⟩ := (stable_on_iff hS MeasurableSet.univ hphase).mp h₁
  let diff := S ∩ {p | r p ≠ R p}
  have hdiff : MeasurableSet diff := hS.inter (measurableSet_eq_fun hr hR).compl
  have hab : diff ≤ᵐ[μ] absent P μ c I := by
    apply (absent_on_iff hdiff hI hphase).mpr
    filter_upwards [hgraph, hglobal] with u hu hv hi hs
    exact hs.2 ((hv ⟨mem_univ _, hi.2⟩ hs.1).symm.trans (hu hi hs.1))
  have hzero := (absent_on_iff hdiff MeasurableSet.univ hphase).mp
    ((hab.and (hpromote c)).mono fun _ h ↦ h.2.1 ∘ h.1)
  filter_upwards [hzero, hglobal] with u hz hg hc hs
  have he := hg ⟨mem_univ _, hc⟩ hs
  exact he.trans (not_ne_iff.mp fun h ↦ hz ⟨mem_univ _, hc⟩ ⟨hs, h⟩)

/-- Positive support of the colour on a rank graph makes its phase rank
distribution atomless whenever the colour's unconditional rank marginal is atomless. -/
theorem null_rank_levels {P : Law} {μ : Measure Phase} [IsFiniteMeasure μ] {c : Bool}
    (hphase : Measure.map (fun u : Entry ↦ u.1.2) P = μ) {I : Set ℝ} (hI : MeasurableSet I)
    (hatom : ∀ t : ℝ, rankMarginal P c {t} = 0) {S : Set Phase} (hS : MeasurableSet S)
    (hweight : ∀ᵐ p ∂μ, p ∈ S → p ∉ absent P μ c I)
    {R : Phase → ℝ} (hR : Measurable R)
    (hg : ∀ᵐ u ∂(P : Measure Entry), u.1.1 ∈ I ∧ u.2.1 = c → u.1.2 ∈ S → u.2.2 = R u.1.2)
    (t : ℝ) : Measure.map R (μ.restrict S) {t} = 0 := by
  have hn : ∀ᵐ u ∂(P : Measure Entry), u.2.1 = c → u.2.2 ≠ t := by
    apply (ae_restrict_iff' (measurable_snd.fst (measurableSet_singleton c))).mp
    exact ae_of_ae_map measurable_snd.snd.aemeasurable (measure_eq_zero_iff_ae_notMem.mp (hatom t))
  let L := R ⁻¹' {t} ∩ S
  have hm : MeasurableSet L := (hR (measurableSet_singleton t)).inter hS
  have hL : L ≤ᵐ[μ] absent P μ c I := by
    apply (absent_on_iff hm hI hphase).mpr
    filter_upwards [hn, hg] with u hne hu hband hup
    exact hne hband.2 ((hu hband hup.2).trans hup.1)
  rw [Measure.map_apply hR (measurableSet_singleton t),
    Measure.restrict_apply (hR (measurableSet_singleton t))]
  exact measure_eq_zero_iff_ae_notMem.mpr ((hL.and hweight).mono fun _ he h ↦ he.2 h.2 (he.1 h))

theorem positive_joint_density_of_hits {m : Model} [IsFiniteMeasure m.haar]
    (h : ∀ A : Set Phase, MeasurableSet A → m.ordinaryHaar A ≠ 0 →
      m.haar (project m.ordinaryCoordinate ⁻¹' A ∩
        (stable m.law m.haar false univ ∩ stable m.law m.haar true univ)) ≠ 0) :
    let J := stable m.law m.haar false univ ∩ stable m.law m.haar true univ
    let projected := Measure.map (project m.ordinaryCoordinate) (m.haar.restrict J)
    ∀ᵐ s ∂m.ordinaryHaar, 0 < projected.rnDeriv m.ordinaryHaar s := by
  let π := project m.ordinaryCoordinate
  let J := stable m.law m.haar false univ ∩ stable m.law m.haar true univ
  let projected := Measure.map π (m.haar.restrict J)
  let : IsFiniteMeasure projected := (m.haar.restrict J).isFiniteMeasure_map _
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  apply Measure.rnDeriv_pos'
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hnull
  contrapose! hnull
  rw [Measure.map_apply (measurable_project _) hA,
    Measure.restrict_apply ((measurable_project _) hA)]
  exact h A hA hnull

end Submission.Lib.SectionRankStability
