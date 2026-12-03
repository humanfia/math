import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Labels
import Submission.Lib.SectionRankStability.RankFields
import Submission.Lib.NormalizedDilation.Projection

/-! Ordinary rank graphs, two ordered bins of positive mass, and the density of a
full-phase rank window above such a bin. -/

namespace Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues

open Submission.Lib.RankedDilation Submission.Lib.RankInheritance
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

noncomputable section

theorem ordinary_graph {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e) (c : Bool)
    {B : Set Phase} (hB : MeasurableSet B)
    (hc : B ⊆ common (projectLaw m.ordinaryCoordinate m.law) m.ordinaryHaar c univ) :
    ∃ R : Phase → ℝ, Measurable R ∧
      (∀ t, Measure.map R (m.ordinaryHaar.restrict B) {t} = 0) ∧
      ∀ᵐ u ∂(m.law : Measure Entry), u.2.1 = c →
        project m.ordinaryCoordinate u.1.2 ∈ B → u.2.2 = R (project m.ordinaryCoordinate u.1.2) := by
  obtain ⟨_, _, _, _, hprob, _, _, _, _, _, hbase, hranks, _⟩ := hm
  let : IsProbabilityMeasure m.haar := ⟨hprob⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  let Q := projectLaw m.ordinaryCoordinate m.law
  have hphase : Measure.map (fun u : Entry ↦ u.1.2) Q = m.ordinaryHaar := by
    rw [show Q = projectLaw _ _ from rfl, phase_projectLaw, phase_marginal_of_base hbase]
    rfl
  obtain ⟨R, hR, hgraph⟩ := (stable_on_iff (c := c) hB MeasurableSet.univ hphase).mp
    (Eventually.of_forall (fun p hp ↦ Or.inr (hc hp)))
  refine ⟨R, hR, ?_, ?_⟩
  · apply Submission.Lib.SectionRankStability.null_rank_levels hphase MeasurableSet.univ _ hB
      (Eventually.of_forall fun p hp ↦ (hc hp).1.ne') hR hgraph
    intro t
    obtain ⟨mass, _, he⟩ := hranks c
    change rankMarginal (Measure.map (Submission.Lib.NormalizedDilation.projectEntry _) _) c {t} = 0
    rw [Submission.Lib.NormalizedDilation.rankMarginal_map_projectEntry, he]
    simp
  · have hfull := ae_of_ae_map (measurable_projectEntry m.ordinaryCoordinate).aemeasurable
      (show ∀ᵐ u ∂(Q : Measure Entry), _ from hgraph)
    exact hfull.mono fun u h hc ↦ h ⟨mem_univ _, hc⟩

/-- An atomless real law of positive mass meets two disjoint rational open intervals. -/
theorem ordered_rank_bins {μ : Measure Phase} [IsFiniteMeasure μ] {B : Set Phase}
    (hpos : 0 < μ B) {R : Phase → ℝ} (hR : Measurable R)
    (hn : ∀ t, Measure.map R (μ.restrict B) {t} = 0) :
    ∃ a b d : ℚ, 0 < μ (B ∩ R ⁻¹' Ioo (a : ℝ) b) ∧ 0 < μ (B ∩ R ⁻¹' Ioo (b : ℝ) d) := by
  let ν := Measure.map R (μ.restrict B)
  have hν : 0 < ν univ := by simpa [ν, Measure.map_apply hR] using hpos
  let : NeZero ν := ⟨Measure.measure_univ_ne_zero.mp hν.ne'⟩
  have hs : ∀ᵐ t ∂ν, t ∈ ν.support := Measure.support_mem_ae
  obtain ⟨x, hx⟩ := hs.exists
  have hne : ∀ᵐ t ∂ν, t ≠ x := measure_eq_zero_iff_ae_notMem.mp (hn x)
  obtain ⟨y, hy, hyx⟩ := (hs.and hne).exists
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ ν.support, ∃ v ∈ ν.support, u < v := by
    rcases lt_or_gt_of_ne hyx with h | h
    · exact ⟨y, hy, x, hx, h⟩
    · exact ⟨x, hx, y, hy, h⟩
  obtain ⟨a, ha⟩ := exists_rat_lt u
  obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn huv
  obtain ⟨d, hd⟩ := exists_rat_gt v
  have h₁ := (Measure.mem_support_iff_forall u).mp hu _ (Ioo_mem_nhds ha hb₁)
  have h₂ := (Measure.mem_support_iff_forall v).mp hv _ (Ioo_mem_nhds hb₂ hd)
  refine ⟨a, b, d, ?_, ?_⟩
  · simpa only [ν, Measure.map_apply hR measurableSet_Ioo,
      Measure.restrict_apply (hR measurableSet_Ioo), inter_comm] using h₁
  · simpa only [ν, Measure.map_apply hR measurableSet_Ioo,
      Measure.restrict_apply (hR measurableSet_Ioo), inter_comm] using h₂

theorem density_on_rank_graph {m : Model} [IsFiniteMeasure m.haar]
    {B : Set Phase} (hB : MeasurableSet B) {R : Phase → ℝ} (hR : Measurable R)
    {c : Bool} (hgraph : ∀ᵐ u ∂(m.law : Measure Entry), u.2.1 = c →
      project m.ordinaryCoordinate u.1.2 ∈ B → u.2.2 = R (project m.ordinaryCoordinate u.1.2))
    (l : Label) (hl : l.colour = c) :
    ∀ᵐ u ∂(expMeasure 1).prod m.haar, 0 < u.1 → u.1 ∈ Ioo (l.realLower : ℝ) l.realUpper →
      project m.ordinaryCoordinate u.2 ∈ B →
      R (project m.ordinaryCoordinate u.2) ∈ Ioo (l.rankLower : ℝ) l.rankUpper →
      l.density m u = weight m.law m.haar c u := by
  let base := (expMeasure 1).prod m.haar
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let π := project m.ordinaryCoordinate
  let T : Set (ℝ × Phase) := {u | 0 < u.1 ∧ u.1 ∈ Ioo (l.realLower : ℝ) l.realUpper ∧
    π u.2 ∈ B ∧ R (π u.2) ∈ Ioo (l.rankLower : ℝ) l.rankUpper}
  have hπ : Measurable (fun u : ℝ × Phase ↦ π u.2) := (measurable_project _).comp measurable_snd
  have hT : MeasurableSet T := by
    change MeasurableSet (Prod.fst ⁻¹' Ioi (0 : ℝ) ∩
      (Prod.fst ⁻¹' Ioo (l.realLower : ℝ) l.realUpper ∩
        ((fun u : ℝ × Phase ↦ π u.2) ⁻¹' B ∩
          (R ∘ fun u : ℝ × Phase ↦ π u.2) ⁻¹' Ioo (l.rankLower : ℝ) l.rankUpper)))
    exact (measurable_fst measurableSet_Ioi).inter ((measurable_fst measurableSet_Ioo).inter
      ((hπ hB).inter ((hR.comp hπ) measurableSet_Ioo)))
  let window := Measure.map Prod.fst ((m.law : Measure Entry).restrict l.window)
  let colour := Measure.map Prod.fst ((m.law : Measure Entry).restrict {u | u.2.1 = c})
  let : IsFiniteMeasure window := Measure.isFiniteMeasure_map _ _
  let : IsFiniteMeasure colour := Measure.isFiniteMeasure_map _ _
  have heq : window.restrict T = colour.restrict T := by
    dsimp only [window, colour]
    rw [Measure.restrict_map measurable_fst hT, Measure.restrict_map measurable_fst hT,
      Measure.restrict_restrict (measurable_fst hT), Measure.restrict_restrict (measurable_fst hT)]
    apply congrArg (Measure.map Prod.fst)
    apply Measure.restrict_congr_set
    filter_upwards [hgraph] with u hu
    constructor
    · intro h
      exact ⟨h.1, h.2.2.2.1.trans hl⟩
    · rintro ⟨h, hcolour⟩
      exact ⟨h, h.1, h.2.1, hcolour.trans hl.symm, (hu hcolour h.2.2.1).symm ▸ h.2.2.2⟩
  have hco : Measure.map Prod.fst (layerRanks m.law c) = colour :=
    Measure.map_map measurable_fst (measurable_fst.prodMk measurable_snd.snd)
  have hw := Measure.rnDeriv_restrict window base hT
  have hc := Measure.rnDeriv_restrict colour base hT
  rw [heq] at hw
  filter_upwards [hw.symm.trans hc] with u hu hx hreal hB' hr
  have ht : u ∈ T := ⟨hx, hreal, hB', hr⟩
  rw [indicator_of_mem ht, indicator_of_mem ht] at hu
  change (window.rnDeriv base u).toReal = ((Measure.map Prod.fst (layerRanks m.law c)).rnDeriv base u).toReal
  rw [hco, hu]

end
end Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
