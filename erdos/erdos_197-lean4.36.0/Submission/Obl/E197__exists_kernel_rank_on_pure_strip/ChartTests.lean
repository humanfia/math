import Submission.Obl.E197__exists_kernel_rank_on_pure_strip.Chart
import Submission.Obl.E197__exists_kernel_rank_on_pure_strip.LineRigidity
import Submission.Lib.RealSiteRanks

namespace Submission.Obl.E197__exists_kernel_rank_on_pure_strip

open MeasureTheory ProbabilityTheory Filter Set
open Submission.Lib.RankedDilation Submission.Lib.StationaryArcKernels
open Submission.Lib.PhaseFibreGeometry
open Submission.Obl.E197__half_arc_at_two_varying_ranks
open Submission.Lib.FullRankSections (OnGraph IndependentRule)
open Submission.Lib.RealSiteRanks (ae_colour_sites_iff ae_layer_dirac_of_graph)

noncomputable section

variable {e : Bool → ℕ → ℕ} {m : Model} {lo hi : ℝ}
variable {W : PureStrip m lo hi} {C : KernelChart m W.character} {L : ℝ × Phase → ℝ}

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

/-- A conull rank bin for the measured colour is conull throughout the
eligible rectangle, since that colour has positive weight there. -/
theorem chart_rank_mem (hm : m.Full e) (hlo : 0 < lo) (hL : Measurable L)
    (hg : OnGraph m.law W.colour L) {B : Set ℝ} (hB : MeasurableSet B)
    (h : ∀ᵐ r ∂rankMarginal m.law W.colour, r ∈ B) :
    ∀ᵐ q ∂chartMeasure C, q ∈ stripSites W → L (chartSite C q) ∈ B := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  have hb := hm.1.2.2.2.2.2.2.2.2.2.2.1
  have hmark := (ae_restrict_iff' (measurable_snd.fst (measurableSet_singleton W.colour))).mp
    (ae_of_ae_map measurable_snd.snd.aemeasurable h)
  have hsite := (ae_colour_sites_iff (c := W.colour) hb (Q := fun z ↦ L z ∈ B) (hL hB)).mp (by
    filter_upwards [hg, hmark] with u hu hu' hc
    exact hu hc ▸ hu' hc)
  have hmeas : MeasurableSet {z : ℝ × Phase | 0 < weight m.law m.haar W.colour z → L z ∈ B} :=
    (measurableSet_lt measurable_const (measurable_phaseWeight m _)).imp (hL hB)
  have hbase := (Measure.ae_prod_iff_ae_ae hmeas).mpr ((Measure.ae_ae_comm hmeas).mpr hsite)
  filter_upwards [ae_chart_of_ae hm.1 C hbase, chart_weight_pos hm W hlo C] with q hq hw hs
  exact hq (hlo.trans hs.1.1.1) (hw hs)

theorem chart_rank_pos (hm : m.Full e) (hlo : 0 < lo) (hL : Measurable L)
    (hg : OnGraph m.law W.colour L) :
    ∀ᵐ q ∂chartMeasure C, q ∈ stripSites W → 0 < L (chartSite C q) := by
  apply chart_rank_mem (C := C) hm hlo hL hg (measurableSet_Ioi (a := 0))
  obtain ⟨b,_,hb⟩ := hm.1.2.2.2.2.2.2.2.2.2.2.2.1 W.colour
  rw [hb]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := b)),
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 0)] with r hr hne
  exact lt_of_le_of_ne hr.1 hne.symm

theorem chart_dirac (hm : m.Full e) (hlo : 0 < lo) (hL : Measurable L)
    (hg : OnGraph m.law W.colour L) :
    ∀ᵐ q ∂chartMeasure C, q ∈ stripSites W →
      (layerRanks m.law W.colour).condKernel (chartSite C q) = Measure.dirac (L (chartSite C q)) := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  have hd := ae_layer_dirac_of_graph (H := m.haar) hL hg
  filter_upwards [ae_chart_of_ae hm.1 C hd, chart_weight_pos hm W hlo C] with q hq hw hs
  exact hq (hlo.trans hs.1.1.1) (hw hs)

theorem chart_rankTests (hm : m.Full e) (hlo : 0 < lo) (hL : Measurable L)
    (hg : OnGraph m.law W.colour L) (hi : IndependentRule m W.colour L) :
    RankTests (chartMeasure C) (stripSites W) (L ∘ chartSite C) := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsProbabilityMeasure C.haar := ⟨C.mass⟩
  let : C.haar.IsAddHaarMeasure := C.isHaar
  let : CompactSpace (angleKernel m W.character) :=
    isCompact_iff_compactSpace.mp (closed_angleKernel hm.1 W.character).isCompact
  let : SecondCountableTopology Torus := EMetric.secondCountable_of_sigmaCompact _
  let : SecondCountableTopology Phase := inferInstanceAs (SecondCountableTopology (ℕ → Torus))
  let : SecondCountableTopology (angleKernel m W.character) := TopologicalSpace.Subtype.secondCountableTopology _
  refine ⟨measurable_stripSites W, hL.comp (measurable_chartSite C), ?_, ?_⟩
  · intro r
    apply chart_rank_mem hm hlo hL hg (measurableSet_singleton r).compl
    obtain ⟨b,_,hb⟩ := hm.1.2.2.2.2.2.2.2.2.2.2.2.1 W.colour
    rw [hb]
    exact ae_restrict_of_ae (volume.ae_ne r)
  · let ray := Ioi (0:ℝ) ×ˢ (univ : Set Phase)
    have hray : MeasurableSet ray := measurableSet_Ioi.prod .univ
    have h := (ae_expMeasure_prod_prod_iff m.haar one_pos).mp hi
    rw [Measure.restrict_prod_eq_prod_univ, Measure.prod_restrict,
      ae_restrict_iff' (hray.prod hray)] at h
    have hq := chartSite_qmp hm.1 C
    have hw := chart_weight_pos hm W hlo C
    let μ := chartMeasure C
    let : μ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure plane C.haar
    have href : QuasiMeasurePreserving (fun z : Domain m W.character × Domain m W.character ↦
        z.2+z.2-z.1) (μ.prod μ) μ :=
      reflection_qmp μ
    filter_upwards [(hq.prodMap hq).ae h, Measure.quasiMeasurePreserving_fst.ae hw,
      Measure.quasiMeasurePreserving_snd.ae hw, href.ae hw] with p hp ha hb hd h₁ h₂ h₃
    let F := chartSite C
    have hreflect : reflect (F p.1) (F p.2) = F (p.2+p.2-p.1) := by
      simp only [reflect, map_sub, map_add]
    have hp' := hp ⟨⟨hlo.trans h₁.1.1.1, mem_univ _⟩, ⟨hlo.trans h₂.1.1.1, mem_univ _⟩⟩
    change (F p.1).1 ∈ Submission.Lib.FullRankSections.sites m.law m.haar W.colour (F p.1).2 →
      (F p.2).1 ∈ Submission.Lib.FullRankSections.sites m.law m.haar W.colour (F p.2).2 →
      (reflect (F p.1) (F p.2)).1 ∈ Submission.Lib.FullRankSections.sites m.law m.haar W.colour
        (reflect (F p.1) (F p.2)).2 → L (F p.2) ∉ uIoo (L (F p.1)) (L (reflect (F p.1) (F p.2))) at hp'
    rw [hreflect] at hp'
    exact hp' ⟨hlo.trans h₁.1.1.1, ha h₁⟩ ⟨hlo.trans h₂.1.1.1, hb h₂⟩
      ⟨hlo.trans h₃.1.1.1, hd h₃⟩

end
end Submission.Obl.E197__exists_kernel_rank_on_pure_strip
