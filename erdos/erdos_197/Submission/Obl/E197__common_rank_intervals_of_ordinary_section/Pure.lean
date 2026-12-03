import Submission.Obl.E197__common_rank_intervals_of_ordinary_section.Components
import Submission.Lib.SectionRankStability.RealSupports

namespace Submission.Obl.E197__common_rank_intervals_of_ordinary_section

open Set Filter MeasureTheory ProbabilityTheory
open Submission.Lib.RankedDilation Submission.Lib.RankComponents
open Submission.Lib.OrdinaryBandDisintegration Submission.Lib.OrdinaryRankSections
open Submission.Lib.ResidueMeans Submission.Lib.SectionRankStability
open scoped ENNReal Topology

noncomputable section

/-- Two reference sites in a pure colour have total weight two. Once one rank
occupies positive measure, its reflected pairs exclude the other ranks on the
entire pure interval. -/
theorem constant_of_pure_seed {p : RankSection} (hr : p.HasReflectionInequality)
    {c : Bool} {I J : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected) (hpos : I ⊆ Ioi 0)
    (hpure : ∀ᵐ x ∂volume.restrict I, p c x univ = 1)
    (hJ : IsOpen J) (hne : J.Nonempty) (hsub : J ⊆ I)
    (hseed : p.IsConstantRankOn c J) : p.IsConstantRankOn c I := by
  obtain ⟨v,hv⟩ := hseed
  let P := {x ∈ I | p c x {v}ᶜ = 0}
  let D := I \ P
  have hP : MeasurableSet P := hI.measurableSet.inter
    (((p c).measurable_coe (measurableSet_singleton v).compl) (measurableSet_singleton 0))
  have hD : MeasurableSet D := hI.measurableSet.diff hP
  have hu : P ∪ D = I := union_sdiff_cancel (show P ⊆ I from fun _ h ↦ h.1)
  have hsup : realSupport I = realSupport P ∪ realSupport D := by
    change (volume.restrict I).support = _ ∪ _
    conv_lhs => rw [← hu, Measure.restrict_union disjoint_sdiff_right hD, Measure.support_add]
    rfl
  have hcover : I ⊆ realSupport I := by
    intro x hx
    apply (Measure.mem_support_iff_forall x).mpr
    intro V hV
    obtain ⟨W,hWV,hW,hxW⟩ := mem_nhds_iff.mp hV
    apply lt_of_lt_of_le _ (measure_mono hWV)
    rw [Measure.restrict_apply hW.measurableSet]
    exact (hW.inter hI).measure_pos volume ⟨x,hxW,hx⟩
  have hseen : (volume.restrict P) I ≠ 0 := by
    intro hz
    have hbad : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ I ∩ P :=
      measure_eq_zero_iff_ae_notMem.mp (by simpa only [Measure.restrict_apply hI.measurableSet] using hz)
    have : NeBot (ae (volume.restrict J)) := ae_restrict_neBot.mpr (hJ.measure_pos volume hne).ne'
    obtain ⟨x,hx,hrank,hnot⟩ := ((ae_restrict_mem (μ := volume) hJ.measurableSet).and
      (hv.and (ae_restrict_of_ae hbad))).exists
    exact hnot ⟨hsub hx, hsub hx, hrank⟩
  have hp := (ae_restrict_iff' hI.measurableSet).mp hpure
  have hpair := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have hdis := disjoint_support_of_tied_reflection hP hD hI hord (hsup ▸ hcover)
    (Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr hseen)) (by
      filter_upwards [hpair.quasiMeasurePreserving.ae (hr c v), Measure.quasiMeasurePreserving_fst.ae hp,
        Measure.quasiMeasurePreserving_snd.ae hp] with z hz h₁ h₂ h₁P h₂P hbad
      have hdiff : p c (2*z.2-z.1) {v}ᶜ ≠ 0 := fun h ↦ hbad.2 ⟨hbad.1,h⟩
      have hle := hz (hpos h₂P.1) (hpos h₁P.1) (hpos hbad.1) h₂P.2 h₁P.2 hdiff
      change p c z.2 univ + p c z.1 univ ≤ 1 at hle
      rw [h₂ h₂P.1, h₁ h₁P.1] at hle
      norm_num at hle)
  have hs : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ D → x ∈ realSupport D :=
    (ae_restrict_iff' hD).mp Measure.support_mem_ae
  refine ⟨v, (ae_restrict_iff' hI.measurableSet).mpr ?_⟩
  filter_upwards [hs] with x hx hmem
  by_contra hn
  exact disjoint_left.mp hdis hmem (hx ⟨hmem,fun h ↦ hn h.2⟩)

theorem ae_pure_interval_rank_of_outside_bound {Q : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hbase : Measure.map Prod.fst (Q : Measure Entry) = (expMeasure 1).prod H) :
    ∀ᵐ s ∂H, ∀ (p : RankSection), Represents p Q H s → p.HasReflectionInequality →
      ∀ c, (∀ᵐ x ∂expMeasure 1, x ∉ commonOpen Q H c s → weight Q H c (x,s) ≤ 1/2) →
      ∀ (a b : ℝ), 0 ≤ a → a < b →
        (∀ᵐ x ∂volume.restrict (Ioo a b), p c x univ = 1) → p.IsConstantRankOn c (Ioo a b) := by
  have hband (c : Bool) (u v : ℚ) : ∀ᵐ s ∂H, 0 < u → ∀ p : RankSection, Represents p Q H s →
      s ∈ common Q H c (Ioo (u:ℝ) v) → p.IsConstantRankOn c (Ioo (u:ℝ) v) := by
    by_cases hu : 0 < u
    · have hpos : Ioo (u:ℝ) v ⊆ Ioi 0 := fun x hx ↦ (by exact_mod_cast hu : (0:ℝ) < u).trans hx.1
      filter_upwards [band_characterization hbase c measurableSet_Ioo hpos] with s hs _ p hp hc
      exact ((hs p hp).2.mp hc).2
    · exact .of_forall fun _ h ↦ (hu h).elim
  filter_upwards [ae_all_iff.mpr fun c ↦ ae_all_iff.mpr fun u ↦ ae_all_iff.mpr (hband c u)]
    with s hs p hp hr c hout a b ha hab hpure
  have hpos : Ioo a b ⊆ Ioi 0 := fun _ h ↦ ha.trans_lt h.1
  have hwt : ∀ᵐ x ∂expMeasure 1, (p c x univ).toReal = weight Q H c (x,s) := by
    filter_upwards [hp c] with x hx
    rw [hx]
    simp [ENNReal.toReal_ofReal (show 0 ≤ weight Q H c (x,s) from ENNReal.toReal_nonneg)]
  have : NeBot (ae (volume.restrict (Ioo a b))) :=
    ae_restrict_neBot.mpr (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)).ne'
  have hboth := ae_restrict_of_ae_restrict_of_subset hpos
    (Submission.Lib.DyadicSections.positiveVolume_ac_exp.ae_le (hwt.and hout))
  obtain ⟨x,hx,hpurex,hw,ho⟩ := ((ae_restrict_mem (μ := volume) (s := Ioo a b) measurableSet_Ioo).and
    (hpure.and hboth)).exists
  have hxO : x ∈ commonOpen Q H c s := by
    by_contra h
    specialize ho h
    rw [← hw, hpurex, ENNReal.toReal_one] at ho
    norm_num at ho
  obtain ⟨u,v,hu,hx',hc⟩ := hxO
  let J := Ioo a b ∩ Ioo (u:ℝ) v
  have hseed := hs c u v hu p hp hc
  apply constant_of_pure_seed hr isOpen_Ioo ordConnected_Ioo hpos hpure
    (J := J) (isOpen_Ioo.inter isOpen_Ioo) ⟨x,hx,hx'⟩ inter_subset_left
  obtain ⟨R,hR⟩ := hseed
  exact ⟨R, ae_restrict_of_ae_restrict_of_subset inter_subset_right hR⟩

end
end Submission.Obl.E197__common_rank_intervals_of_ordinary_section
