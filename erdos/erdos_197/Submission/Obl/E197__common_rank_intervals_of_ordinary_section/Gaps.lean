import Submission.Obl.E197__common_rank_intervals_of_ordinary_section.Components
import Submission.Obl.E197__common_rank_intervals_of_ordinary_section.Promotion
import Submission.Lib.LinkedPhaseSections
import Submission.Lib.ExclusiveFibreRanks
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.RankGraph

namespace Submission.Obl.E197__common_rank_intervals_of_ordinary_section

open Submission.Lib.RankedDilation Submission.Lib.RankInheritance
open Submission.Lib.OrdinaryProjectionModel Submission.Lib.LinkedPhaseSections
open Submission.Lib.OrdinaryBandDisintegration Submission.Lib.OrdinaryRankSections
open Submission.Lib.ResidueMeans Submission.Lib.RankComponents
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

def Gap (Q : Law) (H : Measure Phase) (s : Phase) : Prop :=
  ∃ (c : Bool) (a b : ℚ), 0 < a ∧ a < b ∧ s ∈ absent Q H c (Ioo (a:ℝ) b)

private theorem measurableSet_gap (Q : Law) (H : Measure Phase) :
    MeasurableSet {s | Gap Q H s} := by
  simp only [Gap, ofPred_exists, ofPred_and]
  exact MeasurableSet.iUnion fun c ↦ MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion
    fun b ↦ (MeasurableSet.const _).inter ((MeasurableSet.const _).inter measurableSet_absent)

/-- Excluding genuine gaps only requires testing fibres on which both colours
occur somewhere. A globally absent colour will be treated separately. -/
theorem gap_implies_absent {e : Bool → ℕ → ℕ} {d : Model} (hd : d.Realizes e)
    (hreg : d.Regular) (hex : d.WideBandExclusion)
    (hord : ∀ c, OrderedWeights (projectLaw d.ordinaryCoordinate d.law) d.ordinaryHaar c)
    {G : Set Phase} (hG : ∀ᵐ s ∂d.ordinaryHaar, s ∈ G)
    (hlink : ∀ s ∈ G, ∀ t ∈ G,
      Gap (ordinaryModel d).law d.ordinaryHaar s → Gap (ordinaryModel d).law d.ordinaryHaar t →
      LinkedAtOrigin (ordinaryModel d) s t) :
    let Q := projectLaw d.ordinaryCoordinate d.law
    let H := d.ordinaryHaar
    ∀ᵐ s ∂H, Gap Q H s → ∃ c, s ∈ absent Q H c (Ioi 0) := by
  classical
  let Q := projectLaw d.ordinaryCoordinate d.law
  let H := d.ordinaryHaar
  have hreal := realizes_ordinaryModel hd
  obtain ⟨_,_,_,_,hm,_,_,_,_,_,hb,hrank,_⟩ := hreal
  let : IsProbabilityMeasure H := ⟨hm⟩
  have hbase : Measure.map Prod.fst (Q : Measure Entry) = (expMeasure 1).prod H := hb
  have hphase := phase_marginal_of_base hbase
  let T := {s | Gap Q H s ∧ ∀ c, s ∉ absent Q H c (Ioi 0)}
  let B (c : Bool) := T ∩ common Q H c (Ioi 0)
  have hT : MeasurableSet T := by
    simp only [T, ofPred_and, ofPred_forall]
    exact (measurableSet_gap Q H).inter (MeasurableSet.iInter (fun c : Bool ↦ (measurableSet_absent (P := Q) (haar := H)
      (I := Ioi 0) (c := c)).compl))
  have hB (c : Bool) : MeasurableSet (B c) := hT.inter measurableSet_common
  have hprom := origin_stable_to_axis hd hreg
  have hex' := ae_not_both_common hd hex
  have hhit : ∀ᵐ s ∂H, s ∈ T → ∃ c, s ∈ B c := by
    filter_upwards [hG, hprom, Submission.Lib.ExclusiveFibreRanks.ae_weights_add hbase] with s hs hp hsum hmem
    obtain ⟨b,hb,h₀ | h₁⟩ := hlink s hs s hs hmem.1 hmem.1 false true 1 one_pos
      (hsum.mono fun x hx ↦ by
        change weight Q H false (x,s) + weight Q H true (1*x,s) ≤ 1
        simpa only [one_mul] using hx.le)
    · exact ⟨_, hmem, (hp _ b hb h₀).resolve_left (hmem.2 _)⟩
    · exact ⟨_, hmem, (hp _ b hb h₁).resolve_left (hmem.2 _)⟩
  have hnull (c : Bool) : H (B c) = 0 := by
    by_contra hn
    let R := bandRankField Q c (Ioi 0)
    have hR : Measurable R := measurable_bandRankField
    have hgraph : ∀ᵐ u ∂(Q : Measure Entry), u.1.1 ∈ Ioi 0 ∧ u.2.1 = c →
        u.1.2 ∈ B c → u.2.2 = R u.1.2 := by
      apply (ae_band_iff (Q := fun z ↦ z.1 ∈ B c → z.2 = R z.1)
        ((measurable_fst (hB c)).imp (measurableSet_eq_fun measurable_snd (hR.comp measurable_fst)))
        measurableSet_Ioi).mpr
      apply Eventually.of_forall
      intro s
      by_cases hs : s ∈ B c
      · exact (ae_eq_bandRankField hs.2.2).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ (hs h).elim
    have hlevels : ∀ t, Measure.map R (H.restrict (B c)) {t} = 0 := by
      apply Submission.Lib.SectionRankStability.null_rank_levels hphase measurableSet_Ioi _ (hB c)
        (Eventually.of_forall (fun s hs ↦ hs.1.2 c)) hR hgraph
      intro t
      obtain ⟨m,_,hm⟩ := hrank c
      change rankMarginal ((ordinaryModel d).law : Measure Entry) c {t} = 0
      rw [hm]
      simp
    obtain ⟨a,b,r,ha,hr⟩ :=
      Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.ordered_rank_bins
        (pos_iff_ne_zero.mpr hn) hR hlevels
    let small := B c ∩ R ⁻¹' Ioo (a:ℝ) b
    let large := B c ∩ R ⁻¹' Ioo (b:ℝ) r
    have hgood : ∀ᵐ s ∂H, s ∈ G ∧
        (∀ (k : Bool) (b : ℚ), 0 < b → s ∈ stable Q H k (Ioo 0 (b:ℝ)) →
          s ∈ stable Q H k (Ioi 0)) ∧
        (∀ k, s ∈ common Q H k (Ioi 0) → s ∉ common Q H (!k) (Ioi 0)) :=
      hG.and (hprom.and hex')
    have : NeBot (ae (H.restrict small)) := ae_restrict_neBot.mpr ha.ne'
    have : NeBot (ae (H.restrict large)) := ae_restrict_neBot.mpr hr.ne'
    obtain ⟨s, hs, hgs, hsord⟩ := ((ae_restrict_mem
      (μ := H) ((hB c).inter (hR (measurableSet_Ioo (a := (a:ℝ)) (b := (b:ℝ)))))).and
      (ae_restrict_of_ae (hgood.and (hord c)))).exists
    obtain ⟨t, ht, hgt, htord⟩ := ((ae_restrict_mem
      (μ := H) ((hB c).inter (hR (measurableSet_Ioo (a := (b:ℝ)) (b := (r:ℝ)))))).and
      (ae_restrict_of_ae (hgood.and hsord))).exists
    have hle := htord hs.1.2 ht.1.2 (hs.2.2.trans ht.2.1)
    obtain ⟨u, hu, hv | hw⟩ := hlink s hgs.1 t hgt.1 hs.1.1.1 ht.1.1.1 c c 2 two_pos hle
    · exact hgs.2.2 c hs.1.2 ((hgs.2.1 _ u hu hv).resolve_left (hs.1.1.2 _))
    · exact hgt.2.2 c ht.1.2 ((hgt.2.1 _ u hu hw).resolve_left (ht.1.1.2 _))
  filter_upwards [hhit, ae_all_iff.mpr fun c ↦ measure_eq_zero_iff_ae_notMem.mp (hnull c)]
    with s hs hn hgap
  by_contra! ha
  obtain ⟨c,hc⟩ := hs ⟨hgap,ha⟩
  exact hn c hc

/-- The common-rank conclusion on a residue follows from gap exclusion for
colours that both occur on the positive axis. -/
theorem rank_intervals_of_gap_exclusion {Q : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hbase : Measure.map Prod.fst (Q : Measure Entry) = (expMeasure 1).prod H)
    (hgaps : ∀ᵐ s ∂H, Gap Q H s → ∃ c, s ∈ absent Q H c (Ioi 0)) :
    ∀ᵐ s ∂H, ∀ p : RankSection, Represents p Q H s → p.HasComplementaryWeights →
      ∀ c : Bool, (commonOpen Q H c s = Ioi 0 → s ∈ common Q H c (Ioi 0)) ∧
        MaximalOnComponents p c (commonOpen Q H c s) := by
  classical
  have hb (c : Bool) (a b : ℚ) : ∀ᵐ s ∂H, 0 < a → ∀ p : RankSection, Represents p Q H s →
      (s ∉ absent Q H c (Ioo (a:ℝ) b) ↔ Present p c (Ioo (a:ℝ) b)) ∧
      (s ∈ common Q H c (Ioo (a:ℝ) b) ↔ Present p c (Ioo (a:ℝ) b) ∧
        p.IsConstantRankOn c (Ioo (a:ℝ) b)) := by
    by_cases ha : 0 < a
    · exact (band_characterization hbase c measurableSet_Ioo (fun _ h ↦
        (show (0:ℝ) < a by exact_mod_cast ha).trans h.1)).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ ha' ↦ (ha ha').elim
  filter_upwards [hgaps, ae_all_iff.mpr fun c ↦ ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (hb c a),
    ae_all_iff.mpr fun c ↦ band_characterization hbase c measurableSet_Ioi (Subset.rfl (s := Ioi 0))]
    with s hgap hbands haxis p hp hsum c
  have hband (a b : ℚ) (ha : 0 < a) := (hbands c a b ha p hp).2
  by_cases hc : s ∈ absent Q H c (Ioi 0)
  · have hz : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), p c x univ = 0 :=
      not_not.mp (fun h ↦ ((haxis c p hp).1.mpr h) hc)
    have he : commonOpen Q H c s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨a,b,ha,hz',hs⟩
      have hsub : Ioo (a:ℝ) b ⊆ Ioi 0 := fun z h ↦ (show (0:ℝ) < a by exact_mod_cast ha).trans h.1
      exact ((hband a b ha).mp hs).1 (ae_restrict_of_ae_restrict_of_subset hsub hz)
    rw [he]
    exact ⟨fun he ↦ False.elim ((nonempty_Ioi (a := (0:ℝ))).ne_empty he.symm), fun _ hx ↦ hx.elim⟩
  · apply components_of_present c _ _ (haxis c p hp).2
    · intro a b ha hab
      by_cases hg : Gap Q H s
      · obtain ⟨k,hk⟩ := hgap hg
        have hne : k ≠ c := fun he ↦ hc (he ▸ hk)
        have hz : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), p k x univ = 0 :=
          not_not.mp (fun h ↦ ((haxis k p hp).1.mpr h) hk)
        have hsub : Ioo a b ⊆ Ioi 0 := fun x h ↦ ha.trans h.1
        intro hzero
        have : NeBot (ae (volume.restrict (Ioo a b))) := ae_restrict_neBot.mpr
          (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)).ne'
        obtain ⟨x,hc',hk',hw⟩ := (hzero.and ((ae_restrict_of_ae_restrict_of_subset hsub hz).and
          (ae_restrict_of_ae_restrict_of_subset hsub hsum))).exists
        cases k <;> cases c <;> simp_all
      · obtain ⟨q,haq,hqb⟩ := exists_rat_btwn hab
        obtain ⟨r,hqr,hrb⟩ := exists_rat_btwn hqb
        have hq : 0 < q := by exact_mod_cast ha.trans haq
        have hqr' : q < r := by exact_mod_cast hqr
        have hn : s ∉ absent Q H c (Ioo (q:ℝ) r) := fun h ↦ hg ⟨c,q,r,hq,hqr',h⟩
        exact fun hz ↦ ((hbands c q r hq p hp).1.mp hn)
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo haq.le hrb.le) hz)
    · exact hband

theorem rank_intervals_of_ordinary_link {e : Bool → ℕ → ℕ} {d : Model} (hd : d.Full e)
    (hreg : d.Regular) (hex : d.WideBandExclusion)
    (hord : ∀ c, OrderedWeights (projectLaw d.ordinaryCoordinate d.law) d.ordinaryHaar c)
    (hlink : ∃ G : Set Phase, (∀ᵐ s ∂d.ordinaryHaar, s ∈ G) ∧
      ∀ s ∈ G, ∀ t ∈ G, Gap (ordinaryModel d).law d.ordinaryHaar s →
        Gap (ordinaryModel d).law d.ordinaryHaar t → LinkedAtOrigin (ordinaryModel d) s t) :
    let Q := projectLaw d.ordinaryCoordinate d.law
    let H := d.ordinaryHaar
    ∀ᵐ s ∂H, ∀ p : RankSection, Represents p Q H s → p.HasComplementaryWeights →
      p.HasReflectionInequality → ∀ c, (commonOpen Q H c s = Ioi 0 → s ∈ common Q H c (Ioi 0)) ∧
        MaximalOnComponents p c (commonOpen Q H c s) := by
  obtain ⟨G,hG,hG'⟩ := hlink
  have hg := gap_implies_absent hd.1 hreg hex hord hG hG'
  obtain ⟨_,_,_,_,hm,_,_,_,_,_,hb,_⟩ := realizes_ordinaryModel hd.1
  let : IsProbabilityMeasure d.ordinaryHaar := ⟨hm⟩
  filter_upwards [rank_intervals_of_gap_exclusion hb hg] with s hs p hp hw _
  exact hs p hp hw

end
end Submission.Obl.E197__common_rank_intervals_of_ordinary_section
