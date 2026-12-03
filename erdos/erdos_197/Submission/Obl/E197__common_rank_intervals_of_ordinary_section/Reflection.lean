import Submission.Lib.RankComponents
import Submission.Lib.SectionRankStability.RealSupports

namespace Submission.Obl.E197__common_rank_intervals_of_ordinary_section

open Set Filter MeasureTheory ProbabilityTheory
open Submission.Lib.RankComponents Submission.Lib.SectionRankStability
open scoped ENNReal Topology

noncomputable section

/-- Essential positive anchors whose colour measure is not supported at v. -/
def disagree (p : RankSection) (c : Bool) (v : ℝ) : Set ℝ :=
  {x | 0 < x ∧ p c x {v}ᶜ ≠ 0}

private theorem measurableSet_disagree (p : RankSection) (c : Bool) (v : ℝ) :
    MeasurableSet (disagree p c v) :=
  (measurableSet_Ioi (a := (0:ℝ))).inter
    (((p c).measurable_coe (measurableSet_singleton v).compl) (measurableSet_singleton 0)).compl

/-- On a band of rank v, the weight inequality holds at every anchor in the
essential support of the disagreeing ranks, including both finite boundaries. -/
theorem reflection_at_disagree_support {p : RankSection}
    (hw : p.HasComplementaryWeights) (hr : p.HasReflectionInequality)
    {c : Bool} {v : ℝ} {T : Set ℝ} (hT : MeasurableSet T) (hpos : T ⊆ Ioi 0)
    (hpin : ∀ᵐ x ∂volume.restrict T, p c x {v}ᶜ = 0)
    {z : ℝ} (hz : z ∈ realSupport (disagree p c v)) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ T → 2*x-z ∈ T →
      p.weight c x + p.weight c (2*x-z) ≤ 1 := by
  let w := p.weight c
  have hwm : Measurable w :=
    ENNReal.measurable_toReal.comp ((p c).measurable_coe MeasurableSet.univ)
  let part (r : ℝ) := T ∩ {x | r < w x}
  have hm (r : ℝ) : MeasurableSet (part r) := hT.inter (measurableSet_lt measurable_const hwm)
  have hp := (ae_restrict_iff' hT).mp hpin
  have hweight : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ T → p c x univ ≠ ⊤ := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hw] with x hx hmem
    have h := hx (hpos hmem)
    have hfin := ENNReal.add_ne_top.mp (h.trans_ne ENNReal.one_ne_top)
    cases c
    · exact hfin.1
    · exact hfin.2
  have hswap := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have hnull (q : ℚ) : volume (overlap (part (1-q)) (part q) z) = 0 := by
    apply overlap_null_on_support (hm _) (hm _) (measurableSet_disagree p c v) _ z hz
    filter_upwards [hswap.quasiMeasurePreserving.ae (hr c v),
      Measure.quasiMeasurePreserving_fst.ae (hp.and hweight),
      Measure.quasiMeasurePreserving_snd.ae (hp.and hweight)] with u hu h₁ h₂ hfirst hmid hbad
    have h := hu (hpos hmid.1) (hpos hfirst.1) hbad.1 (h₂.1 hmid.1) (h₁.1 hfirst.1) hbad.2
    have hle := ENNReal.toReal_mono ENNReal.one_ne_top h
    change (p c u.2 univ + p c u.1 univ).toReal ≤ (1:ℝ≥0∞).toReal at hle
    rw [ENNReal.toReal_add (h₂.2 hmid.1) (h₁.2 hfirst.1), ENNReal.toReal_one] at hle
    change w u.2 + w u.1 ≤ 1 at hle
    have hx : (1:ℝ) - q < w u.1 := hfirst.2
    have hy : (q:ℝ) < w u.2 := hmid.2
    linarith
  filter_upwards [ae_all_iff.mpr fun q ↦ measure_eq_zero_iff_ae_notMem.mp (hnull q)]
    with x hx h₁ h₂
  by_contra! hlarge
  change 1 < w x + w (2*x-z) at hlarge
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (show 1-w (2*x-z) < w x by linarith)
  exact hx q ⟨⟨h₁,hq₂⟩,h₂,show 1 - (q:ℝ) < w (2*x-z) by linarith⟩

/-- At a positive-weight support site away from a disagreeing rank, neither
reflection through an essential disagreeing anchor can lie inside a pure band
of the given rank. -/
theorem exclude_reflections {p : RankSection} (hw : p.HasComplementaryWeights)
    (hr : p.HasReflectionInequality) {c : Bool} {v a b x z : ℝ} {S : Set ℝ}
    (hS : MeasurableSet S)
    (hsite : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ S → 0 < y ∧ 0 < p.weight c y)
    (ha : 0 ≤ a) (hpure : ∀ᵐ y ∂volume.restrict (Ioo a b), p c y univ = 1)
    (hdisj : Disjoint (Ioo a b) (realSupport (disagree p c v)))
    (hz : z ∈ realSupport (disagree p c v)) (hx : x ∈ realSupport S)
    (hclean : x ∉ realSupport (disagree p c v)) :
    (x+z)/2 ∉ Ioo a b ∧ 2*x-z ∉ Ioo a b := by
  let B := realSupport (disagree p c v)
  let T := Ioi 0 \ B
  have hclosed : IsClosed B := Measure.isClosed_support
  have hT : MeasurableSet T := (isOpen_Ioi.sdiff hclosed).measurableSet
  have hpin : ∀ᵐ y ∂volume.restrict T, p c y {v}ᶜ = 0 := by
    apply (ae_restrict_iff' hT).mpr
    filter_upwards [(ae_restrict_iff' (measurableSet_disagree p c v)).mp
      (Measure.support_mem_ae (μ := volume.restrict (disagree p c v)))] with y hy hyT
    exact by_contra fun hn ↦ hyT.2 (hy ⟨hyT.1,hn⟩)
  have hrule := reflection_at_disagree_support hw hr hT (fun _ h ↦ h.1) hpin hz
  have hIT : Ioo a b ⊆ T := fun y hy ↦ ⟨ha.trans_lt hy.1, disjoint_left.mp hdisj hy⟩
  have hone : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Ioo a b → p.weight c y = 1 :=
    ((ae_restrict_iff' measurableSet_Ioo).mp hpure).mono fun y hy hI ↦ by
      simp [RankSection.weight, hy hI]
  have avoid (f : ℝ → ℝ) (hf : Continuous f)
      (he : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ S → y ∉ B → f y ∉ Ioo a b) : f x ∉ Ioo a b := by
    intro hfx
    have hO := ((isOpen_Ioo (a := a) (b := b)).preimage hf).sdiff hclosed
    apply Measure.subset_compl_support_of_isOpen hO _ ⟨hfx,hclean⟩ hx
    rw [measure_eq_zero_iff_ae_notMem, ae_restrict_iff' hS]
    exact he.mono fun y hy hys hyo ↦ hy hys hyo.2 hyo.1
  have hhalf : QuasiMeasurePreserving (fun y : ℝ ↦ (y+z)/2) volume volume := by
    have h := ((volume : Measure ℝ).quasiMeasurePreserving_smul (by norm_num : (1/2:ℝ) ≠ 0)).comp
      (measurePreserving_add_right volume z).quasiMeasurePreserving
    exact h.congr (Eventually.of_forall fun y ↦ by change 1/2*(y+z) = (y+z)/2; ring)
  have hdouble : QuasiMeasurePreserving (fun y : ℝ ↦ 2*y-z) volume volume :=
    (measurePreserving_sub_right volume z).quasiMeasurePreserving.comp
      ((volume : Measure ℝ).quasiMeasurePreserving_smul (by norm_num : (2:ℝ) ≠ 0))
  constructor
  · apply avoid (fun y ↦ (y+z)/2) (by fun_prop)
    filter_upwards [hsite, hhalf.ae (hone.and hrule)] with y hy hhalf hyS hyB hmid
    obtain ⟨hypos,hyw⟩ := hy hyS
    have hmirror : 2*((y+z)/2)-z = y := by ring
    have hle := hhalf.2 (hIT hmid) (hmirror.symm ▸ (show y ∈ T from ⟨hypos,hyB⟩))
    rw [hmirror, hhalf.1 hmid] at hle
    linarith
  · apply avoid (fun y ↦ 2*y-z) (by fun_prop)
    filter_upwards [hsite, hrule, hdouble.ae hone] with y hy hle hlast hyS hyB hyI
    obtain ⟨hypos,hyw⟩ := hy hyS
    have h := hle ⟨hypos,hyB⟩ (hIT hyI)
    rw [hlast hyI] at h
    linarith

end
end Submission.Obl.E197__common_rank_intervals_of_ordinary_section
