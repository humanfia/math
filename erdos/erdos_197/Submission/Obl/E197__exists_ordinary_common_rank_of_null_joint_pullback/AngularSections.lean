import Submission.Obl.E197__exists_ordinary_common_rank_of_null_joint_pullback.FibreDescent
import Submission.Obl.E197__half_arc_at_two_varying_ranks.FlowSections
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.RankAtomicity
import Submission.Lib.RealSiteRanks
import Submission.Obl.E197__tied_ranks_at_two_layers_on_a_common_flow_line

namespace Submission.Obl.E197__exists_ordinary_common_rank_of_null_joint_pullback

open Filter MeasureTheory ProbabilityTheory Set
open Submission.Lib.RankedDilation Submission.Lib.RankInheritance
open Submission.Lib.FullRankSections Submission.Lib.RealSiteRanks
open Submission.Lib.SectionRankStability Submission.Lib.ExclusiveFibreRanks
open Submission.Lib.PhaseFibreGeometry
open Submission.Obl.E197__half_arc_at_two_varying_ranks
open scoped ENNReal

private local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

/-- The canonical full-site rank represents the original measured entries. -/
theorem phaseRank_onGraph {m : Model} {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    (hm : m.Full e) (c : Bool) : OnGraph m.law c (phaseRank m c) := by
  obtain ⟨_,_,_,_,hp,_,_,_,_,_,hbase,_,_⟩ := hm.1
  let : IsProbabilityMeasure m.haar := ⟨hp⟩
  let ρ := layerRanks m.law c
  have hd := (phaseColourLaw_fst_ae_iff hbase).mpr
    (ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull he.2 hm c).1
  have hs : MeasurableSet {v : (ℝ × Phase) × ℝ | v.2 = phaseRank m c v.1} :=
    measurableSet_eq_fun measurable_snd ((measurable_phaseRank m c).comp measurable_fst)
  have hg : ∀ᵐ v ∂ρ, v.2 = phaseRank m c v.1 := by
    rw [← ρ.disintegrate ρ.condKernel, Measure.ae_compProd_iff hs]
    filter_upwards [hd] with z hz
    rw [hz]
    simp
  apply (ae_restrict_iff' (measurable_snd.fst (measurableSet_singleton c))).mp
  exact (ae_map_iff (measurable_fst.prodMk measurable_snd.snd).aemeasurable hs).mp hg

/-- Translating a Haar-generic property by a measurable family in the group
preserves it for almost every parameter on almost every starting phase. -/
theorem ae_phase_add_family {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e)
    {T : Type*} [MeasurableSpace T] (ν : Measure T) [SFinite ν]
    {f : T → Phase} (hf : Measurable f) (him : ∀ t, f t ∈ m.group) {Q : Phase → Prop}
    (hQ : ∀ᵐ p ∂m.haar, Q p) : ∀ᵐ p ∂m.haar, ∀ᵐ t ∂ν, Q (p + f t) := by
  obtain ⟨_,_,_,_,hp,_,hinv,_⟩ := hm
  let : IsProbabilityMeasure m.haar := ⟨hp⟩
  have h : MeasurePreserving (fun v : T × Phase ↦ (v.1, v.2 + f v.1))
      (ν.prod m.haar) (ν.prod m.haar) :=
    (MeasurePreserving.id ν).skew_product (g := fun t p ↦ p + f t)
      (measurable_snd.add (hf.comp measurable_fst))
      (.of_forall fun t ↦ by simpa only [add_comm] using hinv (f t) (him t))
  exact Measure.ae_ae_of_ae_prod
    ((Measure.quasiMeasurePreserving_snd.comp (h.comp Measure.measurePreserving_swap).quasiMeasurePreserving).ae hQ)

/-- On one real layer, strict-intermediate avoidance makes the angular rank
countably valued on the supported times of each colour. -/
theorem angular_layer_ranks_countable {m : Model} {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    (hm : m.Full e) (u : ℝ →+ Phase) (hu : Continuous u) (him : ∀ t, u t ∈ m.group) :
    ∀ᵐ p ∂m.haar, ∀ᵐ x ∂expMeasure 1, ∀ c : Bool, ∃ D : Set ℝ, D.Countable ∧
      ∀ᵐ t ∂(volume : Measure ℝ), 0 < weight m.law m.haar c (x,p+u t) →
        phaseRank m c (x,p+u t) ∈ D := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hflow := ae_all_iff.mpr fun c : Bool ↦ ae_isExtremalOrConstant_on_flow_of_isFull he.2 hm c u hu him
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hflow)] with p hp
  filter_upwards [hp] with x hx c
  let q (t : ℝ) := (x,p+u t)
  let r := phaseRank m c ∘ q
  let S := {t | 0 < weight m.law m.haar c (q t)}
  have hq : Measurable q := measurable_const.prodMk (hu.measurable.const_add p)
  have hr : Measurable r := (measurable_phaseRank m c).comp hq
  have hS : MeasurableSet S := measurableSet_lt measurable_const ((measurable_phaseWeight m c).comp hq)
  let D := {v : ℝ | 0 < (volume : Measure ℝ) {t | r t = v}}
  refine ⟨D, Measure.countable_meas_level_set_pos hr, ?_⟩
  have hat := ae_measure_rank_eq_pos_of_ae_rank_reflection hS hr (by
    filter_upwards [hx c] with z hz h₁ h₂ h₃
    rcases hz h₁ h₂ h₃ with h | h | h
    · rw [show r z.1 = r z.2 from h.1]
      exact left_notMem_uIoo
    · exact fun h' ↦ (not_lt_of_ge (le_min h.1.le h.2.le)) h'.1
    · exact fun h' ↦ (not_lt_of_ge (max_le h.1.le h.2.le)) h'.2)
  filter_upwards [(ae_restrict_iff' hS).mp hat] with t ht h
  exact (ht h).trans_le (measure_mono fun _ hv ↦ hv.2)

private theorem measurableSet_sites (m : Model) (c : Bool) (p : Phase) :
    MeasurableSet (sites m.law m.haar c p) := by
  change MeasurableSet (Ioi (0 : ℝ) ∩ {x : ℝ | 0 < weight m.law m.haar c (x,p)})
  exact measurableSet_Ioi.inter (measurableSet_lt measurable_const
    ((measurable_phaseWeight m c).comp (measurable_id.prodMk measurable_const)))

private theorem exp_ac_positive : expMeasure 1 ≪ (volume : Measure ℝ).restrict (Ioi 0) := by
  rw [Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.expMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

private theorem overlap_of_weight_sum {m : Model} {p q : Phase} {c : Bool}
    (hp : ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → weight m.law m.haar c (x,p) ≤ 1)
    (hq : ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → weight m.law m.haar c (x,q) ≤ 1)
    (hsum : 0 < (expMeasure 1) {x | 1 < weight m.law m.haar c (x,q) +
      weight m.law m.haar c (2*x,p)}) :
    0 < volume (overlap (sites m.law m.haar c p) (sites m.law m.haar c q) 0) := by
  by_contra! hz
  apply hsum.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  apply exp_ac_positive.ae_le
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  have hdouble : QuasiMeasurePreserving (fun x : ℝ ↦ 2*x) volume volume :=
    (volume : Measure ℝ).quasiMeasurePreserving_smul (by norm_num : (2 : ℝ) ≠ 0)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp hz), hdouble.ae hp, hq]
    with x hn h₁ h₂ hx hbad
  have hx' : 0 < x := hx
  have h₂x : 0 < 2*x := by positivity
  have hbad' : 1 < weight m.law m.haar c (x,q) + weight m.law m.haar c (2*x,p) := hbad
  apply hn
  change (0 < x ∧ 0 < weight m.law m.haar c (x,q)) ∧
    0 < 2*x-0 ∧ 0 < weight m.law m.haar c (2*x-0,p)
  simp only [sub_zero]
  exact ⟨⟨hx', by linarith [h₁ h₂x]⟩, h₂x, by linarith [h₂ hx']⟩

/-- The pointwise correspondence between the coloured real section and a
stable global rank, uniform in the rank and the initial band. -/
private structure SectionInfo (m : Model) (p : Phase) : Prop where
  bounded (c : Bool) : ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → weight m.law m.haar c (x,p) ≤ 1
  stableRank (c : Bool) : p ∈ stable m.law m.haar c univ →
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ sites m.law m.haar c p →
      phaseRank m c (x,p) = bandRankField m.law c univ p
  promote (c : Bool) (b : ℚ) : 0 < b → ∀ r : ℝ,
    (∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioo 0 (b:ℝ)), x ∈ sites m.law m.haar c p → phaseRank m c (x,p) = r) →
    p ∈ stable m.law m.haar c univ ∧ (p ∉ absent m.law m.haar c univ → bandRankField m.law c univ p = r)
  visible (c : Bool) : p ∉ absent m.law m.haar c univ → volume (sites m.law m.haar c p) ≠ 0

private theorem ae_sectionInfo {m : Model} {e : Bool → ℕ → ℕ} (he : AvoidingPartition e) (hm : m.Full e)
    (ho : ∀ b : ℚ, 0 < b → Inherits m.law m.law m.haar (Ioo 0 (b : ℝ))) :
    ∀ᵐ p ∂m.haar, SectionInfo m p := by
  obtain ⟨_,_,_,_,hp,_,_,_,_,_,hbase,_,_⟩ := hm.1
  let : IsProbabilityMeasure m.haar := ⟨hp⟩
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hbound := ae_all_iff.mpr fun c : Bool ↦ ae_phaseWeight_le_one hbase c
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hbound),
    ae_all_iff.mpr fun c : Bool ↦ ae_stable_site_rank hbase (measurable_phaseRank m c) (phaseRank_onGraph he hm c) MeasurableSet.univ,
    ae_all_iff.mpr fun c : Bool ↦ ae_promote_site_rank hbase ho (measurable_phaseRank m c) (phaseRank_onGraph he hm c),
    ae_all_iff.mpr fun c : Bool ↦ ae_sites_characterize_band hbase (measurable_phaseRank m c) (phaseRank_onGraph he hm c) MeasurableSet.univ]
    with p hb hs hpr hv
  refine ⟨fun c ↦ ?_,fun c hc ↦ ((hs c).1 hc).mono fun x hx ↦ hx (mem_univ _), hpr, fun c hc ↦ ?_⟩
  · change ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioi (0 : ℝ) → weight m.law m.haar c (x,p) ≤ 1
    exact (ae_restrict_iff' measurableSet_Ioi).mp
      (Submission.Lib.DyadicSections.positiveVolume_ac_exp.ae_le (hb.mono fun _ h ↦ h c))
  · simpa only [univ_inter] using mt (hv c).1.mpr hc

/-- On phases with exactly one stable colour, its colour and rank are the
ones chosen by the measurable fields. -/
private theorem colour_unique {m : Model} {p : Phase} {c : Bool}
    (hj : p ∉ stable m.law m.haar false univ ∩ stable m.law m.haar true univ)
    (hc : p ∈ stable m.law m.haar c univ) :
    selectedColour m p = c ∧ p ∉ stable m.law m.haar (!c) univ := by
  cases c with
  | false => exact ⟨by simp [selectedColour, hc], fun h ↦ hj ⟨hc,h⟩⟩
  | true =>
    have hn : p ∉ stable m.law m.haar false univ := fun h ↦ hj ⟨h,hc⟩
    exact ⟨by simp [selectedColour, hn], hn⟩

open Submission.Lib.LinkedPhaseSections

private structure ExclusiveInfo (m : Model) (p : Phase) : Prop where
  commonRank : p ∈ common m.law m.haar (selectedColour m p) univ
  complementary : p ∉ stable m.law m.haar (!(selectedColour m p)) univ

private theorem ae_exclusive_info {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Full e)
    (ho : ∀ b : ℚ, 0 < b → Inherits m.law m.law m.haar (Ioo 0 (b : ℝ)))
    {G : Set Phase} (hG : ∀ᵐ p ∂m.haar, p ∈ G) (hlink : ∀ v ∈ G, ∀ w ∈ G, LinkedAtOrigin m v w)
    {A : Set Phase} (hz : m.haar (project m.ordinaryCoordinate ⁻¹' A ∩
      (stable m.law m.haar false univ ∩ stable m.law m.haar true univ)) = 0) :
    ∀ᵐ p ∂m.haar, project m.ordinaryCoordinate p ∈ A → ExclusiveInfo m p := by
  obtain ⟨T,_,hT,hcol,_⟩ := exclusive_section_weight_overlap hm ho hG hlink
  filter_upwards [hT, measure_eq_zero_iff_ae_notMem.mp hz, ae_common_and_present_on_exclusive hm ho hG hlink] with p hp hJ hc hA
  obtain ⟨c, hstable⟩ := hcol p hp
  have h := colour_unique (fun hj ↦ hJ ⟨hA,hj⟩) hstable
  exact ⟨by rw [h.1]; exact (hc c h.2).1, by rw [h.1]; exact h.2⟩

/-- At three fixed phases, adjacent equal real ranks reflect at supported
real sites. -/
def RealTieRule (m : Model) (c : Bool) (p q k : Phase) : Prop :=
  ∀ᵐ z ∂(volume : Measure ℝ).prod volume, z.1 ∈ sites m.law m.haar c p →
    z.2 ∈ sites m.law m.haar c q → 2*z.2-z.1 ∈ sites m.law m.haar c k →
    phaseRank m c (z.1,p) = phaseRank m c (z.2,q) →
    phaseRank m c (2*z.2-z.1,k) = phaseRank m c (z.1,p)

private theorem selected_rank_reflects {m : Model} {p q k : Phase}
    (hp : SectionInfo m p) (hq : SectionInfo m q) (hk : SectionInfo m k)
    (ep : ExclusiveInfo m p) (eq : ExclusiveInfo m q) (ek : ExclusiveInfo m k)
    (hover : ∀ c : Bool, p ∉ stable m.law m.haar (!c) univ → q ∉ stable m.law m.haar (!c) univ →
      0 < (expMeasure 1) {x | 1 < weight m.law m.haar c (x,q) + weight m.law m.haar c (2*x,p)})
    (hties : ∀ c, RealTieRule m c p q k)
    (heq : (selectedColour m p,selectedRank m p) = (selectedColour m q,selectedRank m q)) :
    (selectedColour m k,selectedRank m k) = (selectedColour m p,selectedRank m p) := by
  let c := selectedColour m p
  let r := selectedRank m p
  have hqc : selectedColour m q = c := (congrArg Prod.fst heq).symm
  have hqr : selectedRank m q = r := (congrArg Prod.snd heq).symm
  have gp := hp.stableRank c (Or.inr ep.commonRank)
  have gq := hq.stableRank c (Or.inr (hqc ▸ eq.commonRank))
  have hbandq : bandRankField m.law c univ q = r := by simpa only [selectedRank, hqc] using hqr
  let bad := {x ∈ sites m.law m.haar c k | phaseRank m c (x,k) ≠ r}
  have hbad : MeasurableSet bad := (measurableSet_sites m c k).inter
    (measurableSet_eq_fun ((measurable_phaseRank m c).comp (measurable_id.prodMk measurable_const)) measurable_const).compl
  have hweight := hover c ep.complementary (by simpa only [hqc] using eq.complementary)
  obtain ⟨b,hb,hbnd⟩ := exists_initial_band_of_doubled_overlap (measurableSet_sites m c p)
    (measurableSet_sites m c q) hbad (overlap_of_weight_sum (hp.bounded c) (hq.bounded c) hweight) (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae gp,
        Measure.quasiMeasurePreserving_snd.ae gq, hties c] with z h₁ h₂ ht hz₁ hz₂ hbad'
      have hp' : phaseRank m c (z.1,p) = r := h₁ hz₁
      have hq' : phaseRank m c (z.2,q) = r := (h₂ hz₂).trans hbandq
      exact hbad'.2 ((ht hz₁ hz₂ hbad'.1 (hp'.trans hq'.symm)).trans hp'))
  have hresult := hk.promote c b hb r (hbnd.mono fun x hx hs ↦ not_ne_iff.mp fun hn ↦ hx ⟨hs,hn⟩)
  have hkc : selectedColour m k = c := by
    by_contra hne
    exact ek.complementary ((Bool.eq_not_iff.mpr (Ne.symm hne)) ▸ hresult.1)
  apply Prod.ext hkc
  change bandRankField m.law (selectedColour m k) univ k = r
  rw [hkc]
  exact hresult.2 (hkc ▸ ek.commonRank.1.ne')

/-- Positive real visibility turns countably many ranks per layer into
countably many possible stable colour and rank pairs on an entire angular line. -/
private theorem countable_exclusive_line {m : Model} {q : ℝ → Phase} (hq : Measurable q)
    (hinfo : ∀ᵐ t ∂(volume : Measure ℝ), SectionInfo m (q t) ∧ ExclusiveInfo m (q t))
    (hlevels : ∀ᵐ x ∂expMeasure 1, ∀ c : Bool, ∃ D : Set ℝ, D.Countable ∧
      ∀ᵐ t ∂(volume : Measure ℝ), 0 < weight m.law m.haar c (x,q t) → phaseRank m c (x,q t) ∈ D) :
    ∃ D : Set (Bool × ℝ), D.Countable ∧
      ∀ᵐ t ∂(volume : Measure ℝ), (selectedColour m (q t),selectedRank m (q t)) ∈ D := by
  classical
  let f (t : ℝ) := (selectedColour m (q t),selectedRank m (q t))
  have hf : Measurable f := ((measurable_selectedColour m).comp hq).prodMk ((measurable_selectedRank m).comp hq)
  let S (c : Bool) := {v : ℝ × ℝ | selectedColour m (q v.2) = c ∧ v.1 ∈ sites m.law m.haar c (q v.2)}
  have hS (c : Bool) : MeasurableSet (S c) := by
    change MeasurableSet ({v : ℝ × ℝ | selectedColour m (q v.2) = c} ∩
      ({v | 0 < v.1} ∩ {v | 0 < weight m.law m.haar c (v.1, q v.2)}))
    exact (measurableSet_eq_fun ((measurable_selectedColour m).comp (hq.comp measurable_snd)) measurable_const).inter
      ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const
        ((measurable_phaseWeight m c).comp (measurable_fst.prodMk (hq.comp measurable_snd)))))
  apply countable_rank_of_positive_sections (μ := (volume : Measure ℝ)) hf (MeasurableSet.iUnion hS)
  · filter_upwards [hinfo] with t ht
    let c := selectedColour m (q t)
    have hpos := (ht.1.visible c ht.2.commonRank.1.ne')
    apply (pos_iff_ne_zero.mpr hpos).trans_le
    exact measure_mono fun x hx ↦ mem_iUnion.mpr ⟨c,rfl,hx⟩
  have hmatch (c : Bool) : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ t ∂(volume : Measure ℝ),
      (x,t) ∈ S c → phaseRank m c (x,q t) = selectedRank m (q t) := by
    apply (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (p := fun x t ↦ (x,t) ∈ S c → phaseRank m c (x,q t) = selectedRank m (q t))
      ((hS c).imp (measurableSet_eq_fun ((measurable_phaseRank m c).comp
        (measurable_fst.prodMk (hq.comp measurable_snd))) ((measurable_selectedRank m).comp (hq.comp measurable_snd))))).mpr
    filter_upwards [hinfo] with t ht
    by_cases hc : selectedColour m (q t) = c
    · have hh := ht.1.stableRank c (Or.inr (hc ▸ ht.2.commonRank))
      exact hh.mono fun x hx hs ↦ by simpa only [selectedRank,hc] using hx hs.2
    · exact .of_forall fun _ hs ↦ (hc hs.1).elim
  have hreal := (ae_restrict_iff' measurableSet_Ioi).mp (Submission.Lib.DyadicSections.positiveVolume_ac_exp.ae_le hlevels)
  filter_upwards [hreal, ae_all_iff.mpr hmatch] with x hx hr
  by_cases hpos : 0 < x
  · choose D hD hcov using hx hpos
    refine ⟨univ ×ˢ (⋃ c, D c), countable_univ.prod (countable_iUnion hD), ?_⟩
    filter_upwards [ae_all_iff.mpr hcov, ae_all_iff.mpr hr] with t ht he hmem
    obtain ⟨c,hc⟩ := mem_iUnion.mp hmem
    refine ⟨mem_univ _, mem_iUnion.mpr ⟨c, ?_⟩⟩
    change selectedRank m (q t) ∈ D c
    rw [← he c hc]
    exact ht c hc.2.2
  · exact ⟨∅, countable_empty, .of_forall fun t ht ↦ by
      obtain ⟨c,hc⟩ := mem_iUnion.mp ht
      exact (hpos hc.2.1).elim⟩

private theorem qmp_reflected_real : QuasiMeasurePreserving (fun t : ℝ × ℝ ↦ 2*t.2-t.1)
    ((volume : Measure ℝ).prod volume) volume := by
  simpa only [Function.comp_def, progressionReflection, two_mul] using
    (Measure.quasiMeasurePreserving_snd.comp (measurePreserving_prod_progressionReflection (volume : Measure ℝ)).quasiMeasurePreserving)

theorem common_residues_of_real_ties {m : Model} {e : Bool → ℕ → ℕ} (he : AvoidingPartition e) (hm : m.Full e)
    (ho : ∀ b : ℚ, 0 < b → Inherits m.law m.law m.haar (Ioo 0 (b : ℝ)))
    {G : Set Phase} (hG : ∀ᵐ p ∂m.haar, p ∈ G) (hlink : ∀ v ∈ G, ∀ w ∈ G, LinkedAtOrigin m v w)
    {u : ℝ →+ ordinaryKernel m} (hu : Continuous u) (hd : DenseRange u)
    {A : Set Phase} (hA : MeasurableSet A) (hpos : 0 < m.ordinaryHaar A)
    (hz : m.haar (project m.ordinaryCoordinate ⁻¹' A ∩
      (stable m.law m.haar false univ ∩ stable m.law m.haar true univ)) = 0)
    (hties : ∀ᵐ p ∂m.haar, ∀ᵐ z ∂(volume : Measure ℝ).prod volume, ∀ c,
      RealTieRule m c (p+(u z.1 : Phase)) (p+(u z.2 : Phase)) (p+(u (2*z.2-z.1) : Phase))) :
    ∃ c, 0 < m.ordinaryHaar (A ∩ common (projectLaw m.ordinaryCoordinate m.law) m.ordinaryHaar c univ) := by
  apply common_residues_of_constant_exclusive_lines hm ho hG hlink hu hd hA hpos hz
  let f := (ordinaryKernel m).subtype.comp u
  have hf : Continuous f := continuous_subtype_val.comp hu
  have him (t : ℝ) : f t ∈ m.group := (u t).2.1
  have hπ (p : Phase) (t : ℝ) : project m.ordinaryCoordinate (p + f t) = project m.ordinaryCoordinate p := by
    change ordinaryProjection m (p+f t) = ordinaryProjection m p
    rw [map_add, show ordinaryProjection m (f t) = 0 from (u t).2.2, add_zero]
  obtain ⟨T,_,hT,_,hover⟩ := exclusive_section_weight_overlap hm ho hG hlink
  have hpoint := hT.and ((ae_sectionInfo he hm ho).and (ae_exclusive_info hm ho hG hlink hz))
  filter_upwards [ae_phase_add_family hm.1 volume hf.measurable him hpoint,
    angular_layer_ranks_countable he hm f hf him, hties] with p hp hlevel htie hpA
  let q (t : ℝ) := p+f t
  have hq : Measurable q := hf.measurable.const_add p
  have hgood : ∀ᵐ t ∂(volume : Measure ℝ), q t ∈ T ∧ SectionInfo m (q t) ∧ ExclusiveInfo m (q t) :=
    hp.mono fun t ht ↦ ⟨ht.1,ht.2.1,ht.2.2 ((hπ p t).symm ▸ hpA)⟩
  obtain ⟨D,hD,hval⟩ := countable_exclusive_line hq (hgood.mono fun _ h ↦ h.2) hlevel
  let label (t : ℝ) := (selectedColour m (q t), selectedRank m (q t))
  have hlabel : Measurable label := ((measurable_selectedColour m).comp hq).prodMk ((measurable_selectedRank m).comp hq)
  obtain ⟨a,_,ha⟩ := ae_constant_of_countable_reflected_levels hlabel hD hval (by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgood, Measure.quasiMeasurePreserving_snd.ae hgood,
      qmp_reflected_real.ae hgood, htie] with z hv hw hk ht heq
    exact selected_rank_reflects hv.2.1 hw.2.1 hk.2.1 hv.2.2 hw.2.2 hk.2.2
      (fun c h₁ h₂ ↦ hover _ hw.1 _ hv.1 c c h₂ h₁ 2 (by norm_num)) ht heq)
  refine ⟨a.1,a.2,ha.mono fun t ht ↦ ?_⟩
  simpa only [label,q,f,AddMonoidHom.comp_apply,AddSubgroup.subtype_apply,add_comm p]
    using And.intro (congrArg Prod.fst ht) (congrArg Prod.snd ht)

open Submission.Lib.LayerTileRanks

/-- The supported kernel test on a line gives the canonical rank comparison
with angular times fixed and a generic pair of independent real sites. -/
theorem real_ties_of_tiesOnLine {m : Model} {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    (hm : m.Full e) (f : ℝ →+ Phase) (hf : Continuous f) (him : ∀ t, f t ∈ m.group)
    (ht : ∀ᵐ p ∂m.haar, TiesOnLine m f p) :
    ∀ᵐ p ∂m.haar, ∀ᵐ z ∂(volume : Measure ℝ).prod volume, ∀ c,
      RealTieRule m c (p+f z.1) (p+f z.2) (p+f (2*z.2-z.1)) := by
  classical
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let good (v : ℝ × Phase) := ∀ c : Bool, v.1 ∈ sites m.law m.haar c v.2 →
    HasRank m c v (phaseRank m c v)
  have hall : ∀ᵐ v ∂(volume : Measure ℝ).prod m.haar, good v := by
    have hpos := (ae_expMeasure_prod_iff m.haar one_pos).mp (ae_all_iff.mpr fun c : Bool ↦
      (ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull he.2 hm c).1)
    rw [Measure.restrict_prod_eq_prod_univ, ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)] at hpos
    filter_upwards [hpos] with v hv c hc
    exact ⟨hc.2, hv ⟨hc.1,mem_univ _⟩ c hc.2⟩
  obtain ⟨N,hsub,hN,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  have hU : ∀ᵐ v ∂(volume : Measure ℝ).prod m.haar, v ∉ N := measure_eq_zero_iff_ae_notMem.mp hzero
  have hU' := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hU)
  filter_upwards [ht, ae_phase_add_family hm.1 volume hf.measurable him hU'] with p hp hpath
  let q (t : ℝ) := p+f t
  have hq : Measurable q := hf.measurable.const_add p
  have hgood : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ t ∂(volume : Measure ℝ), good (x,q t) := by
    have hswap := (Measure.ae_ae_comm (p := fun t x : ℝ ↦ (x,q t) ∉ N)
      (hN.compl.preimage (measurable_snd.prodMk (hq.comp measurable_fst)))).mp hpath
    exact hswap.mono fun x hx ↦ hx.mono fun t h ↦ not_not.mp (fun hbad ↦ h (hsub hbad))
  apply ae_all_iff.mpr
  intro c
  let z₁ (v : (ℝ × ℝ) × (ℝ × ℝ)) := (v.1.1,q v.2.1)
  let z₂ (v : (ℝ × ℝ) × (ℝ × ℝ)) := (v.1.2,q v.2.2)
  let z₃ (v : (ℝ × ℝ) × (ℝ × ℝ)) := (2*v.1.2-v.1.1,q (2*v.2.2-v.2.1))
  have hz₁ : Measurable z₁ := measurable_fst.fst.prodMk (hq.comp measurable_snd.fst)
  have hz₂ : Measurable z₂ := measurable_fst.snd.prodMk (hq.comp measurable_snd.snd)
  have hz₃ : Measurable z₃ := (by fun_prop : Measurable (fun v : (ℝ × ℝ) × (ℝ × ℝ) ↦ 2*v.1.2-v.1.1)).prodMk
    (hq.comp (by fun_prop : Measurable (fun v : (ℝ × ℝ) × (ℝ × ℝ) ↦ 2*v.2.2-v.2.1)))
  let S := {v : ℝ × Phase | 0 < v.1} ∩ {v | 0 < weight m.law m.haar c v}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const (measurable_phaseWeight m c))
  let R := phaseRank m c
  have hR := measurable_phaseRank m c
  let Q (v : (ℝ × ℝ) × (ℝ × ℝ)) := z₁ v ∈ S → z₂ v ∈ S → z₃ v ∈ S →
    R (z₁ v) = R (z₂ v) → R (z₃ v) = R (z₁ v)
  have hQ : MeasurableSet {v | Q v} := (hS.preimage hz₁).imp ((hS.preimage hz₂).imp
    ((hS.preimage hz₃).imp ((measurableSet_eq_fun (hR.comp hz₁) (hR.comp hz₂)).imp
      (measurableSet_eq_fun (hR.comp hz₃) (hR.comp hz₁)))))
  apply (Measure.ae_ae_comm (p := fun z t ↦ Q (z,t)) hQ).mp
  filter_upwards [hp c, Measure.quasiMeasurePreserving_fst.ae hgood, Measure.quasiMeasurePreserving_snd.ae hgood,
    qmp_reflected_real.ae hgood] with z hz h₁ h₂ h₃
  by_cases hpos : 0 < z.1 ∧ 0 < z.2 ∧ 0 < 2*z.2-z.1
  · filter_upwards [hz hpos.1 hpos.2.1 hpos.2.2, Measure.quasiMeasurePreserving_fst.ae h₁,
      Measure.quasiMeasurePreserving_snd.ae h₂, qmp_reflected_real.ae h₃] with t ht hg₁ hg₂ hg₃ hs₁ hs₂ hs₃ hEq
    exact ht _ _ (hg₁ c hs₁) (hEq.symm ▸ hg₂ c hs₂) (hg₃ c hs₃)
  · exact .of_forall fun _ hs₁ hs₂ hs₃ _ ↦ (hpos ⟨hs₁.1,hs₂.1,hs₃.1⟩).elim

/-- Above any positive residue set carrying no jointly stable phases, one
colour is common on a positive set of ordinary residues. -/
theorem ordinary_common_rank_of_null_joint {m : Model} {e : Bool → ℕ → ℕ}
    (he : AvoidingPartition e) (hm : m.Full e)
    (ho : ∀ b : ℚ, 0 < b → Inherits m.law m.law m.haar (Ioo 0 (b : ℝ)))
    (G : Set Phase) (hG : ∀ᵐ p ∂m.haar, p ∈ G) (hlink : ∀ v ∈ G, ∀ w ∈ G, LinkedAtOrigin m v w)
    (A : Set Phase) (hA : MeasurableSet A) (hpos : 0 < m.ordinaryHaar A)
    (hz : m.haar (project m.ordinaryCoordinate ⁻¹' A ∩
      (stable m.law m.haar false univ ∩ stable m.law m.haar true univ)) = 0) :
    ∃ c, 0 < m.ordinaryHaar (A ∩ common (projectLaw m.ordinaryCoordinate m.law) m.ordinaryHaar c univ) := by
  obtain ⟨u,hu,hd⟩ := exists_dense_flow hm.1
  let f := (ordinaryKernel m).subtype.comp u
  have hf : Continuous f := continuous_subtype_val.comp hu
  have him (t : ℝ) : f t ∈ m.group := (u t).2.1
  exact common_residues_of_real_ties he hm ho hG hlink hu hd hA hpos hz
    (real_ties_of_tiesOnLine he hm f hf him (Submission.E197.tied_ranks_at_two_layers_on_a_common_flow_line e m he hm f hf him))

end Submission.Obl.E197__exists_ordinary_common_rank_of_null_joint_pullback
