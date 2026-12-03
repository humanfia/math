-- Adapted from: here:o009
import Submission.Lib.LinkedPhaseSections
import Submission.Lib.RankInheritance

namespace Submission.Lib.ExclusiveFibreRanks

open Filter MeasureTheory ProbabilityTheory Set
open Submission.Lib.RankedDilation Submission.Lib.LinkedPhaseSections Submission.Lib.RankInheritance
open scoped ENNReal

private local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

/-- The two section weights are complementary almost everywhere. Adapted to
RankedDilation from the supplied Erdos197 ConditionalRanks module. -/
theorem ae_weights_add {P : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hbase : Measure.map Prod.fst (P : Measure Entry) = (expMeasure 1).prod H) :
    ∀ᵐ p ∂H, ∀ᵐ x ∂expMeasure 1, weight P H false (x,p) + weight P H true (x,p) = 1 := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let base := (expMeasure 1).prod H
  let μ (c : Bool) := Measure.map Prod.fst (layerRanks P c)
  have hm (c : Bool) : μ c = Measure.map Prod.fst ((P : Measure Entry).restrict {u | u.2.1 = c}) := by
    dsimp only [μ]
    delta layerRanks
    rw [Measure.map_map measurable_fst (by fun_prop)]
    rfl
  have hs : μ false + μ true = base := by
    rw [hm, hm, ← Measure.map_add _ _ measurable_fst, ← Measure.restrict_union]
    · simpa only [show {u : Entry | u.2.1 = false} ∪ {u : Entry | u.2.1 = true} = univ by
        ext u; simp, Measure.restrict_univ] using hbase
    · exact disjoint_left.mpr fun _ hf ht ↦ Bool.false_ne_true (hf.symm.trans ht)
    · exact measurable_snd.fst (measurableSet_singleton true)
  have hadd := Measure.rnDeriv_add' (μ false) (μ true) base
  rw [hs] at hadd
  suffices h : ∀ᵐ z ∂base, weight P H false z + weight P H true z = 1 from
    Measure.ae_ae_of_ae_prod (p := fun z : Phase × ℝ ↦ weight P H false z.swap + weight P H true z.swap = 1)
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  filter_upwards [hadd, Measure.rnDeriv_self base] with u hu hs
  have hone : (μ false).rnDeriv base u + (μ true).rnDeriv base u = 1 := hu.symm.trans hs
  have hfin := ENNReal.add_ne_top.mp (hone.trans_ne ENNReal.one_ne_top)
  change ((μ false).rnDeriv base u).toReal + ((μ true).rnDeriv base u).toReal = 1
  rw [← ENNReal.toReal_add hfin.1 hfin.2, hone, ENNReal.toReal_one]

/-- On one common conull set, every phase has a stable colour and every pair of
phases with unstable complementary colours has positive overlap above total weight one. -/
theorem exclusive_section_weight_overlap {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e)
    (horigin : ∀ b : ℚ, 0 < b → Inherits m.law m.law m.haar (Ioo 0 (b : ℝ)))
    {G : Set Phase} (hG : ∀ᵐ p ∂m.haar, p ∈ G)
    (hlink : ∀ v ∈ G, ∀ w ∈ G, LinkedAtOrigin m v w) :
    ∃ T ⊆ G, (∀ᵐ p ∂m.haar, p ∈ T) ∧
      (∀ p ∈ T, ∃ c, p ∈ stable m.law m.haar c univ) ∧
      (∀ v ∈ T, ∀ w ∈ T, ∀ c d : Bool, v ∉ stable m.law m.haar (!c) univ →
        w ∉ stable m.law m.haar (!d) univ → ∀ t : ℝ, 0 < t →
        0 < (expMeasure 1) {x | 1 < weight m.law m.haar c (x,v) + weight m.law m.haar d (t*x,w)}) := by
  obtain ⟨_, _, _, _, hprob, _, _, _, _, _, hbase, _, _⟩ := hm.1
  let : IsProbabilityMeasure m.haar := ⟨hprob⟩
  let lifts (p : Phase) := ∀ (b : ℚ), 0 < b → ∀ c : Bool,
    p ∈ stable m.law m.haar c (Ioo 0 (b : ℝ)) → p ∈ stable m.law m.haar c univ
  have hg : ∀ᵐ p ∂m.haar, lifts p := by
    refine ae_all_iff.mpr fun b ↦ ?_
    by_cases hb : 0 < b
    · filter_upwards [ae_all_iff.mpr fun c ↦ horigin b hb c] with p hp _ c
      exact (hp c).2
    · exact .of_forall fun _ h ↦ (hb h).elim
  let T := {p ∈ G | lifts p ∧ ∀ᵐ x ∂expMeasure 1,
    weight m.law m.haar false (x,p) + weight m.law m.haar true (x,p) = 1}
  refine ⟨T, fun _ h ↦ h.1, hG.and (hg.and (ae_weights_add hbase)), ?_, ?_⟩
  · intro p hp
    obtain ⟨b, hb, h₁ | h₂⟩ := hlink p hp.1 p hp.1 false true 1 one_pos
      (hp.2.2.mono fun x h ↦ by simpa using h.le)
    · exact ⟨_, hp.2.1 b hb _ h₁⟩
    · exact ⟨_, hp.2.1 b hb _ h₂⟩
  · intro v hv w hw c d hc hd t ht
    apply pos_iff_ne_zero.mpr
    intro hzero
    have hle : ∀ᵐ x ∂expMeasure 1,
        weight m.law m.haar c (x,v) + weight m.law m.haar d (t*x,w) ≤ 1 :=
      (measure_eq_zero_iff_ae_notMem.mp hzero).mono fun _ h ↦ le_of_not_gt h
    obtain ⟨b, hb, hvb | hwb⟩ := hlink v hv.1 w hw.1 c d t ht hle
    · exact hc (hv.2.1 b hb _ hvb)
    · exact hd (hw.2.1 b hb _ hwb)

/-- Where a colour is absent on the whole axis, its layer weight is zero
at almost every real site. -/
theorem ae_weight_zero_on_absent {P : Law} {H : Measure Phase} [IsFiniteMeasure H] (c : Bool)
    (hbase : Measure.map Prod.fst (P : Measure Entry) = (expMeasure 1).prod H) :
    ∀ᵐ p ∂H, p ∈ absent P H c univ → ∀ᵐ x ∂expMeasure 1, weight P H c (x,p) = 0 := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let A := absent P H c univ
  let ρ := Measure.map Prod.fst (layerRanks P c)
  let base := (expMeasure 1).prod H
  have hab := (absent_on_iff (c := c) (I := univ) (S := A) measurableSet_absent MeasurableSet.univ
    (phase_marginal_of_base hbase)).mp (Eventually.of_forall fun _ h ↦ h)
  have hm : MeasurableSet {z : ℝ × Phase | z.2 ∉ A} := measurable_snd measurableSet_absent.compl
  have hρ : ∀ᵐ z ∂ρ, z.2 ∉ A := by
    change ∀ᵐ z ∂Measure.map Prod.fst (layerRanks P c), z.2 ∉ A
    rw [layerRanks, Measure.map_map measurable_fst (measurable_fst.prodMk measurable_snd.snd)]
    apply (ae_map_iff (measurable_fst.comp (measurable_fst.prodMk measurable_snd.snd)).aemeasurable hm).mpr
    apply (ae_restrict_iff' (measurable_snd.fst (measurableSet_singleton c))).mpr
    exact hab.mono fun u h hc ↦ h ⟨mem_univ _, hc⟩
  have hz : ∀ᵐ z ∂base, z.2 ∈ A → weight P H c z = 0 := by
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae base hρ] with z h hz
    have he : ρ.rnDeriv base z = 0 := not_ne_iff.mp fun hn ↦ h hn hz
    simpa only [weight, ρ, base, ENNReal.toReal_zero] using congrArg ENNReal.toReal he
  have hback := Measure.ae_ae_of_ae_prod (p := fun z : Phase × ℝ ↦ z.1 ∈ A → weight P H c z.swap = 0)
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hz)
  exact hback.mono fun _ hp hmem ↦ hp.mono fun _ h ↦ h hmem

/-- On an exclusive phase the stable colour is present and both colours have
positive support in every rational initial band. -/
theorem ae_common_and_present_on_exclusive {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e)
    (horigin : ∀ b : ℚ, 0 < b → Inherits m.law m.law m.haar (Ioo 0 (b : ℝ)))
    {G : Set Phase} (hG : ∀ᵐ p ∂m.haar, p ∈ G)
    (hlink : ∀ v ∈ G, ∀ w ∈ G, LinkedAtOrigin m v w) :
    ∀ᵐ p ∂m.haar, ∀ c : Bool, p ∉ stable m.law m.haar (!c) univ →
      p ∈ common m.law m.haar c univ ∧ ∀ b : ℚ, 0 < b →
        p ∉ absent m.law m.haar c (Ioo 0 (b : ℝ)) ∧ p ∉ absent m.law m.haar (!c) (Ioo 0 (b : ℝ)) := by
  obtain ⟨_, _, _, _, hprob, _, _, _, _, _, hbase, _, _⟩ := hm.1
  let : IsProbabilityMeasure m.haar := ⟨hprob⟩
  obtain ⟨T, _, hT, hstable, hover⟩ := exclusive_section_weight_overlap hm horigin hG hlink
  have hb : ∀ᵐ p ∂m.haar, ∀ b : ℚ, 0 < b → ∀ c : Bool,
      p ∈ absent m.law m.haar c (Ioo 0 (b : ℝ)) → p ∈ absent m.law m.haar c univ := by
    refine ae_all_iff.mpr fun b ↦ ?_
    by_cases h : 0 < b
    · filter_upwards [ae_all_iff.mpr fun c ↦ horigin b h c] with p hp _ c
      exact (hp c).1
    · exact .of_forall fun _ ht ↦ (h ht).elim
  filter_upwards [hT, hb, ae_all_iff.mpr fun c ↦ ae_weight_zero_on_absent c hbase] with p hp hb hz c hc
  have hseen : p ∉ absent m.law m.haar c univ := by
    intro hzero
    apply (hover p hp p hp c c hc hc 1 one_pos).ne'
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hz c hzero] with x hx
    simp [hx]
  obtain ⟨d, hd⟩ := hstable p hp
  have he : d = c := by
    by_contra hne
    exact hc (Bool.eq_not_iff.mpr hne ▸ hd)
  refine ⟨(he ▸ hd : p ∈ stable m.law m.haar c univ).resolve_left hseen, fun b h ↦ ?_⟩
  exact ⟨fun hbad ↦ hseen (hb b h c hbad), fun hbad ↦ hc (Or.inl (hb b h (!c) hbad))⟩

/-- If the real-independent rank above an ordinary residue set is a function
of the residue and its colour is present there, the projected law is common there. -/
theorem common_on_projection_of_rank_field {P : Law} {μ ν : Measure Phase}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {i : ℕ → ℕ}
    (hphase : Measure.map (fun u : Entry ↦ u.1.2) P = μ)
    (hπ : MeasurePreserving (project i) μ ν) {A : Set Phase} (hA : MeasurableSet A)
    {I : Set ℝ} (hI : MeasurableSet I) {c : Bool} {R : Phase → ℝ} (hR : Measurable R)
    (hseen : ∀ᵐ p ∂μ, project i p ∈ A → p ∉ absent P μ c I)
    (hfield : ∀ᵐ u ∂(P : Measure Entry), u.1.1 ∈ I ∧ u.2.1 = c →
      project i u.1.2 ∈ A → u.2.2 = R (project i u.1.2)) :
    A ≤ᵐ[ν] common (projectLaw i P) ν c I := by
  have hproj : Measure.map (fun u : Entry ↦ u.1.2) (projectLaw i P) = ν := by
    rw [phase_projectLaw, hphase, hπ.map_eq]
  have hstable : A ≤ᵐ[ν] stable (projectLaw i P) ν c I := by
    apply (stable_on_iff hA hI hproj).mpr
    refine ⟨R, hR, ?_⟩
    have htest : MeasurableSet {u : Entry | u.1.1 ∈ I ∧ u.2.1 = c → u.1.2 ∈ A → u.2.2 = R u.1.2} :=
      ((measurable_fst.fst hI).inter (measurable_snd.fst (measurableSet_singleton c))).imp
        ((measurable_fst.snd hA).imp (measurableSet_eq_fun measurable_snd.snd (hR.comp measurable_fst.snd)))
    exact (ae_map_iff (measurable_projectEntry i).aemeasurable htest).mpr hfield
  have hnot : ∀ᵐ s ∂ν, s ∈ A → s ∉ absent (projectLaw i P) ν c I := by
    nth_rw 2 [← hπ.map_eq]
    apply (ae_map_iff hπ.measurable.aemeasurable (hA.imp measurableSet_absent.compl)).mpr
    filter_upwards [(pullback_domains hphase hπ c I hI).1, hseen] with p hp hs hA hzero
    exact hs hA (hp hzero)
  exact (hstable.and hnot).mono fun _ hp hmem ↦ (hp.1 hmem).resolve_left (hp.2 hmem)

end Submission.Lib.ExclusiveFibreRanks
