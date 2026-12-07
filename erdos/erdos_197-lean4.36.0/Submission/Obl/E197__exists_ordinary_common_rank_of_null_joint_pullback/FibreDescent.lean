import Submission.Lib.PhaseFibreGeometry
import Submission.Lib.ExclusiveFibreRanks

namespace Submission.Obl.E197__exists_ordinary_common_rank_of_null_joint_pullback

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

/-- A measurable real field which is constant on each fibre in the support
admits a measurable representative on the factor. The conditional mean works
without any choice of a point in each fibre. -/
theorem measurable_factor_of_fibre_constant {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [MeasurableEq Y]
    {μ : Measure X} [IsFiniteMeasure μ] {G : Set X} (hG : MeasurableSet G)
    (hμ : ∀ᵐ x ∂μ, x ∈ G) {π : X → Y} (hπ : Measurable π) {F : X → ℝ} (hF : Measurable F)
    (hconst : ∀ x ∈ G, ∀ y ∈ G, π x = π y → F x = F y) :
    ∃ g : Y → ℝ, Measurable g ∧ ∀ᵐ x ∂μ, F x = g (π x) := by
  let joint := μ.map (fun x ↦ (π x,x))
  let : IsFiniteMeasure joint := μ.isFiniteMeasure_map _
  let κ := joint.condKernel
  let g (s : Y) := ∫ x, F x ∂κ s
  have hg : Measurable g := (hF.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have htest : MeasurableSet {v : Y × X | v.2 ∈ G ∧ π v.2 = v.1} :=
    (measurable_snd hG).inter (measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst)
  have hs : ∀ᵐ s ∂joint.fst, ∀ᵐ x ∂κ s, x ∈ G ∧ π x = s := by
    apply (Measure.ae_compProd_iff (p := fun v : Y × X ↦ v.2 ∈ G ∧ π v.2 = v.1) htest).mp
    rw [show joint.fst ⊗ₘ κ = joint from joint.disintegrate κ]
    exact (ae_map_iff (hπ.prodMk measurable_id).aemeasurable htest).mpr (hμ.mono fun _ hx ↦ ⟨hx,rfl⟩)
  have hvalues : ∀ᵐ s ∂joint.fst, ∀ᵐ x ∂κ s, F x = g s := by
    filter_upwards [hs] with s h
    obtain ⟨y, hyG, hπy⟩ := h.exists
    have hc : F =ᵐ[κ s] fun _ ↦ F y :=
      h.mono fun x hx ↦ hconst x hx.1 y hyG (hx.2.trans hπy.symm)
    have he : g s = F y := by
      change (∫ x, F x ∂κ s) = F y
      rw [integral_congr_ae hc]
      simp
    rw [he]
    exact hc
  have htest' : MeasurableSet {v : Y × X | F v.2 = g v.1} :=
    measurableSet_eq_fun (hF.comp measurable_snd) (hg.comp measurable_fst)
  have hall := (Measure.ae_compProd_iff (p := fun v : Y × X ↦ F v.2 = g v.1) htest').mpr hvalues
  rw [show joint.fst ⊗ₘ κ = joint from joint.disintegrate κ] at hall
  exact ⟨g, hg, (ae_map_iff (hπ.prodMk measurable_id).aemeasurable htest').mp hall⟩

open Submission.Lib.RankedDilation Submission.Lib.PhaseFibreGeometry
open scoped Topology

/-- A real observable invariant almost everywhere under each translation in the
ordinary kernel has a measurable representative depending only on the residue. -/
theorem ordinary_field_of_kernel_invariance {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e)
    {f : Phase → ℝ} (hf : Measurable f)
    (hinv : ∀ k : ordinaryKernel m, ∀ᵐ p ∂m.haar, f ((k : Phase)+p) = f p) :
    ∃ g : Phase → ℝ, Measurable g ∧ ∀ᵐ p ∂m.haar, f p = g (project m.ordinaryCoordinate p) := by
  let K := ordinaryKernel m
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_ordinaryKernel hm).isCompact
  let H := Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  let : IsProbabilityMeasure H := ⟨Measure.addHaarMeasure_self⟩
  let : IsProbabilityMeasure m.haar := ⟨hm.2.2.2.2.1⟩
  let F (p : Phase) := ∫ k : K, f ((k : Phase)+p) ∂H
  have hF : Measurable F :=
    (hf.comp ((measurable_subtype_coe.comp measurable_snd).add measurable_fst)).stronglyMeasurable.integral_prod_right'.measurable
  have heq : ∀ᵐ p ∂m.haar, f p = F p := by
    have hmset : MeasurableSet {z : K × Phase | f ((z.1 : Phase)+z.2) = f z.2} :=
      measurableSet_eq_fun (hf.comp ((measurable_subtype_coe.comp measurable_fst).add measurable_snd))
        (hf.comp measurable_snd)
    filter_upwards [(Measure.ae_ae_comm (μ := H) (ν := m.haar) (p := fun k p ↦ f ((k : Phase) + p) = f p) hmset).mp
      (Eventually.of_forall hinv)] with p hp
    change f p = ∫ k : K, f ((k : Phase)+p) ∂H
    rw [integral_congr_ae (show (fun k : K ↦ f ((k : Phase)+p)) =ᵐ[H] fun _ ↦ f p from hp)]
    simp
  have hconst : ∀ p ∈ m.group, ∀ q ∈ m.group,
      project m.ordinaryCoordinate p = project m.ordinaryCoordinate q → F p = F q := by
    intro p hp q hq hπ
    let d : K := ⟨p-q, m.group.sub_mem hp hq, by
      change ordinaryProjection m (p-q) = 0
      rw [map_sub, sub_eq_zero]
      exact hπ⟩
    have heq (k : K) : (k : Phase)+p = ((k+d : K) : Phase)+q := by
      change (k : Phase)+p = ((k : Phase)+(p-q))+q
      abel
    change (∫ k : K, f ((k : Phase)+p) ∂H) = ∫ k : K, f ((k : Phase)+q) ∂H
    simp_rw [heq]
    exact integral_add_right_eq_self (μ := H) (fun k : K ↦ f ((k : Phase)+q)) d
  obtain ⟨g, hg, h⟩ := measurable_factor_of_fibre_constant hm.2.2.1.measurableSet hm.2.2.2.2.2.1
    (Submission.Lib.RankInheritance.measurable_project _) hF hconst
  exact ⟨g, hg, (heq.and h).mono fun _ hx ↦ hx.1.trans hx.2⟩

/-- Constancy on the unwrapped dense lines produces a measurable ordinary
rank field on the original model. -/
theorem ordinary_field_of_constant_angular_lines {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e)
    {u : ℝ →+ ordinaryKernel m} (hu : Continuous u) (hden : DenseRange u)
    {f : Phase → ℝ} (hf : Measurable f)
    (hlines : ∀ᵐ p ∂m.haar, ∃ r : ℝ, ∀ᵐ t ∂(volume : Measure ℝ), f ((u t : Phase) + p) = r) :
    ∃ g : Phase → ℝ, Measurable g ∧ ∀ᵐ p ∂m.haar, f p = g (project m.ordinaryCoordinate p) := by
  let K := ordinaryKernel m
  let : IsProbabilityMeasure m.haar := ⟨hm.2.2.2.2.1⟩
  let shift (k : K) : C(Phase,Phase) := ⟨fun p ↦ (k : Phase) + p, continuous_const.add continuous_id⟩
  have hshift : Continuous shift := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_subtype_val.comp continuous_fst).add continuous_snd
  have hpres (k : K) : MeasurePreserving (shift k) m.haar m.haar :=
    ⟨(shift k).continuous.measurable, hm.2.2.2.2.2.2.1 _ k.2.1⟩
  have hline (s : ℝ) : ∀ᵐ p ∂m.haar, f (shift (u s) p) = f p := by
    have h : ∀ᵐ p ∂m.haar, ∀ᵐ t ∂(volume : Measure ℝ),
        f ((u s : Phase) + ((u t : Phase)+p)) = f ((u t : Phase)+p) := by
      filter_upwards [hlines] with p hp
      obtain ⟨r, hr⟩ := hp
      filter_upwards [hr, (measurePreserving_add_left volume s).quasiMeasurePreserving.ae hr]
        with t ht hst
      change f ((u (s+t) : Phase)+p) = r at hst
      rw [map_add, AddSubgroup.coe_add, add_assoc] at hst
      exact hst.trans ht.symm
    have hsite : Measurable (fun z : Phase × ℝ ↦ (u z.2 : Phase)+z.1) :=
      ((continuous_subtype_val.comp hu).measurable.comp measurable_snd).add measurable_fst
    obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm (p := fun p t ↦
      f ((u s : Phase)+((u t : Phase)+p)) = f ((u t : Phase)+p)) (measurableSet_eq_fun
        (hf.comp (hsite.const_add (u s : Phase))) (hf.comp hsite))).mp h).exists
    filter_upwards [(hpres (-u t)).quasiMeasurePreserving.ae ht] with p hp
    change f ((u s : Phase) + ((u t : Phase)+(-(u t : Phase)+p))) =
      f ((u t : Phase)+(-(u t : Phase)+p)) at hp
    change f ((u s : Phase)+p) = f p
    simpa only [add_neg_cancel_left] using hp
  apply ordinary_field_of_kernel_invariance hm hf
  intro k
  apply Filter.EventuallyEq.of_forall_separating_mem_iff MeasurableSet
  intro U hU
  have hc := isClosed_setOfPred_preimage_ae_eq hshift hpres (f ⁻¹' U)
    (hf hU).nullMeasurableSet (measure_ne_top m.haar _)
  have hp := hden.induction_on (p := fun k ↦ (shift k) ⁻¹' (f ⁻¹' U) =ᵐ[m.haar] f ⁻¹' U) k hc
    (fun s ↦ ((hline s).mono fun p h ↦ (show f (shift (u s) p) ∈ U ↔ f p ∈ U from h ▸ Iff.rfl)).set_eq)
  exact hp.mem_iff

/-- The full phases over a measurable family of residues can be considered
separately, since every time on the flow has the same ordinary projection. -/
theorem ordinary_field_on_of_constant_lines {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e)
    {u : ℝ →+ ordinaryKernel m} (hu : Continuous u) (hden : DenseRange u)
    {A : Set Phase} (hA : MeasurableSet A) {f : Phase → ℝ} (hf : Measurable f)
    (hlines : ∀ᵐ p ∂m.haar, project m.ordinaryCoordinate p ∈ A → ∃ r : ℝ,
      ∀ᵐ t ∂(volume : Measure ℝ), f ((u t : Phase) + p) = r) :
    ∃ g : Phase → ℝ, Measurable g ∧ ∀ᵐ p ∂m.haar, project m.ordinaryCoordinate p ∈ A →
      f p = g (project m.ordinaryCoordinate p) := by
  let π := project m.ordinaryCoordinate
  let S := π ⁻¹' A
  have hS : MeasurableSet S := (Submission.Lib.RankInheritance.measurable_project _) hA
  have hπ (p : Phase) (t : ℝ) : π ((u t : Phase)+p) = π p := by
    change ordinaryProjection m ((u t : Phase)+p) = ordinaryProjection m p
    rw [map_add, show ordinaryProjection m (u t) = 0 from (u t).2.2, zero_add]
  have hmask : ∀ᵐ p ∂m.haar, ∃ r : ℝ, ∀ᵐ t ∂(volume : Measure ℝ),
      S.indicator f ((u t : Phase)+p) = r := by
    filter_upwards [hlines] with p hp
    by_cases ha : π p ∈ A
    · obtain ⟨r, hr⟩ := hp ha
      refine ⟨r, hr.mono fun t ht ↦ ?_⟩
      exact (indicator_of_mem (s := S) (show π ((u t : Phase)+p) ∈ A from hπ p t ▸ ha) f).trans ht
    · exact ⟨0, .of_forall fun t ↦ indicator_of_notMem (s := S) (show π ((u t : Phase)+p) ∉ A from hπ p t ▸ ha) f⟩
  obtain ⟨g, hg, he⟩ := ordinary_field_of_constant_angular_lines hm hu hden (hf.indicator hS) hmask
  exact ⟨g, hg, he.mono fun p hp ha ↦ (indicator_of_mem (show p ∈ S from ha) f).symm.trans hp⟩

open Submission.Lib.RankInheritance Submission.Lib.LinkedPhaseSections Submission.Lib.ExclusiveFibreRanks

private theorem bandRankField_on_common {P : Law} {H : Measure Phase} (c : Bool) :
    ∀ᵐ u ∂(P : Measure Entry), u.2.1 = c → u.1.2 ∈ common P H c univ →
      u.2.2 = bandRankField P c univ u.1.2 := by
  have ht : MeasurableSet {v : Phase × ℝ | v.1 ∈ common P H c univ → v.2 = bandRankField P c univ v.1} :=
    (measurable_fst measurableSet_common).imp (measurableSet_eq_fun measurable_snd
      (measurable_bandRankField.comp measurable_fst))
  suffices h : ∀ᵐ u ∂(P : Measure Entry), u.1.1 ∈ (univ : Set ℝ) ∧ u.2.1 = c →
      u.1.2 ∈ common P H c univ → u.2.2 = bandRankField P c univ u.1.2 from
    h.mono fun u hu hc ↦ hu ⟨mem_univ _, hc⟩
  apply (ae_band_iff (Q := fun v ↦ v.1 ∈ common P H c univ →
    v.2 = bandRankField P c univ v.1) ht MeasurableSet.univ).mpr
  refine Eventually.of_forall fun p ↦ ?_
  by_cases hp : p ∈ common P H c univ
  · exact (ae_eq_bandRankField hp.2).mono fun _ h _ ↦ h
  · exact .of_forall fun _ h ↦ (hp h).elim

/-- Choose the stable colour, with a fixed convention at jointly stable phases. -/
noncomputable def selectedColour (m : Model) (p : Phase) : Bool := by
  classical exact if p ∈ stable m.law m.haar false univ then false else true

theorem measurable_selectedColour (m : Model) : Measurable (selectedColour m) :=
  Measurable.ite measurableSet_stable measurable_const measurable_const

noncomputable def selectedRank (m : Model) (p : Phase) : ℝ :=
  bandRankField m.law (selectedColour m p) univ p

theorem measurable_selectedRank (m : Model) : Measurable (selectedRank m) := by
  classical
  have he : selectedRank m = (stable m.law m.haar false univ).piecewise
      (bandRankField m.law false univ) (bandRankField m.law true univ) := by
    funext p
    by_cases hp : p ∈ stable m.law m.haar false univ <;> simp [selectedRank, selectedColour, hp]
  rw [he]
  exact measurable_bandRankField.piecewise measurableSet_stable measurable_bandRankField

/-- A positive residue set with no jointly stable mass carries a positive
ordinary common rank once the exclusive colour and rank are constant on the
dense angular lines above it. -/
theorem common_residues_of_constant_exclusive_lines {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e)
    (horigin : ∀ b : ℚ, 0 < b → Inherits m.law m.law m.haar (Ioo 0 (b : ℝ)))
    {G : Set Phase} (hG : ∀ᵐ p ∂m.haar, p ∈ G) (hlink : ∀ v ∈ G, ∀ w ∈ G, LinkedAtOrigin m v w)
    {u : ℝ →+ ordinaryKernel m} (hu : Continuous u) (hden : DenseRange u)
    {A : Set Phase} (hA : MeasurableSet A) (hpos : 0 < m.ordinaryHaar A)
    (hnull : m.haar (project m.ordinaryCoordinate ⁻¹' A ∩
      (stable m.law m.haar false univ ∩ stable m.law m.haar true univ)) = 0)
    (hlines : ∀ᵐ p ∂m.haar, project m.ordinaryCoordinate p ∈ A → ∃ c : Bool, ∃ r : ℝ,
      ∀ᵐ t ∂(volume : Measure ℝ), selectedColour m ((u t : Phase)+p) = c ∧
        selectedRank m ((u t : Phase)+p) = r) :
    ∃ c, 0 < m.ordinaryHaar
      (A ∩ common (projectLaw m.ordinaryCoordinate m.law) m.ordinaryHaar c univ) := by
  classical
  obtain ⟨_, _, _, _, hprob, _, _, _, _, _, hbase, _, _⟩ := hm.1
  let : IsProbabilityMeasure m.haar := ⟨hprob⟩
  let π := project m.ordinaryCoordinate
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  have hπ : MeasurePreserving π m.haar m.ordinaryHaar := ⟨measurable_project _, rfl⟩
  have hphase := phase_marginal_of_base hbase
  let flag (c : Bool) : ℝ := if c then 1 else 0
  have hflag : Measurable flag := Measurable.of_discrete
  obtain ⟨g, hg, hgval⟩ := ordinary_field_on_of_constant_lines hm.1 hu hden hA
    (hflag.comp (measurable_selectedColour m)) (by
      filter_upwards [hlines] with p hp ha
      obtain ⟨c, r, hr⟩ := hp ha
      exact ⟨flag c, hr.mono fun _ h ↦ congrArg flag h.1⟩)
  obtain ⟨R, hR, hRval⟩ := ordinary_field_on_of_constant_lines hm.1 hu hden hA
    (measurable_selectedRank m) (by
      filter_upwards [hlines] with p hp ha
      obtain ⟨c, r, hr⟩ := hp ha
      exact ⟨r, hr.mono fun _ h ↦ h.2⟩)
  let C (s : Phase) := if g s = 0 then false else true
  have hC : Measurable C :=
    Measurable.ite (hg (measurableSet_singleton 0)) measurable_const measurable_const
  have hcolour : ∀ᵐ p ∂m.haar, π p ∈ A → selectedColour m p = C (π p) := by
    filter_upwards [hgval] with p hp ha
    have hp' := hp ha
    change flag (selectedColour m p) = g (π p) at hp'
    dsimp [C]
    rw [← hp']
    cases selectedColour m p <;> simp [flag]
  have hcommon : ∀ᵐ p ∂m.haar, π p ∈ A → p ∈ common m.law m.haar (selectedColour m p) univ := by
    filter_upwards [ae_common_and_present_on_exclusive hm horigin hG hlink,
      measure_eq_zero_iff_ae_notMem.mp hnull] with p hp hJ ha
    by_cases hfalse : p ∈ stable m.law m.haar false univ
    · have hn : p ∉ stable m.law m.haar true univ := fun ht ↦ hJ ⟨ha,hfalse,ht⟩
      simpa [selectedColour, hfalse] using (hp false hn).1
    · simpa [selectedColour, hfalse] using (hp true hfalse).1
  let B (c : Bool) := A ∩ (C ⁻¹' {c})
  have hB (c : Bool) : MeasurableSet (B c) := hA.inter (hC (measurableSet_singleton c))
  obtain ⟨c, hc⟩ : ∃ c : Bool, m.ordinaryHaar (B c) ≠ 0 := by
    by_contra! h
    apply hpos.ne'
    refine measure_mono_null (t := B false ∪ B true) ?_ (measure_union_null (h false) (h true))
    intro s hs
    rcases Bool.eq_false_or_eq_true (C s) with hh | hh
    · exact Or.inr ⟨hs,hh⟩
    · exact Or.inl ⟨hs,hh⟩
  have hab : ∀ᵐ p ∂m.haar, π p ∈ B c → p ∉ absent m.law m.haar c univ := by
    filter_upwards [hcommon, hcolour] with p hp hval hps
    have hch : selectedColour m p = c := (hval hps.1).trans hps.2
    exact ((hch ▸ hp hps.1 : p ∈ common m.law m.haar c univ).1.ne')
  have hfield : ∀ᵐ z ∂(m.law : Measure Entry), z.1.1 ∈ univ ∧ z.2.1 = c →
      π z.1.2 ∈ B c → z.2.2 = R (π z.1.2) := by
    have hprop := hcolour.and (hcommon.and hRval)
    have hpres : MeasurePreserving (fun z : Entry ↦ z.1.2) (m.law : Measure Entry) m.haar :=
      ⟨measurable_fst.snd, hphase⟩
    filter_upwards [hpres.quasiMeasurePreserving.ae hprop,
      bandRankField_on_common (P := m.law) (H := m.haar) c] with z hz hr hcol hb
    have hch : selectedColour m z.1.2 = c := (hz.1 hb.1).trans hb.2
    have hval := hr hcol.2 (hch ▸ hz.2.1 hb.1)
    exact hval.trans (by simpa only [selectedRank, hch] using hz.2.2 hb.1)
  have hBcommon := common_on_projection_of_rank_field hphase hπ (hB c) MeasurableSet.univ hR hab hfield
  refine ⟨c, (pos_iff_ne_zero.mpr hc).trans_le (measure_mono_ae ?_)⟩
  exact hBcommon.mono fun _ h hb ↦ ⟨hb.1, h hb⟩

end Submission.Obl.E197__exists_ordinary_common_rank_of_null_joint_pullback
