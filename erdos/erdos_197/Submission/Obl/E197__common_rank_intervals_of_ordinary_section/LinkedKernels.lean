import Submission.Obl.E197__common_rank_intervals_of_ordinary_section.Scaling
import Submission.Obl.E197__common_rank_intervals_of_ordinary_section.Reflection
import Submission.Obl.E197__full_phases_linked_at_origin.Compactness

namespace Submission.Obl.E197__common_rank_intervals_of_ordinary_section

open Set Filter MeasureTheory ProbabilityTheory
open Submission.Lib.RankComponents Submission.Lib.SectionRankStability
open Submission.Obl.E197__full_phases_linked_at_origin
open scoped ENNReal Topology

noncomputable section

private theorem disjoint_support_iff {U A : Set ℝ} (hU : IsOpen U) (hA : MeasurableSet A) :
    Disjoint U (realSupport A) ↔ ∀ᵐ x ∂volume.restrict U, x ∉ A := by
  rw [ae_restrict_iff' hU.measurableSet]
  constructor
  · intro h
    filter_upwards [(ae_restrict_iff' hA).mp (Measure.support_mem_ae (μ := volume.restrict A))]
      with x hx hu ha
    exact disjoint_left.mp h hu (hx ha)
  · intro h
    apply disjoint_left.mpr
    apply Measure.subset_compl_support_of_isOpen hU
    rw [measure_eq_zero_iff_ae_notMem, ae_restrict_iff' hA]
    exact h.mono fun x hx ha hu ↦ hx hu ha

private theorem support_subset_union_of_ae {A B C : Set ℝ}
    (h : A ≤ᵐ[(volume : Measure ℝ)] B ∪ C) :
    realSupport A ⊆ realSupport B ∪ realSupport C := by
  change (volume.restrict A).support ⊆ (volume.restrict B).support ∪ (volume.restrict C).support
  rw [← Measure.support_add]
  exact Measure.support_mono ((Measure.restrict_mono_ae h).trans (Measure.restrict_union_le B C))

private theorem measurable_bad (p : RankSection) (c : Bool) (v : ℝ) :
    MeasurableSet (disagree p c v) :=
  (measurableSet_Ioi (a := (0:ℝ))).inter
    (((p c).measurable_coe (measurableSet_singleton v).compl) (measurableSet_singleton 0)).compl

private theorem mass_zero_of_two_ranks {μ : Measure ℝ} {r s : ℝ} (hrs : r ≠ s)
    (hr : μ {r}ᶜ = 0) (hs : μ {s}ᶜ = 0) : μ univ = 0 := by
  have hr' : ∀ᵐ v ∂μ, v = r := hr
  have hs' : ∀ᵐ v ∂μ, v = s := hs
  exact measure_eq_zero_iff_ae_notMem.mpr ((hr'.and hs').mono
    fun _ ⟨h₁,h₂⟩ _ ↦ hrs (h₁.symm.trans h₂))

/-- The two effective supports cover the positive line. They can be smaller than the
actual supports of the two tested colours. Off the opposite effective support the
tested colour has full mass. -/
theorem initial_rank_of_effective_sites (p : Bool → RankSection) (k : Bool → Bool)
    (tests : ∀ i, SectionTests (p i)) (S : Bool → Set ℝ) (hS : ∀ i, MeasurableSet (S i))
    (cover : ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → x ∈ S false ∪ S true)
    (dom : ∀ i, ∀ᵐ x ∂(volume : Measure ℝ), x ∈ S i → 0 < x ∧ 0 < (p i).weight (k i) x)
    (one : ∀ i, ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → x ∉ S (!i) → p i (k i) x univ = 1)
    (gap : ∃ i a b, 0 < a ∧ a < b ∧ ∀ᵐ x ∂volume.restrict (Ioo a b), x ∉ S i) :
    ∃ i b, 0 < b ∧ (p i).IsConstantRankOn (k i) (Ioo 0 b) := by
  classical
  by_contra hnone
  let B i r := disagree (p i) (k i) r
  have near (i : Bool) (r ε : ℝ) (hε : 0 < ε) :
      ∃ z ∈ realSupport (B i r), 0 < z ∧ z < ε := by
    have hfail : ¬ ∀ᵐ x ∂volume.restrict (Ioo 0 ε), p i (k i) x {r}ᶜ = 0 :=
      fun h ↦ hnone ⟨i, ε, hε, r, h⟩
    have hgen : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ B i r → x ∈ realSupport (B i r) :=
      (ae_restrict_iff' (measurable_bad _ _ _)).mp Measure.support_mem_ae
    obtain ⟨x,hx,hI,hs⟩ := ((not_eventually.mp hfail).and_eventually
      ((ae_restrict_mem (μ := volume) measurableSet_Ioo).and (ae_restrict_of_ae hgen))).exists
    exact ⟨x,hs ⟨hI.1,hx⟩,hI⟩
  have horigin (i : Bool) (r : ℝ) : 0 ∈ realSupport (B i r) := by
    change 0 ∈ (volume.restrict (B i r)).support
    rw [← (Measure.isClosed_support (μ := volume.restrict (B i r))).closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨x,hx,hpos,hlt⟩ := near i r ε hε
    exact ⟨x,hx,by simpa [Real.dist_eq,abs_of_pos hpos] using hlt⟩
  have hcover : Ioi (0:ℝ) ⊆ realSupport (S false) ∪ realSupport (S true) := by
    apply Subset.trans _ (support_subset_union_of_ae (A := Ioi (0:ℝ)) (B := S false) (C := S true) cover)
    simpa only [realSupport, isOpen_Ioi.interior_eq, Measure.support_eq_univ, inter_univ]
      using (Measure.interior_inter_support (μ := (volume : Measure ℝ)) (s := Ioi (0:ℝ)))
  have hfull (i : Bool) (a b : ℝ) (ha : 0 ≤ a)
      (h : Disjoint (Ioo a b) (realSupport (S (!i)))) :
      ∀ᵐ x ∂volume.restrict (Ioo a b), p i (k i) x univ = 1 := by
    filter_upwards [(disjoint_support_iff isOpen_Ioo (hS (!i))).mp h, ae_restrict_of_ae (one i),
      ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx ho hI
    exact ho (ha.trans_lt hI.1) hx
  let D : Diagram ℝ := {
    sites := fun i ↦ realSupport (S i)
    bad := fun i r ↦ realSupport (B i r)
    bad_closed := fun _ _ ↦ Measure.isClosed_support
    origin := horigin
    cover := by
      intro i x hx hm
      cases i
      · exact (hcover hx).resolve_right hm
      · exact (hcover hx).resolve_left hm
    rank := by
      intro i a b ha hab h
      obtain ⟨r,hr⟩ := (tests i).pure_rank (k i) a b ha.le hab (hfull i a b ha.le h)
      exact ⟨r, (disjoint_support_iff isOpen_Ioo (measurable_bad _ _ _)).mpr
        (hr.mono fun x hx hbad ↦ hbad.2 hx)⟩
    exclude := by
      intro i r a b ha h hr z hz x hx hc
      exact exclude_reflections (tests i).comp (tests i).reflect (hS i) (dom i)
        ha (hfull i a b ha h) hr hz hx hc
  }
  have hsep (i : Bool) (r s : ℝ) (hne : r ≠ s) : D.sites i ⊆ D.bad i r ∪ D.bad i s := by
    apply support_subset_union_of_ae (A := S i) (B := B i r) (C := B i s)
    filter_upwards [dom i] with x hx hs
    obtain ⟨hpos,hm⟩ := hx hs
    by_cases hr : p i (k i) x {r}ᶜ = 0
    · refine Or.inr ⟨hpos,fun hr' ↦ ?_⟩
      have hz := mass_zero_of_two_ranks hne hr hr'
      simp [RankSection.weight, hz] at hm
    · exact Or.inl ⟨hpos,hr⟩
  obtain ⟨i,a,b,ha,hab,hgap⟩ := gap
  have hpur : D.Pure (!i) a b := by
    change Disjoint (Ioo a b) (realSupport (S (!(!i))))
    rw [Bool.not_not]
    exact (disjoint_support_iff isOpen_Ioo (hS i)).mpr hgap
  exact D.no_pure_interval (fun _ ↦ Measure.isClosed_support) hsep near ha hab hpur

private theorem mass_one_of_weight_one {p : RankSection} {c : Bool} {x : ℝ}
    (hf : p c x univ ≠ ⊤) (hw : p.weight c x = 1) : p c x univ = 1 := by
  calc
    p c x univ = ENNReal.ofReal (p.weight c x) := (ENNReal.ofReal_toReal hf).symm
    _ = 1 := by simp [hw]

/-- Use the two colour masses of the first section as effective weights. The
comparison makes the second effective weight a lower bound on the actual one. -/
theorem initial_rank_of_weight_bound {p q : RankSection} (hp : SectionTests p)
    (hq : SectionTests q) (c d : Bool)
    (hbound : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), p.weight c x + q.weight d x ≤ 1)
    (hgap : ∃ (j : Bool) (a b : ℝ), 0 < a ∧ a < b ∧
      ∀ᵐ x ∂volume.restrict (Ioo a b), p j x univ = 0) :
    ∃ b : ℝ, 0 < b ∧ (p.IsConstantRankOn (!c) (Ioo 0 b) ∨
      q.IsConstantRankOn (!d) (Ioo 0 b)) := by
  let profile (i : Bool) := if i then q else p
  let colour (i : Bool) := if i then !d else !c
  let effective (i : Bool) := if i then c else !c
  let S (i : Bool) := {x : ℝ | 0 < x ∧ 0 < p.weight (effective i) x}
  have hS i : MeasurableSet (S i) :=
    (measurableSet_Ioi (a := (0:ℝ))).inter (measurableSet_lt (measurable_const (a := (0:ℝ)))
      (ENNReal.measurable_toReal.comp ((p (effective i)).measurable_coe MeasurableSet.univ)))
  have hleft := weight_sum_and_finite hp.comp c
  have hright := weight_sum_and_finite hq.comp d
  have hb := (ae_restrict_iff' measurableSet_Ioi).mp hbound
  have hcov : ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → x ∈ S false ∪ S true := by
    filter_upwards [hleft] with x hx hpos
    by_cases h : 0 < p.weight (!c) x
    · exact Or.inl ⟨hpos,h⟩
    · exact Or.inr ⟨hpos,by change 0 < p.weight c x; linarith [(hx hpos).1]⟩
  have hdom (i : Bool) : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ S i →
      0 < x ∧ 0 < (profile i).weight (colour i) x := by
    cases i
    · exact .of_forall fun _ h ↦ h
    · filter_upwards [hb,hright] with x hx hq' hmem
      obtain ⟨hxpos, hmass : 0 < p.weight c x⟩ := hmem
      exact ⟨hxpos, by change 0 < q.weight (!d) x; linarith [hx hxpos,(hq' hxpos).1]⟩
  have hone (i : Bool) : ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → x ∉ S (!i) →
      profile i (colour i) x univ = 1 := by
    cases i
    · filter_upwards [hleft,weight_sum_and_finite hp.comp (!c)] with x hx hx' hpos hno
      have h : ¬ 0 < p.weight c x := fun h ↦ hno ⟨hpos,h⟩
      apply mass_one_of_weight_one (hx' hpos).2
      linarith [(hx hpos).1, (show 0 ≤ p.weight c x from ENNReal.toReal_nonneg)]
    · filter_upwards [hleft,hright,hb,weight_sum_and_finite hq.comp (!d)] with x hp' hq' hb' hf hpos hno
      have h : ¬ 0 < p.weight (!c) x := fun h ↦ hno ⟨hpos,h⟩
      apply mass_one_of_weight_one (hf hpos).2
      linarith [(hp' hpos).1,(hq' hpos).1,hb' hpos,(show 0 ≤ q.weight d x from ENNReal.toReal_nonneg)]
  have gap : ∃ i a b, 0 < a ∧ a < b ∧ ∀ᵐ x ∂volume.restrict (Ioo a b), x ∉ S i := by
    obtain ⟨j,a,b,ha,hab,hz⟩ := hgap
    obtain ⟨i,hi⟩ : ∃ i, effective i = j := by cases c <;> cases j <;> decide
    refine ⟨i,a,b,ha,hab,?_⟩
    filter_upwards [hz] with x hx hmem
    have h : 0 < p.weight (effective i) x := hmem.2
    simp [hi, RankSection.weight, hx] at h
  obtain ⟨i,b,hb',hr⟩ := initial_rank_of_effective_sites profile colour
    (fun i ↦ by cases i <;> first | exact hp | exact hq) S hS hcov hdom hone gap
  exact ⟨b,hb',by cases i; exact Or.inl hr; exact Or.inr hr⟩

end
end Submission.Obl.E197__common_rank_intervals_of_ordinary_section
