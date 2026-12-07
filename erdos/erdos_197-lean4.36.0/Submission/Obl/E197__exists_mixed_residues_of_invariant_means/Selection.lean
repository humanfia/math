import Submission.Obl.E197__exists_mixed_residues_of_invariant_means.Bands

namespace Submission.Obl.E197__exists_mixed_residues_of_invariant_means

open Filter MeasureTheory Set Submission.Lib.RankedDilation
open scoped ENNReal Topology
noncomputable section

local instance : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one

/-- The pairwise bound on common residues also bounds the mean at a single residue.
Any positive measure of exceptions would give a positive product measure of pairs. -/
theorem ae_le_half_of_pair_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) (h : ∀ᵐ s ∂μ, ∀ᵐ t ∂μ, f s + f t ≤ 1) :
    ∀ᵐ s ∂μ, f s ≤ 1 / 2 := by
  by_contra hf
  have hfreq : ∃ᶠ s in ae μ, ¬ f s ≤ 1 / 2 := by simpa only [Filter.Frequently, not_not] using hf
  obtain ⟨s, hs, hpair⟩ := (hfreq.and_eventually h).exists
  obtain ⟨t, ht, hst⟩ := (hfreq.and_eventually hpair).exists
  linarith

/-- The two exclusion hypotheses apply to each retained state since its lift
has the same ordinary law. -/
theorem state_exclusions {m : Model} {e : Bool → ℕ → ℕ} {P : Law} (hm : m.Realizes e)
    (hlift : ∃ (d : Model) (i : ℕ → ℕ), d.Realizes e ∧ IsFactor d m i ∧
      projectLaw i d.law = P ∧ d.WideBandExclusion ∧ d.LayerExclusion) :
    let Q := projectLaw m.ordinaryCoordinate P
    m.ordinaryHaar (common Q m.ordinaryHaar false (Ioi 0) ∩
      common Q m.ordinaryHaar true (Ioi 0)) = 0 ∧
    m.ordinaryHaar {s | ∀ᵐ x ∂ProbabilityTheory.expMeasure 1,
      ¬ LayerCommon Q m.ordinaryHaar false (x,s) ∧ ¬ LayerCommon Q m.ordinaryHaar true (x,s)} = 0 := by
  obtain ⟨d,i,hd,hi,hP,hw,hl⟩ := hlift
  obtain ⟨hbase, hwide, hlayer⟩ := state_ordinary_data hd hm hi hP hw hl
  let : IsProbabilityMeasure m.ordinaryHaar := ordinaryHaar_probability hm
  refine ⟨global_common_inter_null ?_ hwide, hlayer⟩
  change Measure.map (Prod.snd ∘ Prod.fst) _ = _
  rw [← Measure.map_map measurable_snd measurable_fst, hbase, Measure.map_snd_prod]
  simp

/-- Select a positive set of residues with exactly one common colour after the
equality cases of the two invariant-mean inequalities have been identified. -/
theorem mixed_of_classification {e : Bool → ℕ → ℕ} {X : System} {m : Model}
    (hm : m.Realizes e)
    (hlift : ∀ P : X.states, ∃ (d : Model) (i : ℕ → ℕ), d.Full e ∧ d.Maximal e ∧
      IsFactor d m i ∧ projectLaw i d.law = P.1 ∧ d.Regular ∧ d.WideBandExclusion ∧ d.LayerExclusion)
    (A : Bool → Set Phase) (hA : ∀ c, MeasurableSet (A c))
    (hclass : ∀ c, ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ s ∂m.ordinaryHaar,
      let Q := projectLaw m.ordinaryCoordinate P.1
      (s ∈ A c → s ∈ common Q m.ordinaryHaar c (Ioi 0)) ∧
      (s ∉ A c → ∀ᵐ x ∂ProbabilityTheory.expMeasure 1,
        weight Q m.ordinaryHaar c (x,s) = 1/2 ∧ ¬ LayerCommon Q m.ordinaryHaar c (x,s))) :
    ∃ c A, X.Mixed m c A := by
  let : IsProbabilityMeasure m.ordinaryHaar := ordinaryHaar_probability hm
  have hclass' := ae_all_iff.mpr hclass
  obtain ⟨P, hP⟩ := hclass'.exists
  obtain ⟨d, i, hd, _, hi, he, _, hw, hl⟩ := hlift P
  obtain ⟨hout, hin⟩ := state_exclusions hm ⟨d,i,hd.1,hi,he,hw,hl⟩
  have one : ∀ᵐ s ∂m.ordinaryHaar, ∃ c, s ∈ A c \ A (!c) := by
    filter_upwards [hP false, hP true, measure_eq_zero_iff_ae_notMem.mp hout,
      measure_eq_zero_iff_ae_notMem.mp hin] with s hf ht hnotBoth hnotNeither
    by_cases hs : s ∈ A false
    · exact ⟨false, hs, fun h ↦ hnotBoth ⟨hf.1 hs, ht.1 h⟩⟩
    · by_cases hs' : s ∈ A true
      · exact ⟨true, hs', hs⟩
      · apply False.elim (hnotNeither ?_)
        filter_upwards [hf.2 hs, ht.2 hs'] with x h0 h1 using ⟨h0.2,h1.2⟩
  obtain ⟨c, hc⟩ : ∃ c, 0 < m.ordinaryHaar (A c \ A (!c)) := by
    by_contra! hnull
    have hnone (c : Bool) := measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp (hnull c))
    obtain ⟨s, ⟨c, hs⟩, hn⟩ := (one.and (ae_all_iff.mpr hnone)).exists
    exact hn c hs
  have hmeas := (hA c).diff (hA (!c))
  refine ⟨c, A c \ A (!c), hmeas, hc, ?_⟩
  filter_upwards [hclass'] with P h
  apply (ae_restrict_iff' hmeas).mpr
  filter_upwards [h c, h (!c)] with s hc hd hs using ⟨hc.1 hs.1, hd.2 hs.2⟩

/-- The two colour means sum to one, so their simultaneous upper bounds saturate.
Off the global common-rank set, the equality case supplies the required layers. -/
theorem mixed_of_mean_bounds {e : Bool → ℕ → ℕ} {X : System} {m : Model}
    (hm : m.Realizes e)
    (hlift : ∀ P : X.states, ∃ (d : Model) (i : ℕ → ℕ), d.Full e ∧ d.Maximal e ∧
      IsFactor d m i ∧ projectLaw i d.law = P.1 ∧ d.Regular ∧ d.WideBandExclusion ∧ d.LayerExclusion)
    (A : Bool → Set Phase) (hA : ∀ c, MeasurableSet (A c)) (M : Bool → Phase → ℝ)
    (hsum : ∀ᵐ s ∂m.ordinaryHaar, M false s + M true s = 1)
    (hon : ∀ c, ∀ᵐ s ∂m.ordinaryHaar.restrict (A c), M c s ≤ 1/2)
    (hoff : ∀ c, ∀ᵐ s ∂m.ordinaryHaar.restrict (A c)ᶜ, M c s ≤ 1/2)
    (hcommon : ∀ c, ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ s ∂m.ordinaryHaar,
      s ∈ A c → s ∈ common (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c (Ioi 0))
    (heq : ∀ c, ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ s ∂m.ordinaryHaar,
      s ∉ A c → M c s = 1/2 →
      let Q := projectLaw m.ordinaryCoordinate P.1
      ∀ᵐ x ∂ProbabilityTheory.expMeasure 1,
        weight Q m.ordinaryHaar c (x,s) = 1/2 ∧ ¬ LayerCommon Q m.ordinaryHaar c (x,s)) :
    ∃ c A, X.Mixed m c A := by
  have hle (c : Bool) : ∀ᵐ s ∂m.ordinaryHaar, M c s ≤ 1/2 := by
    filter_upwards [(ae_restrict_iff' (hA c)).mp (hon c),
      (ae_restrict_iff' (hA c).compl).mp (hoff c)] with s hs ht
    exact (em (s ∈ A c)).elim hs ht
  apply mixed_of_classification hm hlift A hA
  intro c
  filter_upwards [hcommon c, heq c] with P hP hQ
  filter_upwards [hle false, hle true, hsum, hP, hQ] with s hf ht hs h h'
  refine ⟨h, fun hn ↦ h' hn ?_⟩
  cases c <;> linarith

end
end Submission.Obl.E197__exists_mixed_residues_of_invariant_means
