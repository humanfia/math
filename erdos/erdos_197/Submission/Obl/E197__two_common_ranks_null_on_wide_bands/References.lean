import Submission.Lib.RankedDilation

/-!
# Reference ranks in a residue class

The four-term progression and Haar changes of variables adapt the supplied
`Analysis/MeasureTheory/Group/ProgressionReflection.lean`. They allow both
orientations of a comparison at almost every endpoint in a measurable rank bin.
-/

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology
open Submission.Lib.RankedDilation

namespace Submission.Obl.E197__two_common_ranks_null_on_wide_bands
noncomputable section

theorem measurePreserving_prod_reflect {Group : Type} [AddCommGroup Group]
    [MeasurableSpace Group] [MeasurableAdd₂ Group] [MeasurableNeg Group]
    (measure : Measure Group) [SFinite measure] [measure.IsAddRightInvariant]
    [measure.IsNegInvariant] :
    MeasurePreserving (fun pair : Group × Group ↦
      (pair.2, reflect pair.1 pair.2))
      (measure.prod measure) (measure.prod measure) := by
  convert (measurePreserving_prod_add_right measure measure).comp
    (((MeasurePreserving.id measure).prod (Measure.measurePreserving_neg measure)).comp
      (measurePreserving_prod_sub_swap measure measure)) using 1
  funext pair
  refine Prod.ext rfl ?_
  change pair.2 + pair.2 - pair.1 = -(pair.1 - pair.2) + pair.2
  abel

variable {Group : Type} [AddCommGroup Group] [TopologicalSpace Group]
  [IsTopologicalAddGroup Group] [LocallyCompactSpace Group] [T2Space Group]
  [SecondCountableTopology Group] [MeasurableSpace Group] [BorelSpace Group]

theorem measure_pos_prod_reflect (haar : Measure Group) [haar.IsAddHaarMeasure]
    {support : Set Group} (hsupport : MeasurableSet support) (hpos : 0 < haar support) :
    0 < (haar.prod haar) {pair : Group × Group | pair.1 ∈ support ∧ pair.2 ∈ support ∧
      reflect pair.1 pair.2 ∈ support ∧
      reflect pair.2 pair.1 ∈ support} := by
  obtain ⟨compact, hsub, hcompact, hmass⟩ := hsupport.exists_lt_isCompact hpos
  let half := haar compact / 2
  let ε := half / 2
  have hhalf : half + half = haar compact := ENNReal.add_halves _
  have hε : ε + ε = half := ENNReal.add_halves _
  have hεpos : 0 < ε := ENNReal.div_pos (ENNReal.div_pos hmass.ne' (by simp)).ne' (by simp)
  have hfinite : haar compact ≠ ∞ := hcompact.measure_lt_top.ne
  have hbudget : half + ε < haar compact := by
    have hhalfFinite : half ≠ ∞ := (ENNReal.div_lt_top hfinite (by simp)).ne
    have hεfinite : ε ≠ ∞ := (ENNReal.div_lt_top hhalfFinite (by simp)).ne
    have hfinite' : half + ε ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hhalfFinite, hεfinite⟩
    calc
      half + ε < half + ε + ε := ENNReal.lt_add_right hfinite' hεpos.ne'
      _ = haar compact := by rw [add_assoc, hε, hhalf]
  let bad (shift : Group) := compact \ (fun base ↦ shift + base) ⁻¹' compact
  have hbad : ∀ᶠ shift in 𝓝 (0 : Group), haar (bad shift) < ε := by
    filter_upwards [eventually_nhds_zero_measure_vadd_sdiff_lt (μ := haar) hcompact
      hcompact.isClosed hεpos.ne'] with shift hshift
    calc
      haar (bad shift) ≤ haar ((fun base ↦ shift + base) ⁻¹' ((shift +ᵥ compact) \ compact)) := by
        apply measure_mono
        intro base hbase
        exact ⟨⟨base, hbase.1, rfl⟩, hbase.2⟩
      _ = haar ((shift +ᵥ compact) \ compact) :=
        (measurePreserving_add_left haar shift).measure_preimage
          (MeasurableSet.diff (hcompact.vadd shift).measurableSet
            hcompact.measurableSet).nullMeasurableSet
      _ < ε := hshift
  have hn : Tendsto (fun shift : Group ↦ -shift) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : Group)
  have hd : Tendsto (fun shift : Group ↦ shift + shift) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun shift : Group ↦ shift + shift) := continuous_id.add continuous_id
    simpa only [zero_add] using hcont.tendsto (0 : Group)
  let chart (pair : Group × Group) := (pair.2, pair.1 + pair.2)
  have hchart : MeasurePreserving chart (haar.prod haar) (haar.prod haar) :=
    (measurePreserving_prod_add_right haar haar).comp Measure.measurePreserving_swap
  refine pos_iff_ne_zero.mpr fun hzero ↦ ?_
  have hno := Measure.ae_ae_of_ae_prod <|
    hchart.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp hzero)
  have hnear : ∀ᶠ shift in 𝓝 (0 : Group),
      haar (bad shift) < ε ∧ haar (bad (-shift)) < ε ∧ haar (bad (shift + shift)) < ε :=
    hbad.and ((hn.eventually hbad).and (hd.eventually hbad))
  have hnear' : ¬ ∀ᵐ shift ∂haar, ¬ (haar (bad shift) < ε ∧ haar (bad (-shift)) < ε ∧
      haar (bad (shift + shift)) < ε) := by
    intro hnone
    exact (Measure.measure_pos_of_mem_nhds haar hnear).ne'
      (measure_eq_zero_iff_ae_notMem.mpr hnone)
  apply hnear'
  filter_upwards [hno] with shift hshift hsmall
  have hcover : ∀ᵐ base ∂haar, base ∈ compact →
      base ∈ (bad shift ∪ bad (-shift)) ∪ bad (shift + shift) := by
    filter_upwards [hshift] with base hbase hmem
    by_contra hout
    have hshifted : ∀ {offset}, base ∉ bad offset → offset + base ∈ compact :=
      fun h ↦ not_not.mp fun hmiss ↦ h ⟨hmem, hmiss⟩
    apply hbase
    change base ∈ support ∧ shift + base ∈ support ∧
      reflect base (shift + base) ∈ support ∧
      reflect (shift + base) base ∈ support
    refine ⟨hsub hmem, hsub ?_, hsub ?_, hsub ?_⟩
    · exact hshifted (fun h ↦ hout (Or.inl (Or.inl h)))
    · rw [show reflect base (shift + base) = (shift + shift) + base by
        unfold reflect; abel]
      exact hshifted (fun h ↦ hout (Or.inr h))
    · rw [show reflect (shift + base) base = -shift + base by
        unfold reflect; abel]
      exact hshifted (fun h ↦ hout (Or.inl (Or.inr h)))
  have hle := measure_mono_ae (μ := haar) hcover
  exact hbudget.not_ge <| calc
    haar compact ≤ haar ((bad shift ∪ bad (-shift)) ∪ bad (shift + shift)) := hle
    _ ≤ (haar (bad shift) + haar (bad (-shift))) + haar (bad (shift + shift)) :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ (ε + ε) + ε := add_le_add (add_le_add hsmall.1.le hsmall.2.1.le) hsmall.2.2.le
    _ = half + ε := by rw [hε]

/-- An atomless rank on a measurable type supplies increasing reference pairs
at almost every anchor of that type. Negating the rank gives decreasing pairs. -/
theorem ae_positive_reference_pairs (μ : Measure Group) [μ.IsAddHaarMeasure] [IsFiniteMeasure μ]
    {T : Set Group} (hT : MeasurableSet T) {rank : Group → ℝ} (hr : Measurable rank)
    (hfree : ∀ v, μ (T ∩ rank ⁻¹' {v}) = 0) :
    ∀ᵐ s ∂μ, s ∈ T → 0 < μ {l | l ∈ T ∧ reflect s l ∈ T ∧ rank l < rank (reflect s l)} := by
  classical
  let RE (p : Group × Group) := reflect p.1 p.2
  have hRE : Measurable RE := by dsimp [RE, reflect]; fun_prop
  let event := {p : Group × Group | p.2 ∈ T ∧ RE p ∈ T ∧ rank p.2 < rank (RE p)}
  have hev : MeasurableSet event :=
    (hT.preimage measurable_snd).inter ((hT.preimage hRE).inter
      (measurableSet_lt (hr.comp measurable_snd) (hr.comp hRE)))
  let bad := {s : Group | s ∈ T ∧ μ (Prod.mk s ⁻¹' event) = 0}
  have hbad : MeasurableSet bad :=
    hT.inter ((measurable_measure_prodMk_left hev) (measurableSet_singleton 0))
  suffices hz : μ bad = 0 by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with s hs hsT
    exact pos_iff_ne_zero.mpr fun h ↦ hs ⟨hsT,h⟩
  by_contra hn
  have hfour := measure_pos_prod_reflect μ hbad (pos_iff_ne_zero.mpr hn)
  have havoid : ∀ᵐ p ∂μ.prod μ, p.1 ∈ bad → p ∉ event := by
    rw [Measure.ae_prod_iff_ae_ae]
    · exact Eventually.of_forall fun s ↦ by
        by_cases hs : s ∈ bad
        · exact (measure_eq_zero_iff_ae_notMem.mp hs.2).mono (fun _ h _ ↦ h)
        · exact Eventually.of_forall (fun _ h ↦ (hs h).elim)
    · simp only [imp_iff_not_or]
      exact (hbad.preimage measurable_fst).compl.union hev.compl
  have hne : ∀ᵐ p ∂μ.prod μ, p.2 ∈ T → rank p.2 ≠ rank p.1 := by
    rw [Measure.ae_prod_iff_ae_ae]
    · refine Eventually.of_forall fun x ↦ ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hfree (rank x))] with y hy hyt heq
      exact hy ⟨hyt,heq⟩
    · simp only [imp_iff_not_or]
      exact (hT.preimage measurable_snd).compl.union
        (measurableSet_eq_fun (hr.comp measurable_snd) (hr.comp measurable_fst)).compl
  let swap : Group × Group → Group × Group := Prod.swap
  have hs : MeasurePreserving swap (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  have href := hs.comp (measurePreserving_prod_reflect μ)
  have hback := href.comp hs
  apply hfour.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [href.quasiMeasurePreserving.ae havoid, hback.quasiMeasurePreserving.ae havoid,
    hne] with p hf hb hn h
  obtain ⟨hx,hy,hxy,hyx⟩ := h
  have h₁ : rank p.1 ≤ rank p.2 := by
    by_contra! hlt
    apply hf hxy
    change p.2 ∈ T ∧ reflect (reflect p.1 p.2) p.2 ∈ T ∧
      rank p.2 < rank (reflect (reflect p.1 p.2) p.2)
    rw [show reflect (reflect p.1 p.2) p.2 = p.1 by delta reflect; abel]
    exact ⟨hy.1, hx.1, hlt⟩
  have h₂ : rank p.2 ≤ rank p.1 := by
    by_contra! hlt
    apply hb hyx
    change p.1 ∈ T ∧ reflect (reflect p.2 p.1) p.1 ∈ T ∧
      rank p.1 < rank (reflect (reflect p.2 p.1) p.1)
    rw [show reflect (reflect p.2 p.1) p.1 = p.2 by delta reflect; abel]
    exact ⟨hx.1, hy.1, hlt⟩
  exact hn hy.1 (le_antisymm h₂ h₁)

end
end Submission.Obl.E197__two_common_ranks_null_on_wide_bands
