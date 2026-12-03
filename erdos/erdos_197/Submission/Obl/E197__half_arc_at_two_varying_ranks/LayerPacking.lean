import Submission.Lib.PhaseFibreGeometry
import Submission.Lib.LayerHalfArcs
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.RankSupport

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs Submission.Lib.PhaseFibreGeometry
open MeasureTheory Filter Function Set
open scoped ENNReal
noncomputable section

/-- Complementary weights whose two supports have mass at most one half
are indicators almost everywhere, and each support has mass one half. -/
private theorem saturate_support {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] (w : Bool → A → ℝ) (hw : ∀ c, Measurable (w c))
    (hn : ∀ c a, 0 ≤ w c a) (hsum : ∀ᵐ a ∂μ, w false a + w true a = 1)
    (hle : ∀ c, μ {a | 0 < w c a} ≤ 1 / 2) :
    μ {a | 0 < w false a} = 1 / 2 ∧
      ∀ᵐ a ∂μ, w false a = {a | 0 < w false a}.indicator (fun _ ↦ (1 : ℝ)) a := by
  let S (c : Bool) := {a | 0 < w c a}
  have hcover : S false ∪ S true =ᵐ[μ] univ := by
    apply Filter.Eventually.set_eq
    filter_upwards [hsum] with a ha
    change (0 < w false a ∨ 0 < w true a) ↔ True
    exact iff_true_intro (by by_contra! h; linarith)
  have hu : μ (S false ∪ S true) = 1 := (measure_congr hcover).trans measure_univ
  have hmeas (c : Bool) : MeasurableSet (S c) := measurableSet_lt measurable_const (hw c)
  have hadd := congrArg ENNReal.toReal (measure_union_add_inter (μ := μ) (S false) (hmeas true))
  simp only [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hu, ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top _ _), ENNReal.toReal_one] at hadd
  have hb (c : Bool) : (μ (S c)).toReal ≤ 1/2 := by
    have h := ENNReal.toReal_mono (by norm_num : (1/2 : ℝ≥0∞) ≠ ∞) (hle c)
    simpa only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] using h
  have hnon : 0 ≤ (μ (S false ∩ S true)).toReal := ENNReal.toReal_nonneg
  have hf : (μ (S false)).toReal = 1/2 := by linarith [hb false, hb true]
  have hi : (μ (S false ∩ S true)).toReal = 0 := by linarith [hb false, hb true]
  have hnull := ((ENNReal.toReal_eq_zero_iff _).mp hi).resolve_right (measure_ne_top _ _)
  constructor
  · change μ (S false) = _
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (S false)), hf]
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  · filter_upwards [hsum, measure_eq_zero_iff_ae_notMem.mp hnull] with a ha hdis
    by_cases h : 0 < w false a
    · rw [indicator_of_mem h]
      have h' : w true a ≤ 0 := le_of_not_gt (fun hp ↦ hdis ⟨h,hp⟩)
      linarith [hn true a]
    · rw [indicator_of_notMem h]
      exact le_antisymm (le_of_not_gt h) (hn false a)

private theorem mem_shifted_arc {z : AddCircle (1 : ℝ)} {b : ℝ} :
    z ∈ halfArc b ↔
      z - (b : AddCircle (1 : ℝ)) ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (0 : ℝ) (1/2) := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v-b, ⟨by linarith [hv.1], by linarith [hv.2]⟩, AddCircle.coe_sub _ _ _⟩
  · rintro ⟨v, hv, he⟩
    refine ⟨v+b, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
    rw [AddCircle.coe_add, he, sub_add_cancel]

/-- On one ordinary Haar coset, pack both rank supports, saturate their
bounds, and extend the resulting circle character back to the full phase torus. -/
theorem arc_of_fibre_reflection {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    (s : Phase) (x : ℝ) (a : Phase)
    [CompactSpace (ordinaryKernel m)] (μ : Measure (ordinaryKernel m))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (chart : MeasurePreserving (fun h : ordinaryKernel m ↦ a + h) μ (fibreLaw m s))
    (u : ℝ →+ ordinaryKernel m) (hu : Continuous u) (hd : DenseRange u)
    (r : Bool → ordinaryKernel m → ℝ) (hr : ∀ c, Measurable (r c))
    (hvar : ∀ c, ¬ ∃ v : ℝ, ∀ᵐ h : ordinaryKernel m ∂μ, 0 < weight m.law m.haar c (x,a+h) → r c h = v)
    (hreflect : ∀ c, ∀ᵐ h : ordinaryKernel m ∂μ, ∀ᵐ t ∂(volume : Measure ℝ).prod volume,
      let f := h + u t.1
      let g := h + u t.2
      let k := h + u (2*t.2-t.1)
      0 < weight m.law m.haar c (x,a+f) → 0 < weight m.law m.haar c (x,a+g) →
      0 < weight m.law m.haar c (x,a+k) → IsExtremalOrConstant (r c f) (r c g) (r c k))
    (hsum : ∀ᵐ h : ordinaryKernel m ∂μ, weight m.law m.haar false (x,a+h) + weight m.law m.haar true (x,a+h) = 1) :
    ∃ γ θ, NontrivialOnConnected m γ ∧ ArcAt m s x γ θ := by
  let : SecondCountableTopology (AddCircle (1 : ℝ)) := EMetric.secondCountable_of_sigmaCompact _
  let : SecondCountableTopology Phase := inferInstanceAs (SecondCountableTopology (ℕ → AddCircle (1 : ℝ)))
  let : SecondCountableTopology (ordinaryKernel m) := TopologicalSpace.Subtype.secondCountableTopology _
  let w (c : Bool) (h : ordinaryKernel m) := weight m.law m.haar c (x,a+h)
  let S (c : Bool) := {h | 0 < w c h}
  have hw (c : Bool) : Measurable (w c) := by
    exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.comp
      (measurable_const.prodMk (measurable_const.add measurable_subtype_coe))
  have hS c : MeasurableSet (S c) := measurableSet_lt measurable_const (hw c)
  have hn c : ¬ ∃ v : ℝ, ∀ᵐ h : ordinaryKernel m ∂μ.restrict (S c), r c h = v := by
    rintro ⟨v, hv⟩
    exact hvar c ⟨v, (ae_restrict_iff' (hS c)).mp hv⟩
  have hpack c := measure_le_half_of_ae_rank_reflection_on_flow μ u hu hd (hS c) (hr c)
    (hn c) (hreflect c)
  obtain ⟨hhalf, hweight⟩ := saturate_support μ w hw (fun _ _ ↦ ENNReal.toReal_nonneg) hsum
    (fun c ↦ (hpack c).1)
  obtain ⟨χ, b, _, hχ, hsurj, _, _, htile, _⟩ := (hpack false).2 hhalf
  obtain ⟨γ, hγ⟩ := exists_character_extension (ordinaryKernel m) (isClosed_ordinaryKernel hm) χ hχ
  let θ := characterValue γ a + (b : AddCircle (1 : ℝ))
  refine ⟨γ, θ, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := exists_ne (0 : AddCircle (1 : ℝ))
    obtain ⟨h, rfl⟩ := hsurj z
    exact ⟨⟨h, h.property.1⟩, mem_component_of_mem_ordinaryKernel hm h, (hγ h).trans_ne hz⟩
  · let arc := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (0 : ℝ) (1/2)
    change ∀ᵐ p ∂fibreLaw m s, weight m.law m.haar false (x,p) = arc.indicator (fun _ ↦ (1:ℝ)) (characterValue γ p - θ)
    have hemb : MeasurableEmbedding (fun h : ordinaryKernel m ↦ a + h) :=
      (MeasurableEquiv.addLeft a).measurableEmbedding.comp
        (MeasurableEmbedding.subtype_coe (isClosed_ordinaryKernel hm).measurableSet)
    rw [← chart.map_eq, hemb.ae_map_iff]
    filter_upwards [hweight, htile] with h hw0 ht
    have hangle : characterValue γ (a + (h : Phase)) - θ = χ h - (b : AddCircle (1 : ℝ)) := by
      change evalChar γ (a + (h : Phase)) - (evalChar γ a + _) = _
      rw [map_add, show evalChar γ (h : Phase) = χ h from hγ h]
      abel
    have hmem : h ∈ S false ↔ characterValue γ (a + (h : Phase)) - θ ∈ arc :=
      hangle.symm ▸ (ht.trans mem_shifted_arc)
    change w false h = _
    rw [hw0]
    by_cases hp : h ∈ S false
    · exact (indicator_of_mem hp _).trans (indicator_of_mem (hmem.mp hp) (fun _ ↦ (1:ℝ))).symm
    · exact (indicator_of_notMem hp _).trans (indicator_of_notMem (fun z ↦ hp (hmem.mpr z)) (fun _ ↦ (1:ℝ))).symm

end
end Submission.Obl.E197__half_arc_at_two_varying_ranks
