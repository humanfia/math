/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/TaggedNarrowMenu.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/TaggedNarrowMenu.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.TaggedEntryCells

/-! Measured narrow-strip sources with the original intercept tags retained. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set

noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I]

structure EntryStateNarrowMenu (μ : Measure Ω) (state : Ω → I) (V : Ω → Plane)
    (δ : ℝ) (fraction : ENNReal) where
  normal : I → Plane
  offset : I → ℝ
  unit : ∀ i, ‖normal i‖ = 1
  heavy : ∀ i, i ∉ entryStateBroadCodes μ state V δ fraction →
    fraction*entryStateLaw μ state i univ ≤ entryStateLaw μ state i
      (V ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip (normal i) (offset i) δ)

theorem exists_entryState_narrow_menu (μ : Measure Ω) (state : Ω → I) (V : Ω → Plane)
    (δ : ℝ) (fraction : ENNReal) : Nonempty (EntryStateNarrowMenu μ state V δ fraction) := by
  classical
  have hmenu (i : I) : ∃ n : Plane, ‖n‖ = 1 ∧ ∃ c : ℝ,
      i ∉ entryStateBroadCodes μ state V δ fraction →
      fraction*entryStateLaw μ state i univ ≤
        entryStateLaw μ state i (V ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip n c δ) := by
    by_cases hi : i ∈ entryStateBroadCodes μ state V δ fraction
    · exact ⟨PiLp.single 2 0 1,by simp [PiLp.norm_single],0,fun h => False.elim (h hi)⟩
    by_cases hm : entryStateLaw μ state i univ = 0
    · refine ⟨PiLp.single 2 0 1,by simp [PiLp.norm_single],0,?_⟩
      intro _
      simp only [hm,mul_zero,zero_le]
    · obtain ⟨n,hn,c,hc⟩ := entryState_narrow_strip μ state V δ fraction i hi hm
      exact ⟨n,hn,c,fun _ => hc.le⟩
  choose n hn c hc using hmenu
  exact ⟨⟨n,c,hn,hc⟩⟩

def EntryStateNarrowMenu.captured {μ : Measure Ω} {state : Ω → I} {V : Ω → Plane}
    {δ : ℝ} {fraction : ENNReal} (menu : EntryStateNarrowMenu μ state V δ fraction) : Set Ω :=
  {z | state z ∉ entryStateBroadCodes μ state V δ fraction ∧
    V z ∈ Submission.Lib.K4VelocityStrips.affineStrip (menu.normal (state z)) (menu.offset (state z)) δ}

theorem EntryStateNarrowMenu.measurableSet_captured {μ : Measure Ω} {state : Ω → I}
    {V : Ω → Plane} {δ : ℝ} {fraction : ENNReal} (menu : EntryStateNarrowMenu μ state V δ fraction)
    (hs : Measurable state) (hV : Measurable V) : MeasurableSet menu.captured := by
  have hn := (measurable_of_countable menu.normal).comp hs
  have ho := (measurable_of_countable menu.offset).comp hs
  exact (measurableSet_entryStateBroadSet μ hs V δ fraction).compl.inter
    (measurableSet_le ((hV.inner hn).sub ho).abs measurable_const)

/-- All original tags are kept in the conditional laws. Their actual
strip capture is summed with no tag-count or cell-count factor. -/
theorem EntryStateNarrowMenu.capture_mass {μ : Measure Ω} {state : Ω → I}
    {V : Ω → Plane} {δ : ℝ} {fraction : ENNReal} (menu : EntryStateNarrowMenu μ state V δ fraction)
    (hs : Measurable state) (hV : Measurable V) :
    fraction*μ (entryStateBroadSet μ state V δ fraction)ᶜ ≤ μ menu.captured := by
  classical
  let L := (entryStateBroadCodes μ state V δ fraction)ᶜ
  have hsum (ξ : Measure Ω) : (∑' i : L,ξ (state ⁻¹' {i.1})) = ξ (state ⁻¹' L) :=
    tsum_measure_preimage_singleton (Set.to_countable L)
      (fun i _ => hs (measurableSet_singleton i))
  have hfloor (i : L) : fraction*μ (state ⁻¹' {i.1}) ≤
      (μ.restrict menu.captured) (state ⁻¹' {i.1}) := by
    have hi : i.1 ∉ entryStateBroadCodes μ state V δ fraction := i.2
    have hh := menu.heavy i.1 hi
    have hstrip := (Submission.Lib.K4VelocityStrips.measurableSet_affineStrip
      (menu.normal i.1) (menu.offset i.1) δ).preimage hV
    rw [entryStateLaw,Measure.restrict_apply hstrip,Measure.restrict_apply_univ] at hh
    rw [Measure.restrict_apply (hs (measurableSet_singleton i.1))]
    convert hh using 1
    congr 1
    ext z
    by_cases hz : state z = i.1
    · simp [EntryStateNarrowMenu.captured,hz,hi]
    · simp [EntryStateNarrowMenu.captured,hz]
  have hsub : menu.captured ⊆ state ⁻¹' L := fun z hz => hz.1
  calc
    _ = fraction*μ (state ⁻¹' L) := rfl
    _ = ∑' i : L,fraction*μ (state ⁻¹' {i.1}) := by rw [ENNReal.tsum_mul_left,hsum]
    _ ≤ ∑' i : L,(μ.restrict menu.captured) (state ⁻¹' {i.1}) := ENNReal.tsum_le_tsum hfloor
    _ = (μ.restrict menu.captured) (state ⁻¹' L) := hsum _
    _ = μ menu.captured := by
      rw [Measure.restrict_apply (hs (Set.to_countable L).measurableSet),inter_eq_right.mpr hsub]

theorem entryState_broad_or_narrow_source (μ : Measure Ω) [IsFiniteMeasure μ]
    (state : Ω → I) (hs : Measurable state) (V : Ω → Plane) (hV : Measurable V)
    (δ : ℝ) (fraction : ENNReal) :
    ∃ menu : EntryStateNarrowMenu μ state V δ fraction,
      μ univ/2 ≤ μ (entryStateBroadSet μ state V δ fraction) ∨
        fraction*(μ univ/2) ≤ μ menu.captured := by
  obtain ⟨menu⟩ := exists_entryState_narrow_menu μ state V δ fraction
  refine ⟨menu,?_⟩
  by_cases h : μ univ/2 ≤ μ (entryStateBroadSet μ state V δ fraction)
  · exact Or.inl h
  · right
    have hB : μ (entryStateBroadSet μ state V δ fraction) ≤ μ univ/2 := (lt_of_not_ge h).le
    have htop : μ univ/2 ≠ ⊤ := ne_of_lt (ENNReal.half_le_self.trans_lt (measure_lt_top μ univ))
    have hcomp : μ univ/2 ≤ μ (entryStateBroadSet μ state V δ fraction)ᶜ := by
      apply ENNReal.le_of_add_le_add_left htop
      calc
        μ univ/2+μ univ/2 = μ univ := ENNReal.add_halves _
        _ = μ (entryStateBroadSet μ state V δ fraction)+μ (entryStateBroadSet μ state V δ fraction)ᶜ :=
          (measure_add_measure_compl (measurableSet_entryStateBroadSet μ hs V δ fraction)).symm
        _ ≤ _ := add_le_add hB le_rfl
    exact (mul_le_mul' le_rfl hcomp).trans (menu.capture_mass hs hV)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
