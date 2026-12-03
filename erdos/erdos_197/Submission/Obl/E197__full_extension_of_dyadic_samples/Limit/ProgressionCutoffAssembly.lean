module

public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionCutoffDensities
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.Topology.Algebra.Order.Field

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/ProgressionCutoffAssembly.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter _root_.MeasureTheory _root_.MeasureTheory.Measure
open Filter MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped Topology

namespace Erdos197

@[expose]
noncomputable def cutoffLabel {Label : Type*} (scale : ℕ → ℝ) (label : ℕ → Label → ℤ → ℝ)
    (cutoff : ℕ → ℝ) (index : ℕ) (tag : Label × Option ℕ) (entry : ℤ) : ℝ :=
  match tag.2 with
  | none => label index tag.1 entry
  | some cut => label index tag.1 entry * realCutoff (cutoff cut) ((entry : ℝ) / scale index)

theorem cutoffLabel_mem_Icc {Label : Type*} (scale : ℕ → ℝ) (label : ℕ → Label → ℤ → ℝ)
    (cutoff : ℕ → ℝ) (hweight : ∀ index tag entry, label index tag entry ∈ Icc 0 1)
    (index : ℕ) (tag : Label × Option ℕ) (entry : ℤ) :
    cutoffLabel scale label cutoff index tag entry ∈ Icc 0 1 := by
  obtain ⟨tag, _ | cut⟩ := tag
  · exact hweight index tag entry
  · obtain ⟨hlo, hhi⟩ := hweight index tag entry
    obtain ⟨hlo', hhi'⟩ := realCutoff_mem_Icc (cutoff cut) ((entry : ℝ) / scale index)
    exact ⟨mul_nonneg hlo hlo', (mul_le_of_le_one_right hlo hhi').trans hhi⟩

theorem cutoffLabel_mem_Ioc_of_ne_zero {Label : Type*} {scale : ℕ → ℝ}
    {label : ℕ → Label → ℤ → ℝ} {cutoff : ℕ → ℝ} (hcutoff : ∀ cut, 0 < cutoff cut)
    {tag : Label} {upper : ℝ}
    (hband : ∀ index entry, label index tag entry ≠ 0 →
      (entry : ℝ) / scale index ∈ Ioc 0 upper)
    {cut index : ℕ} {entry : ℤ}
    (hne : cutoffLabel scale label cutoff index (tag, some cut) entry ≠ 0) :
    (entry : ℝ) / scale index ∈ Ioc (cutoff cut / 2) upper := by
  change label index tag entry * realCutoff (cutoff cut) ((entry : ℝ) / scale index) ≠ 0 at hne
  exact ⟨lt_of_not_ge fun hle ↦ hne (by rw [realCutoff_eq_zero (hcutoff cut) hle, mul_zero]),
    (hband index entry fun hzero ↦ hne (by rw [hzero, zero_mul])).2⟩

theorem tendsto_progressionCount_integral_of_cutoffLabels {Label Phase : Type*}
    [TopologicalSpace Phase] [MeasurableSpace Phase] [BorelSpace Phase] [T2Space Phase]
    [CompactSpace Phase] [PseudoMetrizableSpace Phase] [SecondCountableTopology Phase]
    (haar : Measure Phase) [IsFiniteMeasure haar] (scale : ℕ → ℝ)
    (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop)
    (sample : ℕ → ℤ → Phase) (label : ℕ → Label → ℤ → ℝ)
    (hweight : ∀ index tag entry, label index tag entry ∈ Icc 0 1)
    (hband : ∀ tag, ∃ upper : ℝ, 0 < upper ∧ ∀ index entry, label index tag entry ≠ 0 →
      (entry : ℝ) / scale index ∈ Ioc 0 upper)
    {cutoff : ℕ → ℝ} (hcutoffPos : ∀ cut, 0 < cutoff cut) (hcutoff : Tendsto cutoff atTop (𝓝 0))
    (density : Label × Option ℕ → ℝ × Phase → ℝ)
    (hdensity : ∀ tag, Measurable (density tag) ∧ ∀ point, density tag point ∈ Icc 0 1)
    {reflect : (ℝ × Phase) × (ℝ × Phase) → ℝ × Phase}
    (hreflect : QuasiMeasurePreserving reflect
      (((volume : Measure ℝ).prod haar).prod ((volume : Measure ℝ).prod haar))
      ((volume : Measure ℝ).prod haar))
    (hweak : ∀ tag (test : ℝ × Phase → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry, cutoffLabel scale label cutoff index tag entry *
        test ((entry : ℝ) / scale index, sample index entry)) / scale index) atTop
        (𝓝 (∫ point, density tag point * test point ∂(volume : Measure ℝ).prod haar)))
    (hcount : ∀ cut first middle last,
      let tag := fun original : Label ↦ (original, some cut)
      let weight := fun index original ↦ cutoffLabel scale label cutoff index (tag original)
      let base := (volume : Measure ℝ).prod haar
      Tendsto (fun index ↦ progressionCount (scale index) (weight index first)
        (weight index middle) (weight index last)) atTop
        (𝓝 (∫ pair, density (tag first) pair.1 * density (tag middle) pair.2 *
          density (tag last) (reflect pair) ∂base.prod base))) :
    ∀ first middle last,
      let base := (volume : Measure ℝ).prod haar
      Tendsto (fun index ↦ progressionCount (scale index) (label index first)
        (label index middle) (label index last)) atTop
        (𝓝 (∫ pair, density (first, none) pair.1 * density (middle, none) pair.2 *
          density (last, none) (reflect pair) ∂base.prod base)) := by
  intro first middle last
  let base := (volume : Measure ℝ).prod haar
  let original := fun tag : Label ↦ density (tag, none)
  choose upper hupper hsupport using hband
  let bound := max (upper first) (max (upper middle) (upper last))
  have hboundPos : 0 < bound := (hupper first).trans_le (le_max_left _ _)
  have hbfirst : upper first ≤ bound := le_max_left _ _
  have hbmiddle : upper middle ≤ bound := (le_max_left _ _).trans (le_max_right _ _)
  have hblast : upper last ≤ bound := (le_max_right _ _).trans (le_max_right _ _)
  let band := Ioc (0 : ℝ) bound ×ˢ (univ : Set Phase)
  let supported := fun tag : Label ↦ band.indicator (original tag)
  have hbmeas : MeasurableSet band := measurableSet_Ioc.prod MeasurableSet.univ
  have hsMeas (tag : Label) : Measurable (supported tag) :=
    (hdensity (tag, none)).1.indicator hbmeas
  have hsBounds (tag : Label) (point : ℝ × Phase) : supported tag point ∈ Icc 0 1 := by
    by_cases hp : point ∈ band
    · rw [show supported tag point = original tag point from indicator_of_mem hp _]
      exact (hdensity (tag, none)).2 point
    · simp [supported, indicator_of_notMem hp]
  have hsSupport (tag : Label) (point : ℝ × Phase) (hne : supported tag point ≠ 0) :
      point.1 ∈ Ioc 0 bound := by
    by_contra hnot
    exact hne (indicator_of_notMem (fun (hp : point ∈ band) ↦ hnot hp.1) _)
  have hsAe {tag : Label} (hu : upper tag ≤ bound) : original tag =ᵐ[base] supported tag :=
    ae_eq_indicator_Ioc_of_tendsto_sum haar sample (fun index ↦ label index tag)
      (fun index entry hne ↦ ⟨(hsupport tag index entry hne).1,
        (hsupport tag index entry hne).2.trans hu⟩) (hdensity (tag, none)).1
      (hdensity (tag, none)).2 (hweak (tag, none))
  have hcAe (cut : ℕ) (tag : Label) : density (tag, some cut) =ᵐ[base]
      (fun point ↦ original tag point * realCutoff (cutoff cut) point.1) :=
    ae_eq_mul_realCutoff_of_tendsto_sum haar scale
      (fun index entry ↦ ((entry : ℝ) / scale index, sample index entry))
      (fun index ↦ label index tag) (cutoff cut) (hdensity (tag, none)).1
      (hdensity (tag, some cut)).1 (hdensity (tag, none)).2 (hdensity (tag, some cut)).2
      (hweak (tag, none)) (hweak (tag, some cut))
  have hca (cut : ℕ) {tag : Label} (hu : upper tag ≤ bound) : density (tag, some cut) =ᵐ[base]
      (fun point ↦ supported tag point * realCutoff (cutoff cut) point.1) :=
    (hcAe cut tag).trans ((hsAe hu).mono fun point hp ↦
      congrArg (· * realCutoff (cutoff cut) point.1) hp)
  have hprodAe {left center right left' center' right' : ℝ × Phase → ℝ}
      (hleft : left =ᵐ[base] left') (hcenter : center =ᵐ[base] center')
      (hright : right =ᵐ[base] right') :
      (∫ pair, left pair.1 * center pair.2 * right (reflect pair) ∂base.prod base) =
        ∫ pair, left' pair.1 * center' pair.2 * right' (reflect pair) ∂base.prod base := by
    apply integral_congr_ae
    filter_upwards [(quasiMeasurePreserving_fst (ν := base)).ae_eq_comp hleft,
      (quasiMeasurePreserving_snd (μ := base)).ae_eq_comp hcenter, hreflect.ae_eq_comp hright]
      with pair hleftEq hcenterEq hrightEq
    simp only [Function.comp_apply] at hleftEq hcenterEq hrightEq
    rw [hleftEq, hcenterEq, hrightEq]
  change Tendsto _ atTop (𝓝 (∫ pair, original first pair.1 * original middle pair.2 *
    original last (reflect pair) ∂base.prod base))
  rw [hprodAe (hsAe hbfirst) (hsAe hbmiddle) (hsAe hblast)]
  obtain ⟨start, hstart⟩ := eventually_atTop.mp (hcutoff.eventually (gt_mem_nhds hboundPos))
  let tail := fun cut : ℕ ↦ cutoff (cut + start)
  have htail : Tendsto tail atTop (𝓝 0) := hcutoff.comp (tendsto_add_atTop_nat start)
  have htagBounds : ∀ index, ∀ weight ∈
      ({label index first, label index middle, label index last} : Set (ℤ → ℝ)),
      ∀ entry, weight entry ∈ Icc 0 1 := by
    intro index weight hw entry
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    all_goals exact hweight index _ entry
  have htagSupport : ∀ index, ∀ weight ∈
      ({label index first, label index middle, label index last} : Set (ℤ → ℝ)),
      ∀ entry, weight entry ≠ 0 → (entry : ℝ) / scale index ∈ Ioc 0 bound := by
    intro index weight hw entry hn
    have hentry {tag : Label} (hu : upper tag ≤ bound) (hne : label index tag entry ≠ 0) :
        (entry : ℝ) / scale index ∈ Ioc 0 bound :=
      ⟨(hsupport tag index entry hne).1, (hsupport tag index entry hne).2.trans hu⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact hentry hbfirst hn
    · exact hentry hbmiddle hn
    · exact hentry hblast hn
  have hint := tendsto_integral_mul_realCutoff haar (supported first) (supported middle)
    (supported last) (upper := bound) (reflect := reflect)
    (by
      intro weight hw
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      all_goals exact hsMeas _)
    (by
      intro weight hw point
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      all_goals exact hsBounds _ point)
    (by
      intro weight hw point hne
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      all_goals exact hsSupport _ point hne)
    hreflect.aemeasurable (fun cut ↦ hcutoffPos (cut + start)) htail
  refine tendsto_progressionCount_of_mul_realCutoff hscale hdiverge (fun index ↦ label index first)
    (fun index ↦ label index middle) (fun index ↦ label index last) htagBounds htagSupport
    (cutoff := tail) (fun cut ↦ ⟨hcutoffPos _, hstart _ (Nat.le_add_left _ _)⟩) htail hint ?_
  intro cut
  have hlim := hcount (cut + start) first middle last
  dsimp only at hlim
  rw [hprodAe (hca (cut + start) hbfirst) (hca (cut + start) hbmiddle)
    (hca (cut + start) hblast)] at hlim
  exact hlim

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
