import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionSpectra
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionFixedTests
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionIntegralEstimate
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionSampleLimit
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ContinuousMapDense
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.HaarReflection
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Metrizable.Basic

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/ProgressionLimit.lean`. -/

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter _root_.MeasureTheory _root_.MeasureTheory.Measure
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Topology

namespace Erdos197

private theorem norm_real_le_one_of_mem_Icc {value : ℝ} (hvalue : value ∈ Icc 0 1) :
    ‖value‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg hvalue.1]
  exact hvalue.2

private theorem integrable_of_ae_support_in_compact {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {base : Measure X}
    [IsLocallyFiniteMeasure base] {density : X → ℝ} (hdensity : Measurable density)
    (hbound : ∀ point, ‖density point‖ ≤ 1) {band : Set X} (hcompact : IsCompact band)
    (hband : MeasurableSet band) (hsupport : ∀ᵐ point ∂base, density point ≠ 0 → point ∈ band) :
    Integrable density base := by
  have hdom : Integrable (band.indicator (fun _ ↦ (1 : ℝ))) base :=
    (integrableOn_const hcompact.measure_lt_top.ne).integrable_indicator hband
  apply hdom.mono' hdensity.aestronglyMeasurable
  filter_upwards [hsupport] with point hp
  by_cases hin : point ∈ band
  · simpa only [indicator_of_mem hin] using hbound point
  · have hz : density point = 0 := not_not.mp (mt hp hin)
    simp only [hz, norm_zero, indicator_of_notMem hin, le_refl]

theorem tendsto_progressionCount_integral_of_positiveBand {Label : Type*}
    (scale : ℕ → ℝ) (hscale : ∀ index, 0 < scale index)
    (hdiverge : Tendsto scale atTop atTop) (subsequence : ℕ → ℕ)
    (hsubsequence : StrictMono subsequence) (frequency : ℕ → PhaseProduct)
    (group : AddSubgroup PhaseProduct) (hclosed : IsClosed (group : Set PhaseProduct))
    (haar : Measure PhaseProduct) [IsProbabilityMeasure haar]
    (hhaar : ∀ᵐ phase ∂haar, phase ∈ group)
    (hinvariant : ∀ phase ∈ group, Measure.map (fun value ↦ phase + value) haar = haar)
    (label : ℕ → Label → ℤ → ℝ) (hweight : ∀ index tag entry, label index tag entry ∈ Icc 0 1)
    (hband : ∀ tag, ∃ lower upper : ℝ, 0 < lower ∧ lower < upper ∧
      ∀ index entry, label index tag entry ≠ 0 → (entry : ℝ) / scale index ∈ Icc lower upper)
    (density : Label → ℝ × PhaseProduct → ℝ)
    (hdensity : ∀ tag, Measurable (density tag) ∧ ∀ point, density tag point ∈ Icc 0 1)
    (hbase : ∀ (test : ℝ × PhaseProduct → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry : ℤ, if 0 < entry then
        test (phaseSample (scale (subsequence index)) (frequency index) entry) else 0) /
          scale (subsequence index)) atTop
        (𝓝 (∫ point, test point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar)))
    (hweak : ∀ tag (test : ℝ × PhaseProduct → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry : ℤ, label (subsequence index) tag entry *
        test (phaseSample (scale (subsequence index)) (frequency index) entry)) /
          scale (subsequence index)) atTop
        (𝓝 (∫ point, density tag point * test point ∂(volume : Measure ℝ).prod haar)))
    (hretain : ∀ (length : ℕ), 0 < length → ∀ (tag : Label) (rank : ℕ),
      ∃ (character : ℕ →₀ ℤ) (drift : ℝ), ∀ index,
        progressionSpectralSeed scale label length tag rank (subsequence index) =
          phaseCharacter character (frequency index) +
            ((drift / scale (subsequence index) : ℝ) : AddCircle (1 : ℝ))) :
    ∀ first middle last,
      let base := (volume : Measure ℝ).prod haar
      Tendsto (fun index ↦ progressionCount (scale (subsequence index))
        (label (subsequence index) first) (label (subsequence index) middle)
        (label (subsequence index) last)) atTop
        (𝓝 (∫ pair, density first pair.1 * density middle pair.2 *
          density last (progressionReflection pair.1 pair.2) ∂base.prod base)) := by
  classical
  intro first middle last
  let base := (volume : Measure ℝ).prod haar
  let : base.Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ((volume : Measure ℝ).prod haar)
  let samples := scale ∘ subsequence
  let weight := label ∘ subsequence
  let sample := fun index ↦ phaseSample (samples index) (frequency index)
  have hs (index : ℕ) : 0 < samples index := hscale (subsequence index)
  have ht : Tendsto samples atTop atTop := hdiverge.comp hsubsequence.tendsto_atTop
  choose lower upper hlower hlu hsupport using hband
  let bound := max (upper first) (max (upper middle) (upper last)) + 1
  obtain ⟨length, hlength⟩ := exists_nat_gt (max 1 (4 * bound))
  have hquarter : 4 * bound < (length : ℝ) := (le_max_right _ _).trans_lt hlength
  have hlong : 1 < (length : ℝ) := (le_max_left _ _).trans_lt hlength
  have hpositive : 0 < length := by exact_mod_cast (zero_lt_one.trans hlong)
  have hmax : upper first ≤ max (upper first) (max (upper middle) (upper last)) :=
    le_max_left _ _
  have hupperPos : 0 < upper first := (hlower first).trans (hlu first)
  have hboundLarge : 1 < bound := by
    dsimp only [bound]
    linarith only [hmax, hupperPos]
  let modulus := fun index ↦ progressionModulus length (samples index)
  let cap := (length : ℝ) + 1
  have hcap : 0 < cap := by dsimp [cap]; linarith
  have hratio : ∀ᶠ index in atTop, (modulus index : ℝ) / samples index ∈ Icc 1 cap := by
    have hlim := tendsto_progressionModulus_div length hs ht
    exact ((hlim.eventually (lt_mem_nhds hlong)).and
      (hlim.eventually (gt_mem_nhds (show (length : ℝ) < cap by dsimp [cap]; linarith)))).mono
      fun _ hi ↦ ⟨hi.1.le, hi.2.le⟩
  have hdensitySupport (tag : Label) : ∀ᵐ point ∂base,
      density tag point ≠ 0 → point.1 ∈ Icc (lower tag) (upper tag) :=
    ae_support_subset_Icc_of_tendsto_phaseSample haar frequency (fun index ↦ weight index tag)
      (fun index ↦ hsupport tag (subsequence index)) (hdensity tag).1 (hdensity tag).2 (hweak tag)
  have hint (tag : Label) : Integrable (density tag) base :=
    integrable_of_ae_support_in_compact (hdensity tag).1
      (fun point ↦ norm_real_le_one_of_mem_Icc ((hdensity tag).2 point))
      (isCompact_Icc.prod isCompact_univ) (measurableSet_Icc.prod MeasurableSet.univ)
      ((hdensitySupport tag).mono fun _ hp hne ↦ ⟨hp hne, mem_univ _⟩)
  have hpreserve : ∀ᵐ mid ∂base,
      MeasurePreserving (fun start ↦ progressionReflection start mid) base base := by
    have hsnd : ∀ᵐ point ∂base, point.2 ∈ group :=
      (quasiMeasurePreserving_snd (μ := volume)).ae hhaar
    filter_upwards [hsnd] with mid hmid
    exact (Measure.measurePreserving_sub_left (volume : Measure ℝ) (mid.1 + mid.1)).prod
      (Measure.measurePreserving_sub_left_of_ae_mem group hclosed haar hhaar hinvariant
        (mid.2 + mid.2) (group.add_mem hmid hmid))
  let corr := fun (firstWeight middleWeight lastWeight : ℝ × PhaseProduct → ℝ) ↦
    ∫ pair, firstWeight pair.1 * middleWeight pair.2 *
      lastWeight (progressionReflection pair.1 pair.2) ∂base.prod base
  change Tendsto _ atTop (𝓝 (corr (density first) (density middle) (density last)))
  apply Metric.tendsto_atTop.mpr
  intro error herror
  let mass := fun tag ↦ ∫ point, ‖density tag point‖ ∂base
  let budget := 5 * cap ^ 2 + mass first + 2 * mass middle + 3
  have hmassFirst : 0 ≤ mass first := integral_nonneg fun _ ↦ norm_nonneg _
  have hmassMiddle : 0 ≤ mass middle := integral_nonneg fun _ ↦ norm_nonneg _
  have hbudget : 0 < budget := by dsimp only [budget]; positivity
  let tolerance := min (1 : ℝ) (error / (3 * budget))
  have htol : 0 < tolerance := lt_min zero_lt_one (by positivity)
  have htolOne : tolerance ≤ 1 := min_le_left _ _
  have htolError : tolerance * budget ≤ error / 3 := by
    have hle := (le_div_iff₀ (show 0 < 3 * budget by positivity)).mp
      (min_le_right (1 : ℝ) (error / (3 * budget)))
    linarith
  let tags : Set Label := {first, middle, last}
  have hupper (tag : Label) (htag : tag ∈ tags) : upper tag < bound := by
    dsimp only [tags] at htag
    have hle : upper tag ≤ max (upper first) (max (upper middle) (upper last)) := by
      simp only [mem_insert_iff, mem_singleton_iff] at htag
      rcases htag with rfl | rfl | rfl
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    dsimp [bound]
    linarith
  have hex (tag : tags) : ∃ approx : ℝ × PhaseProduct → ℝ,
      Continuous approx ∧ HasCompactSupport approx ∧
      Function.support approx ⊆ Ioo 0 bound ×ˢ univ ∧ (∀ point, approx point ∈ Icc 0 1) ∧
      (∫ point, ‖density tag point - approx point‖ ∂base) ≤ tolerance := by
    refine Integrable.exists_hasCompactSupport_integral_sub_le_of_ae_support_subset (hint tag)
      (band := Icc (lower tag) (upper tag) ×ˢ univ)
      (ae_of_all _ (hdensity tag).2) (isCompact_Icc.prod isCompact_univ)
      (isOpen_Ioo.prod isOpen_univ) ?_ ?_ htol
    · intro point hp
      exact ⟨⟨(hlower tag).trans_le hp.1.1, hp.1.2.trans_lt (hupper tag tag.prop)⟩, hp.2⟩
    · filter_upwards [hdensitySupport tag] with point hp
      exact fun hne ↦ ⟨hp hne, mem_univ _⟩
  choose approx hcont hcompact haSupport haBound haError using hex
  let firstTag : tags := ⟨first, by simp [tags]⟩
  let middleTag : tags := ⟨middle, by simp [tags]⟩
  let lastTag : tags := ⟨last, by simp [tags]⟩
  let original (tag : tags) (index : ℕ) := weight index tag
  let sampled (tag : tags) (index : ℕ) := approx tag ∘ sample index
  let cyclic (w : ℕ → ℤ → ℝ) (index : ℕ) (entry : ZMod (modulus index)) : ℂ :=
    w index entry.val
  have hnonwrap {index : ℕ} {entry : ℤ} (he : (entry : ℝ) / samples index ∈ Icc 0 bound) :
      0 ≤ entry ∧ 4 * entry < modulus index :=
    ⟨by
      have hnonneg := (le_div_iff₀ (hs index)).mp he.1
      rw [zero_mul] at hnonneg
      exact_mod_cast hnonneg,
      four_mul_lt_progressionModulus (hs index) hquarter he.2⟩
  have hwrap (tag : tags) (index entry) (hne : original tag index entry ≠ 0) :
      0 ≤ entry ∧ 4 * entry < modulus index := by
    have he := hsupport tag (subsequence index) entry hne
    exact hnonwrap ⟨(hlower tag).le.trans he.1, he.2.trans (hupper tag tag.prop).le⟩
  have hawrap (tag : tags) (index entry) (hne : sampled tag index entry ≠ 0) :
      0 ≤ entry ∧ 4 * entry < modulus index := by
    have he := (haSupport tag hne).1
    exact hnonwrap ⟨he.1.le, he.2.le⟩
  have hwrapRange {index : ℕ} {entry : ℤ} (he : 0 ≤ entry ∧ 4 * entry < modulus index) :
      0 ≤ entry ∧ entry < modulus index := ⟨he.1, by omega⟩
  have hfourier (tag : tags) : ∀ᶠ index in atTop, ∀ mode : ZMod (modulus index),
      ‖ZMod.normalizedDft (cyclic (original tag) index) mode -
        ZMod.normalizedDft (cyclic (sampled tag) index) mode‖ ≤ tolerance := by
    refine eventually_norm_normalizedDft_sub_le_of_ranked hs frequency (cyclic (original tag))
      (fun index entry ↦ ?_) (hcont tag) (haBound tag) hcap htol hratio ?_ ?_
    · rw [Complex.norm_real]
      exact norm_real_le_one_of_mem_Icc (hweight _ _ _)
    · intro rank
      obtain ⟨character, drift, hret⟩ := hretain length hpositive tag rank
      refine ⟨character, drift, fun index hrank ↦ ?_⟩
      have hrank' : rank < progressionModulus length (scale (subsequence index)) := hrank
      change ZMod.toAddCircle (ZMod.rankedDftFrequency
        (fun entry : ZMod (progressionModulus length (scale (subsequence index))) ↦
          (label (subsequence index) tag entry.val : ℂ)) ⟨rank, hrank'⟩) =
        phaseCharacter character (frequency index) +
          ((drift / scale (subsequence index) : ℝ) : AddCircle (1 : ℝ))
      simpa only [progressionSpectralSeed, dite_eq_left hrank'] using hret index
    · intro character drift
      have hsmall : (∫ point, ‖density tag point - approx tag point‖ ∂base) / length <
          tolerance / 2 := by
        rw [div_lt_iff₀ (show (0 : ℝ) < length by exact_mod_cast hpositive)]
        refine (haError tag).trans_lt ?_
        have hlarge : (2 : ℝ) < length := by linarith only [hboundLarge, hquarter]
        nlinarith
      exact eventually_norm_phaseTestAverage_sub_le_of_integral hs ht frequency haar
        (original tag) (fun index ↦ hsupport tag (subsequence index)) (density tag) (approx tag)
        (hdensity tag).1 (fun point ↦ norm_real_le_one_of_mem_Icc ((hdensity tag).2 point))
        (hdensitySupport tag) (hint tag) (hweak tag) hbase (hcont tag) (hcompact tag)
        hpositive
        (fun _ hne ↦ (haSupport tag hne).1.1)
        (fun index entry hne ↦ hwrapRange (hwrap tag index entry hne))
        (fun index entry hne ↦ hwrapRange (hawrap tag index entry hne)) hsmall character drift
  have happroxLimit := tendsto_progressionCount_phaseSample_of_tendsto_sum haar hs frequency hbase
    (approx firstTag) (approx middleTag) (approx lastTag)
    (fun _ hm ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with rfl | rfl | rfl <;> apply hcont)
    (fun _ hm ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with rfl | rfl | rfl <;> apply haBound)
    (fun _ hm ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with rfl | rfl <;> apply hcompact)
    (bound := bound) (fun _ hm point hne ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with rfl | rfl <;> exact (haSupport _ hne).1)
  have haInt (tag : tags) : Integrable (approx tag) base :=
    (hcont tag).integrable_of_hasCompactSupport (hcompact tag)
  have haMass (tag : tags) : (∫ point, ‖approx tag point‖ ∂base) ≤ mass tag + tolerance := by
    have hdelta : Integrable (fun point ↦ ‖density tag point - approx tag point‖) base :=
      ((hint tag).sub (haInt tag)).norm
    have hle := integral_mono_ae (haInt tag).norm
      ((hint tag).norm.add hdelta) (ae_of_all _ fun point ↦
        norm_le_norm_add_norm_sub (density tag point) (approx tag point))
    rw [integral_add' (hint tag).norm hdelta] at hle
    exact hle.trans (add_le_add_right (haError tag) _)
  have hintErr := abs_integral_sub_progressionReflection_le (base := base)
    (density first) (density middle) (density last)
    (approx firstTag) (approx middleTag) (approx lastTag)
    (fun _ hm ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact (hdensity _).1 | exact (hcont _).measurable)
    (fun _ hm ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | apply hint | apply haInt)
    (fun _ hm point ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact norm_real_le_one_of_mem_Icc (by first | apply (hdensity _).2 | apply haBound))
    hpreserve
  have htripleError : dist (corr (approx firstTag) (approx middleTag) (approx lastTag))
      (corr (density first) (density middle) (density last)) ≤ error / 3 := by
    rw [dist_comm, Real.dist_eq]
    refine hintErr.trans ?_
    have hfirstMass := haMass firstTag
    have hmiddleMass := haMass middleTag
    change _ ≤ mass first + tolerance at hfirstMass
    change _ ≤ mass middle + tolerance at hmiddleMass
    have h₁ := mul_le_mul_of_nonneg_right (haError firstTag) hmassMiddle
    have h₂ := mul_le_mul (hfirstMass.trans (add_le_add_right htolOne _)) (haError middleTag)
      (integral_nonneg fun _ ↦ norm_nonneg _) (by linarith : 0 ≤ mass first + 1)
    have h₃ := mul_le_mul (haError lastTag) (hmiddleMass.trans (add_le_add_right htolOne _))
      (integral_nonneg fun _ ↦ norm_nonneg _) htol.le
    have h₄ : 0 ≤ tolerance * (5 * cap ^ 2) := by positivity
    dsimp only [budget] at htolError
    nlinarith only [h₁, h₂, h₃, h₄, htolError, htol.le]
  have hnear := (Metric.tendsto_atTop.mp happroxLimit) (error / 3) (by positivity)
  have heventual := (hfourier firstTag).and <|
    (hfourier middleTag).and ((hfourier lastTag).and hratio)
  obtain ⟨start, hstart⟩ := eventually_atTop.mp heventual
  obtain ⟨startApprox, hstartApprox⟩ := hnear
  refine ⟨max start startApprox, fun index hi ↦ ?_⟩
  obtain ⟨hf, hm, hl, hratioIndex⟩ := hstart index ((le_max_left _ _).trans hi)
  let integralApprox := corr (approx firstTag) (approx middleTag) (approx lastTag)
  let countApprox := progressionCount (samples index) (sampled firstTag index)
    (sampled middleTag index) (sampled lastTag index)
  have hclose : dist countApprox integralApprox < error / 3 :=
    hstartApprox index ((le_max_right _ _).trans hi)
  have hdiscrete : dist (progressionCount (samples index) (original firstTag index)
      (original middleTag index) (original lastTag index)) countApprox ≤ error / 3 := by
    have hbridge := progressionCount_eq_progressionAverage
      (modulus := modulus index) (samples index)
      (original firstTag index) (original middleTag index) (original lastTag index) (fun _ hm ↦ by
        simp only [mem_insert_iff, mem_singleton_iff] at hm
        rcases hm with rfl | rfl | rfl <;> apply hwrap)
    have habridge := progressionCount_eq_progressionAverage
      (modulus := modulus index) (samples index)
      (sampled firstTag index) (sampled middleTag index) (sampled lastTag index) (fun _ hm ↦ by
        simp only [mem_insert_iff, mem_singleton_iff] at hm
        rcases hm with rfl | rfl | rfl <;> apply hawrap)
    have hdiff := ZMod.norm_progressionAverage_sub_le
      (cyclic (original firstTag) index) (cyclic (original middleTag) index)
      (cyclic (original lastTag) index) (cyclic (sampled firstTag) index)
      (cyclic (sampled middleTag) index) (cyclic (sampled lastTag) index) (fun _ hw entry ↦ by
        simp only [mem_insert_iff, mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [cyclic]
        all_goals rw [Complex.norm_real]
        all_goals apply norm_real_le_one_of_mem_Icc
        all_goals first | apply hweight | apply haBound) tolerance tolerance tolerance hf hm hl
    rw [Real.dist_eq, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
    dsimp only [countApprox]
    rw [hbridge, habridge, ← mul_sub, norm_mul, norm_pow, norm_div, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs index)]
    have hsqrt : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hmul := mul_le_mul_of_nonneg_right hsqrt htol.le
    have hnorm := hdiff.trans (show _ ≤ 5 * tolerance by linarith)
    have hratioSq : ((modulus index : ℝ) / samples index) ^ 2 ≤ cap ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (hs index).le) hratioIndex.2 2
    have hboundErr := mul_le_mul hratioSq hnorm (norm_nonneg _) (sq_nonneg cap)
    dsimp only [budget] at htolError
    have hle : cap ^ 2 * (5 * tolerance) ≤
        tolerance * (5 * cap ^ 2 + mass first + 2 * mass middle + 3) := by
      nlinarith only [mul_nonneg htol.le hmassFirst, mul_nonneg htol.le hmassMiddle, htol.le]
    exact hboundErr.trans (hle.trans htolError)
  change dist (progressionCount (samples index) (original firstTag index) (original middleTag index)
    (original lastTag index)) (corr (density first) (density middle) (density last)) < error
  apply (dist_triangle _ countApprox _).trans_lt
  have htriangle := dist_triangle countApprox integralApprox
    (corr (density first) (density middle) (density last))
  linarith only [htriangle, hdiscrete, hclose, htripleError]

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
