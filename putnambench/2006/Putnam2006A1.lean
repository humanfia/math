import Mathlib

open MeasureTheory
open scoped ENNReal

noncomputable abbrev putnam_2006_a1_solution : ℝ := 6 * Real.pi ^ 2
-- 6 * Real.pi ^ 2

private def putnam_2006_a1_region : Set (ℝ × ℝ × ℝ) :=
  {(x, y, z) : ℝ × ℝ × ℝ |
    (x ^ 2 + y ^ 2 + z ^ 2 + 8) ^ 2 ≤ 36 * (x ^ 2 + y ^ 2)}

private def putnam_2006_a1_region_assoc : Set ((ℝ × ℝ) × ℝ) :=
  {p : (ℝ × ℝ) × ℝ |
    (p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 + 8) ^ 2 ≤
      36 * (p.1.1 ^ 2 + p.1.2 ^ 2)}

private lemma putnam_2006_a1_volume_assoc :
    volume putnam_2006_a1_region = volume putnam_2006_a1_region_assoc := by
  have hmp :
      MeasurePreserving
        (MeasurableEquiv.prodAssoc : ((ℝ × ℝ) × ℝ) ≃ᵐ ℝ × ℝ × ℝ)
        (volume : Measure ((ℝ × ℝ) × ℝ))
        (volume : Measure (ℝ × ℝ × ℝ)) :=
    volume_preserving_prodAssoc
  rw [← hmp.measure_preimage_emb
    (MeasurableEquiv.prodAssoc : ((ℝ × ℝ) × ℝ) ≃ᵐ ℝ × ℝ × ℝ).measurableEmbedding
    putnam_2006_a1_region]
  rfl

private def putnam_2006_a1_section (q : ℝ × ℝ) : Set ℝ :=
  {z : ℝ | (q.1 ^ 2 + q.2 ^ 2 + z ^ 2 + 8) ^ 2 ≤
    36 * (q.1 ^ 2 + q.2 ^ 2)}

private lemma putnam_2006_a1_region_assoc_measurable :
    MeasurableSet putnam_2006_a1_region_assoc := by
  unfold putnam_2006_a1_region_assoc
  exact measurableSet_le (by fun_prop) (by fun_prop)

private lemma putnam_2006_a1_volume_assoc_lintegral :
    volume putnam_2006_a1_region_assoc =
      ∫⁻ q : ℝ × ℝ, volume (putnam_2006_a1_section q) := by
  rw [Measure.volume_eq_prod (ℝ × ℝ) ℝ]
  rw [Measure.prod_apply putnam_2006_a1_region_assoc_measurable]
  rfl

private lemma putnam_2006_a1_volume_assoc_polar :
    volume putnam_2006_a1_region_assoc =
      ∫⁻ p : ℝ × ℝ in polarCoord.target,
        ENNReal.ofReal p.1 * volume (putnam_2006_a1_section (polarCoord.symm p)) := by
  rw [putnam_2006_a1_volume_assoc_lintegral]
  exact (lintegral_comp_polarCoord_symm
    (fun q : ℝ × ℝ => volume (putnam_2006_a1_section q))).symm

private lemma putnam_2006_a1_sq_ineq_iff {r z : ℝ} (hr : 0 ≤ r) :
    ((r ^ 2 + z ^ 2 + 8) ^ 2 ≤ 36 * r ^ 2) ↔
      ((r - 3) ^ 2 + z ^ 2 ≤ 1) := by
  calc
    ((r ^ 2 + z ^ 2 + 8) ^ 2 ≤ 36 * r ^ 2)
        ↔ ((r ^ 2 + z ^ 2 + 8) ^ 2 ≤ (6 * r) ^ 2) := by ring_nf
    _ ↔ |r ^ 2 + z ^ 2 + 8| ≤ |6 * r| := by rw [sq_le_sq]
    _ ↔ r ^ 2 + z ^ 2 + 8 ≤ 6 * r := by
      rw [abs_of_nonneg (add_nonneg (add_nonneg (sq_nonneg r) (sq_nonneg z)) (by norm_num)),
        abs_of_nonneg (mul_nonneg (by norm_num) hr)]
    _ ↔ (r - 3) ^ 2 + z ^ 2 ≤ 1 := by
      constructor <;> intro h <;> nlinarith

private lemma putnam_2006_a1_section_polar (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
    putnam_2006_a1_section (polarCoord.symm p) =
      {z : ℝ | (p.1 - 3) ^ 2 + z ^ 2 ≤ 1} := by
  ext z
  simp only [putnam_2006_a1_section, polarCoord_symm_apply, Set.mem_setOf_eq]
  have htrig :
      (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  rw [htrig]
  exact putnam_2006_a1_sq_ineq_iff (r := p.1) (z := z) (le_of_lt hp.1)

private def putnam_2006_a1_shifted_region : Set ((ℝ × ℝ) × ℝ) :=
  {p : (ℝ × ℝ) × ℝ | (p.1.1 - 3) ^ 2 + p.2 ^ 2 ≤ 1}

private lemma putnam_2006_a1_shifted_region_measurable :
    MeasurableSet putnam_2006_a1_shifted_region := by
  unfold putnam_2006_a1_shifted_region
  exact measurableSet_le (by fun_prop) (by fun_prop)

private lemma putnam_2006_a1_measurable_shifted_section_volume :
    Measurable fun p : ℝ × ℝ => volume {z : ℝ | (p.1 - 3) ^ 2 + z ^ 2 ≤ 1} := by
  simpa [putnam_2006_a1_shifted_region] using
    (measurable_measure_prodMk_left
      (ν := (volume : Measure ℝ)) putnam_2006_a1_shifted_region_measurable)

private lemma putnam_2006_a1_volume_assoc_polar_shifted :
    volume putnam_2006_a1_region_assoc =
      ∫⁻ p : ℝ × ℝ in polarCoord.target,
        ENNReal.ofReal p.1 * volume {z : ℝ | (p.1 - 3) ^ 2 + z ^ 2 ≤ 1} := by
  rw [putnam_2006_a1_volume_assoc_polar]
  refine setLIntegral_congr_fun polarCoord.open_target.measurableSet ?_
  intro p hp
  change
    ENNReal.ofReal p.1 * volume (putnam_2006_a1_section (polarCoord.symm p)) =
      ENNReal.ofReal p.1 * volume {z : ℝ | (p.1 - 3) ^ 2 + z ^ 2 ≤ 1}
  rw [putnam_2006_a1_section_polar p hp]

private noncomputable def putnam_2006_a1_radialIntegrand (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal r * volume {z : ℝ | (r - 3) ^ 2 + z ^ 2 ≤ 1}

private lemma putnam_2006_a1_radialIntegrand_measurable :
    Measurable putnam_2006_a1_radialIntegrand := by
  unfold putnam_2006_a1_radialIntegrand
  have hpair : Measurable (fun r : ℝ => (r, (0 : ℝ))) :=
    Measurable.prod (by simpa using measurable_id) measurable_const
  exact (ENNReal.measurable_ofReal.comp measurable_id).mul
    (putnam_2006_a1_measurable_shifted_section_volume.comp hpair)

private lemma putnam_2006_a1_volume_assoc_radial :
    volume putnam_2006_a1_region_assoc =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r : ℝ in Set.Ioi 0, putnam_2006_a1_radialIntegrand r := by
  rw [putnam_2006_a1_volume_assoc_polar_shifted]
  rw [polarCoord_target]
  rw [Measure.volume_eq_prod ℝ ℝ]
  rw [setLIntegral_prod]
  · simp only [putnam_2006_a1_radialIntegrand]
    have hinner :
        (fun r : ℝ =>
            ∫⁻ (_θ : ℝ) in Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal r * volume {z : ℝ | (r - 3) ^ 2 + z ^ 2 ≤ 1} ∂volume) =
          fun r : ℝ =>
            (ENNReal.ofReal r * volume {z : ℝ | (r - 3) ^ 2 + z ^ 2 ≤ 1}) *
              volume (Set.Ioo (-Real.pi) Real.pi) := by
      funext r
      rw [setLIntegral_const]
    rw [hinner, Real.volume_Ioo]
    rw [lintegral_mul_const]
    · rw [show ENNReal.ofReal (Real.pi - -Real.pi) = ENNReal.ofReal (2 * Real.pi) by ring_nf]
      ring
    · exact putnam_2006_a1_radialIntegrand_measurable
  · exact (putnam_2006_a1_radialIntegrand_measurable.comp measurable_fst).aemeasurable

private def putnam_2006_a1_unitDisk : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

private lemma putnam_2006_a1_unitDisk_measurable :
    MeasurableSet putnam_2006_a1_unitDisk := by
  unfold putnam_2006_a1_unitDisk
  exact measurableSet_le (by fun_prop) (by fun_prop)

private lemma putnam_2006_a1_complex_preimage_unitDisk :
    Complex.measurableEquivRealProd ⁻¹' putnam_2006_a1_unitDisk =
      Metric.closedBall (0 : ℂ) 1 := by
  ext z
  simp only [putnam_2006_a1_unitDisk, Set.mem_preimage, Set.mem_setOf_eq,
    Complex.measurableEquivRealProd_apply, Metric.mem_closedBall, dist_zero_right]
  have hsq : z.re ^ 2 + z.im ^ 2 = Complex.normSq z := by
    rw [Complex.normSq_apply]
    ring
  rw [hsq, Complex.normSq_eq_norm_sq]
  rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (norm_nonneg z)]

private lemma putnam_2006_a1_volume_unitDisk :
    volume putnam_2006_a1_unitDisk = ENNReal.ofReal Real.pi := by
  have hpre := Complex.volume_preserving_equiv_real_prod.measure_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding putnam_2006_a1_unitDisk
  rw [← hpre, putnam_2006_a1_complex_preimage_unitDisk, Complex.volume_closedBall]
  norm_num
  rw [ENNReal.coe_nnreal_eq]
  rfl

private def putnam_2006_a1_shiftedDisk : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (p.1 - 3) ^ 2 + p.2 ^ 2 ≤ 1}

private lemma putnam_2006_a1_shiftedDisk_measurable :
    MeasurableSet putnam_2006_a1_shiftedDisk := by
  unfold putnam_2006_a1_shiftedDisk
  exact measurableSet_le (by fun_prop) (by fun_prop)

private lemma putnam_2006_a1_shifted_section_measurable (r : ℝ) :
    MeasurableSet {z : ℝ | (r - 3) ^ 2 + z ^ 2 ≤ 1} := by
  exact measurableSet_le (by fun_prop) (by fun_prop)

private lemma putnam_2006_a1_radialIntegrand_zero_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    putnam_2006_a1_radialIntegrand r = 0 := by
  unfold putnam_2006_a1_radialIntegrand
  have hempty : {z : ℝ | (r - 3) ^ 2 + z ^ 2 ≤ 1} = ∅ := by
    ext z
    constructor
    · intro hz
      have hzle : (r - 3) ^ 2 + z ^ 2 ≤ 1 := hz
      have h9 : 9 ≤ (r - 3) ^ 2 := by nlinarith [sq_nonneg r]
      nlinarith [h9, sq_nonneg z, hzle]
    · intro hz
      exact hz.elim
  rw [hempty, measure_empty, mul_zero]

private lemma putnam_2006_a1_radial_lintegral_univ :
    (∫⁻ r : ℝ, putnam_2006_a1_radialIntegrand r) =
      ∫⁻ p : ℝ × ℝ,
        putnam_2006_a1_shiftedDisk.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) p := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  rw [lintegral_prod]
  · apply lintegral_congr
    intro r
    unfold putnam_2006_a1_radialIntegrand
    have hslice :
        (fun z : ℝ =>
            putnam_2006_a1_shiftedDisk.indicator
              (fun p : ℝ × ℝ => ENNReal.ofReal p.1) (r, z)) =
          ({z : ℝ | (r - 3) ^ 2 + z ^ 2 ≤ 1}.indicator
            (fun _z : ℝ => ENNReal.ofReal r)) := by
      funext z
      by_cases hz : (r - 3) ^ 2 + z ^ 2 ≤ 1
      · simp [putnam_2006_a1_shiftedDisk, hz]
      · simp [putnam_2006_a1_shiftedDisk, hz]
    rw [hslice, lintegral_indicator_const (putnam_2006_a1_shifted_section_measurable r)]
  · exact ((ENNReal.measurable_ofReal.comp measurable_fst).indicator
      putnam_2006_a1_shiftedDisk_measurable).aemeasurable

private lemma putnam_2006_a1_radial_lintegral_Ioi :
    (∫⁻ r : ℝ in Set.Ioi 0, putnam_2006_a1_radialIntegrand r) =
      ∫⁻ p : ℝ × ℝ,
        putnam_2006_a1_shiftedDisk.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) p := by
  rw [← putnam_2006_a1_radial_lintegral_univ]
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro r
  by_cases hr : r ∈ Set.Ioi (0 : ℝ)
  · simp [hr]
  · have hrle : r ≤ 0 := le_of_not_gt hr
    rw [Set.indicator_of_notMem hr, putnam_2006_a1_radialIntegrand_zero_of_nonpos hrle]

private lemma putnam_2006_a1_shiftedDisk_translate :
    (fun p : ℝ × ℝ => p + (3, 0)) ⁻¹' putnam_2006_a1_shiftedDisk =
      putnam_2006_a1_unitDisk := by
  ext p
  simp [putnam_2006_a1_shiftedDisk, putnam_2006_a1_unitDisk,
    Prod.fst_add, Prod.snd_add]

private lemma putnam_2006_a1_shiftedDisk_translate_mem (p : ℝ × ℝ) :
    p + (3, 0) ∈ putnam_2006_a1_shiftedDisk ↔ p ∈ putnam_2006_a1_unitDisk := by
  change p ∈ (fun p : ℝ × ℝ => p + (3, 0)) ⁻¹' putnam_2006_a1_shiftedDisk ↔
    p ∈ putnam_2006_a1_unitDisk
  rw [putnam_2006_a1_shiftedDisk_translate]

private lemma putnam_2006_a1_shifted_lintegral_translate :
    (∫⁻ p : ℝ × ℝ,
        putnam_2006_a1_shiftedDisk.indicator
          (fun p : ℝ × ℝ => ENNReal.ofReal p.1) p) =
      ∫⁻ p : ℝ × ℝ,
        putnam_2006_a1_unitDisk.indicator
          (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 + 3)) p := by
  rw [← lintegral_add_right_eq_self
    (fun p : ℝ × ℝ =>
      putnam_2006_a1_shiftedDisk.indicator
        (fun p : ℝ × ℝ => ENNReal.ofReal p.1) p)
    ((3, 0) : ℝ × ℝ)]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ putnam_2006_a1_unitDisk
  · have hshift : p + (3, 0) ∈ putnam_2006_a1_shiftedDisk :=
      (putnam_2006_a1_shiftedDisk_translate_mem p).2 hp
    simp [Set.indicator_of_mem hp, Set.indicator_of_mem hshift, Prod.fst_add]
  · have hshift : p + (3, 0) ∉ putnam_2006_a1_shiftedDisk := by
      intro h
      exact hp ((putnam_2006_a1_shiftedDisk_translate_mem p).1 h)
    simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem hshift]

private lemma putnam_2006_a1_unitDisk_neg_mem (p : ℝ × ℝ) :
    -p ∈ putnam_2006_a1_unitDisk ↔ p ∈ putnam_2006_a1_unitDisk := by
  simp [putnam_2006_a1_unitDisk]

private lemma putnam_2006_a1_unitDisk_fst_bounds {p : ℝ × ℝ}
    (hp : p ∈ putnam_2006_a1_unitDisk) :
    -1 ≤ p.1 ∧ p.1 ≤ 1 := by
  have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := by
    simpa [putnam_2006_a1_unitDisk] using hp
  have hx2 : p.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.2]
  constructor
  · nlinarith [sq_nonneg (p.1 + 1)]
  · nlinarith [sq_nonneg (p.1 - 1)]

private lemma putnam_2006_a1_unit_plus3_measurable :
    Measurable fun p : ℝ × ℝ =>
      putnam_2006_a1_unitDisk.indicator
        (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 + 3)) p := by
  exact ((ENNReal.measurable_ofReal.comp (measurable_fst.add measurable_const)).indicator
    putnam_2006_a1_unitDisk_measurable)

private lemma putnam_2006_a1_unit_plus_reflect :
    (∫⁻ p : ℝ × ℝ,
        putnam_2006_a1_unitDisk.indicator
          (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 + 3)) p) =
      ∫⁻ p : ℝ × ℝ,
        putnam_2006_a1_unitDisk.indicator
          (fun p : ℝ × ℝ => ENNReal.ofReal (3 - p.1)) p := by
  rw [← lintegral_neg_eq_self
    (fun p : ℝ × ℝ =>
      putnam_2006_a1_unitDisk.indicator
        (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 + 3)) p)]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ putnam_2006_a1_unitDisk
  · have hneg : -p ∈ putnam_2006_a1_unitDisk :=
      (putnam_2006_a1_unitDisk_neg_mem p).2 hp
    simp [Set.indicator_of_mem hp, Set.indicator_of_mem hneg]
    ring_nf
  · have hneg : -p ∉ putnam_2006_a1_unitDisk := by
      intro h
      exact hp ((putnam_2006_a1_unitDisk_neg_mem p).1 h)
    simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem hneg]

private lemma putnam_2006_a1_unit_plus_reflect_sum :
    (∫⁻ p : ℝ × ℝ,
        putnam_2006_a1_unitDisk.indicator
          (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 + 3)) p) +
      (∫⁻ p : ℝ × ℝ,
        putnam_2006_a1_unitDisk.indicator
          (fun p : ℝ × ℝ => ENNReal.ofReal (3 - p.1)) p) =
      ENNReal.ofReal (6 * Real.pi) := by
  let f : ℝ × ℝ → ℝ≥0∞ := fun p =>
    putnam_2006_a1_unitDisk.indicator
      (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 + 3)) p
  let g : ℝ × ℝ → ℝ≥0∞ := fun p =>
    putnam_2006_a1_unitDisk.indicator
      (fun p : ℝ × ℝ => ENNReal.ofReal (3 - p.1)) p
  have hf : Measurable f := by
    dsimp [f]
    exact putnam_2006_a1_unit_plus3_measurable
  have hsum : (∫⁻ p, f p) + (∫⁻ p, g p) = ∫⁻ p, f p + g p := by
    exact (lintegral_add_left hf g).symm
  change (∫⁻ p, f p) + (∫⁻ p, g p) = ENNReal.ofReal (6 * Real.pi)
  rw [hsum]
  have hpoint : (fun p => f p + g p) =
      putnam_2006_a1_unitDisk.indicator (fun _p : ℝ × ℝ => ENNReal.ofReal 6) := by
    funext p
    by_cases hp : p ∈ putnam_2006_a1_unitDisk
    · have hb := putnam_2006_a1_unitDisk_fst_bounds hp
      have hleft : 0 ≤ p.1 + 3 := by nlinarith [hb.1]
      have hright : 0 ≤ 3 - p.1 := by nlinarith [hb.2]
      simp [f, g, hp]
      rw [← ENNReal.ofReal_add hleft hright]
      rw [show p.1 + 3 + (3 - p.1) = 6 by ring]
      norm_num
    · simp [f, g, hp]
  rw [hpoint, lintegral_indicator_const putnam_2006_a1_unitDisk_measurable,
    putnam_2006_a1_volume_unitDisk]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]

private lemma putnam_2006_a1_unit_plus_integral :
    (∫⁻ p : ℝ × ℝ,
        putnam_2006_a1_unitDisk.indicator
          (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 + 3)) p) =
      ENNReal.ofReal (3 * Real.pi) := by
  let I : ℝ≥0∞ := ∫⁻ p : ℝ × ℝ,
    putnam_2006_a1_unitDisk.indicator
      (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 + 3)) p
  let J : ℝ≥0∞ := ∫⁻ p : ℝ × ℝ,
    putnam_2006_a1_unitDisk.indicator
      (fun p : ℝ × ℝ => ENNReal.ofReal (3 - p.1)) p
  have hreflect : I = J := by
    dsimp [I, J]
    exact putnam_2006_a1_unit_plus_reflect
  have hsum : I + J = ENNReal.ofReal (6 * Real.pi) := by
    dsimp [I, J]
    exact putnam_2006_a1_unit_plus_reflect_sum
  have hdouble : I + I = ENNReal.ofReal (6 * Real.pi) := by
    simpa [hreflect] using hsum
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    rw [htop] at hdouble
    exact ENNReal.ofReal_ne_top hdouble.symm
  have hdouble_real : I.toReal + I.toReal = 6 * Real.pi := by
    have h := congrArg ENNReal.toReal hdouble
    rw [ENNReal.toReal_add hI_ne_top hI_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) Real.pi_nonneg)] at h
    exact h
  have hI_real : I.toReal = 3 * Real.pi := by nlinarith
  change I = ENNReal.ofReal (3 * Real.pi)
  exact (ENNReal.toReal_eq_toReal_iff' hI_ne_top ENNReal.ofReal_ne_top).mp (by
    rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) Real.pi_nonneg)]
    exact hI_real)

private lemma putnam_2006_a1_radial_lintegral_value :
    (∫⁻ r : ℝ in Set.Ioi 0, putnam_2006_a1_radialIntegrand r) =
      ENNReal.ofReal (3 * Real.pi) := by
  rw [putnam_2006_a1_radial_lintegral_Ioi,
    putnam_2006_a1_shifted_lintegral_translate,
    putnam_2006_a1_unit_plus_integral]

private lemma putnam_2006_a1_volume_value :
    volume putnam_2006_a1_region = ENNReal.ofReal (6 * Real.pi ^ 2) := by
  rw [putnam_2006_a1_volume_assoc, putnam_2006_a1_volume_assoc_radial,
    putnam_2006_a1_radial_lintegral_value]
  rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_nonneg)]
  congr 1
  ring
/--
Find the volume of the region of points $(x,y,z)$ such that
\[
(x^2 + y^2 + z^2 + 8)^2 \leq 36(x^2 + y^2).
\]
-/
theorem putnam_2006_a1
: ((MeasureTheory.volume {(x, y, z) : ℝ × ℝ × ℝ | (x ^ 2 + y ^ 2 + z ^ 2 + 8) ^ 2 ≤ 36 * (x ^ 2 + y ^ 2)}).toReal = putnam_2006_a1_solution) :=
by
  change (volume putnam_2006_a1_region).toReal = putnam_2006_a1_solution
  rw [putnam_2006_a1_volume_value]
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg Real.pi))]
