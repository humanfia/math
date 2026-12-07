import Mathlib

open Nat MeasureTheory Set
open scoped intervalIntegral

noncomputable section

abbrev putnam_1989_b1_solution : ℤ × ℤ × ℤ × ℤ := (4, 2, -5, 3)

private abbrev alpha : ℝ := (Real.sqrt 2 - 1) / 2

private def baseWedge : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Set.Ioo (0 : ℝ) alpha ∧ p.1 ∈ Set.Ioo p.2 (1 / 4 - p.2^2)}

private def wedgeRegion : Set (ℝ × ℝ) :=
  regionBetween (fun y : ℝ => y) (fun y : ℝ => 1 / 4 - y^2) (Set.Ioo (0 : ℝ) alpha)

private lemma baseWedge_eq : baseWedge = Prod.swap ⁻¹' wedgeRegion := by
  ext p
  simp [baseWedge, wedgeRegion, regionBetween]

private lemma alpha_nonneg : 0 ≤ alpha := by
  unfold alpha
  nlinarith [Real.one_lt_sqrt_two]

private lemma alpha_poly : alpha ^ 2 + alpha = (1 / 4 : ℝ) := by
  unfold alpha
  have hs : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hs]
  norm_num

private lemma lt_alpha_of_lt_quarter_sub_sq {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < 1 / 4 - t^2) : t < alpha := by
  have hpoly : t ^ 2 + t < alpha ^ 2 + alpha := by
    rw [alpha_poly]
    nlinarith
  by_contra hnot
  have hle : alpha ≤ t := le_of_not_gt hnot
  have hmul : 0 ≤ (t - alpha) * (t + alpha + 1) := by
    have h1 : 0 ≤ t - alpha := by linarith
    have h2 : 0 ≤ t + alpha + 1 := by nlinarith [alpha_nonneg, ht0]
    exact mul_nonneg h1 h2
  nlinarith

private lemma alpha_cube_expr :
    alpha / 4 - alpha ^ 3 / 3 - alpha ^ 2 / 2 = (4 * Real.sqrt 2 - 5) / 24 := by
  unfold alpha
  have hs : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have hs3 : (Real.sqrt 2)^3 = 2 * Real.sqrt 2 := by
    calc
      (Real.sqrt 2)^3 = (Real.sqrt 2)^2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hs]
  ring_nf
  rw [hs3]
  ring

private lemma antideriv_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => y / 4 - y^3 / 3 - y^2 / 2)
      (1 / 4 - x^2 - x) x := by
  have h1 : HasDerivAt (fun y : ℝ => y / 4) (1 / 4) x := by
    simpa using (hasDerivAt_id x).div_const (4 : ℝ)
  have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
    simpa [id] using ((hasDerivAt_id x).pow 3).div_const (3 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
    simpa [id] using ((hasDerivAt_id x).pow 2).div_const (2 : ℝ)
  simpa using! (h1.sub h3).sub h2

private lemma wedge_integral :
    (∫ y in Set.Ioo (0 : ℝ) alpha, (1 / 4 - y^2 - y)) =
      (4 * Real.sqrt 2 - 5) / 24 := by
  rw [← integral_Ioc_eq_integral_Ioo]
  rw [← intervalIntegral.integral_of_le alpha_nonneg]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) alpha,
      HasDerivAt (fun y : ℝ => y / 4 - y^3 / 3 - y^2 / 2)
        (1 / 4 - x^2 - x) x := by
    intro x _
    exact antideriv_hasDerivAt x
  have hint : IntervalIntegrable (fun y : ℝ => 1 / 4 - y^2 - y) volume
      (0 : ℝ) alpha := by
    exact ((by fun_prop : Continuous fun y : ℝ => 1 / 4 - y^2 - y).continuousOn.intervalIntegrable_of_Icc alpha_nonneg)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [alpha_cube_expr]
  ring

private lemma wedgeRegion_measurable : MeasurableSet wedgeRegion := by
  rw [wedgeRegion]
  exact measurableSet_regionBetween measurable_id (by fun_prop) measurableSet_Ioo

private lemma wedgeRegion_volume :
    volume wedgeRegion = ENNReal.ofReal ((4 * Real.sqrt 2 - 5) / 24) := by
  have hfg : ∀ x ∈ Set.Ioo (0 : ℝ) alpha,
      (fun y : ℝ => y) x ≤ (fun y : ℝ => 1 / 4 - y^2) x := by
    intro x hx
    have hx2 : x ^ 2 < alpha ^ 2 := (sq_lt_sq₀ hx.1.le alpha_nonneg).2 hx.2
    have hsum : x ^ 2 + x < alpha ^ 2 + alpha := by nlinarith [hx2, hx.2]
    rw [alpha_poly] at hsum
    nlinarith
  have hfint : IntegrableOn (fun y : ℝ => y) (Set.Ioo (0 : ℝ) alpha) volume := by
    rw [← integrableOn_Icc_iff_integrableOn_Ioo]
    exact continuous_id.integrableOn_Icc
  have hgint : IntegrableOn (fun y : ℝ => 1 / 4 - y^2)
      (Set.Ioo (0 : ℝ) alpha) volume := by
    rw [← integrableOn_Icc_iff_integrableOn_Ioo]
    exact ((by fun_prop : Continuous fun y : ℝ => 1 / 4 - y^2).integrableOn_Icc)
  change (volume : Measure (ℝ × ℝ)) wedgeRegion =
    ENNReal.ofReal ((4 * Real.sqrt 2 - 5) / 24)
  rw [Measure.volume_eq_prod ℝ ℝ]
  rw [wedgeRegion]
  rw [volume_regionBetween_eq_integral hfint hgint measurableSet_Ioo hfg]
  change ENNReal.ofReal (∫ y in Set.Ioo (0 : ℝ) alpha, (1 / 4 - y^2 - y)) = _
  rw [wedge_integral]

private lemma baseWedge_measurable : MeasurableSet baseWedge := by
  rw [baseWedge_eq]
  exact wedgeRegion_measurable.preimage measurable_swap

private lemma baseWedge_volume :
    volume baseWedge = ENNReal.ofReal ((4 * Real.sqrt 2 - 5) / 24) := by
  rw [baseWedge_eq]
  have hreg : NullMeasurableSet wedgeRegion (volume : Measure (ℝ × ℝ)) :=
    wedgeRegion_measurable.nullMeasurableSet
  have hpre : (volume : Measure (ℝ × ℝ)) (Prod.swap ⁻¹' wedgeRegion) =
      volume wedgeRegion := by
    have hreg_prod : NullMeasurableSet wedgeRegion
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod ℝ ℝ]
      exact hreg
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).measure_preimage hreg_prod
  rw [hpre]
  exact wedgeRegion_volume

private def sgn (b : Bool) (x : ℝ) : ℝ := if b then x else -x

private def signMap (sx sy : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (sgn sx p.1, sgn sy p.2)

private def sectorMap (i : Bool × Bool × Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if i.1 then signMap i.2.2 i.2.1 p.swap else signMap i.2.1 i.2.2 p

private def sector (i : Bool × Bool × Bool) : Set (ℝ × ℝ) := sectorMap i ⁻¹' baseWedge

private def targetRegion : Set (ℝ × ℝ) := ⋃ i : Bool × Bool × Bool, sector i

private def edgeRegion : Set (ℝ × ℝ) :=
  {p | Real.sqrt (p.1^2 + p.2^2) < 1 / 2 - |p.1| ∧
    Real.sqrt (p.1^2 + p.2^2) < 1 / 2 - |p.2|}

private def boundaryRegion : Set (ℝ × ℝ) :=
  {p | p.1 = 0} ∪ {p | p.2 = 0} ∪ {p | p.1 - p.2 = 0} ∪ {p | p.1 + p.2 = 0}

private lemma mp_signMap (sx sy : Bool) : MeasurePreserving (signMap sx sy) volume volume := by
  cases sx <;> cases sy
  · change MeasurePreserving (fun p : ℝ × ℝ => (-p.1, -p.2)) volume volume
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  · change MeasurePreserving (fun p : ℝ × ℝ => (-p.1, p.2)) volume volume
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  · change MeasurePreserving (fun p : ℝ × ℝ => (p.1, -p.2)) volume volume
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  · change MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2)) volume volume
    exact MeasurePreserving.id (volume : Measure (ℝ × ℝ))

private lemma mp_sectorMap (i : Bool × Bool × Bool) : MeasurePreserving (sectorMap i) volume volume := by
  rcases i with ⟨b, sx, sy⟩
  cases b
  · change MeasurePreserving (signMap sx sy) volume volume
    exact mp_signMap sx sy
  · change MeasurePreserving (fun p : ℝ × ℝ => signMap sy sx p.swap) volume volume
    exact (mp_signMap sy sx).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))

private lemma sector_measurable (i : Bool × Bool × Bool) : MeasurableSet (sector i) :=
  baseWedge_measurable.preimage (mp_sectorMap i).measurable

private lemma sector_volume (i : Bool × Bool × Bool) :
    volume (sector i) = volume baseWedge := by
  exact (mp_sectorMap i).measure_preimage baseWedge_measurable.nullMeasurableSet

set_option maxHeartbeats 1000000 in
private lemma sectors_disjoint : Set.PairwiseDisjoint (Set.univ : Set (Bool × Bool × Bool)) sector := by
  intro i hi j hj hij
  change Disjoint (sector i) (sector j)
  rw [Set.disjoint_left]
  intro p hpi hpj
  rcases i with ⟨bi, sxi, syi⟩
  rcases j with ⟨bj, sxj, syj⟩
  cases bi <;> cases sxi <;> cases syi <;>
  cases bj <;> cases sxj <;> cases syj <;>
  simp [sector, sectorMap, signMap, sgn, baseWedge] at hpi hpj hij ⊢
  all_goals
    try contradiction
    nlinarith [hpi.1.1, hpi.1.2, hpi.2.1, hpi.2.2,
      hpj.1.1, hpj.1.2, hpj.2.1, hpj.2.2]

private lemma area_nonneg : 0 ≤ (4 * Real.sqrt 2 - 5) / 24 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hle : (5 : ℝ) ≤ 4 * Real.sqrt 2 := by
    nlinarith [hs, hs0]
  nlinarith

private lemma targetRegion_volume :
    volume targetRegion = ENNReal.ofReal ((4 * Real.sqrt 2 - 5) / 3) := by
  rw [targetRegion]
  rw [show (⋃ i : Bool × Bool × Bool, sector i) =
      ⋃ i ∈ (Finset.univ : Finset (Bool × Bool × Bool)), sector i by
    ext p
    simp]
  rw [measure_biUnion_finset]
  · simp [sector_volume, baseWedge_volume]
    have h8 : (8 : ENNReal) = ENNReal.ofReal (8 : ℝ) := by norm_num
    rw [h8]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
    congr 1
    ring
  · simpa using sectors_disjoint
  · intro i hi
    exact sector_measurable i

private lemma edgeRegion_invariant (i : Bool × Bool × Bool) :
    sectorMap i ⁻¹' edgeRegion = edgeRegion := by
  rcases i with ⟨b, sx, sy⟩
  cases b <;> cases sx <;> cases sy <;>
    ext p <;>
    simp [edgeRegion, sectorMap, signMap, sgn, add_comm] <;>
    tauto

private lemma baseWedge_subset_edgeRegion : baseWedge ⊆ edgeRegion := by
  intro p hp
  rcases hp with ⟨hy, hx⟩
  have hypos : 0 < p.2 := hy.1
  have hxy : p.2 < p.1 := hx.1
  have hxupper : p.1 < 1 / 4 - p.2 ^ 2 := hx.2
  have hxpos : 0 < p.1 := lt_trans hypos hxy
  have hx_half_pos : 0 < 1 / 2 - p.1 := by
    nlinarith [sq_nonneg p.2]
  have hy_half_pos : 0 < 1 / 2 - p.2 := by
    nlinarith [sq_nonneg p.2]
  constructor
  · rw [abs_of_pos hxpos, Real.sqrt_lt' hx_half_pos]
    nlinarith
  · rw [abs_of_pos hypos, Real.sqrt_lt' hy_half_pos]
    have htarget : p.1 ^ 2 + p.2 < 1 / 4 := by
      have hx_lt_quarter : p.1 < 1 / 4 := by nlinarith [sq_nonneg p.2]
      have hsum_lt_one : p.1 + p.2 < 1 := by nlinarith
      have hprod : (p.1 - p.2) * (p.1 + p.2 - 1) < 0 := by
        have hxypos : 0 < p.1 - p.2 := by linarith
        have hsumneg : p.1 + p.2 - 1 < 0 := by linarith
        exact mul_neg_of_pos_of_neg hxypos hsumneg
      nlinarith
    nlinarith

private lemma targetRegion_subset_edgeRegion : targetRegion ⊆ edgeRegion := by
  intro p hp
  rw [targetRegion] at hp
  rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
  have hbase : sectorMap i p ∈ edgeRegion := baseWedge_subset_edgeRegion hi
  rw [← edgeRegion_invariant i]
  exact hbase

private lemma edgeRegion_abs_fst_bound {p : ℝ × ℝ} (hp : p ∈ edgeRegion) :
    |p.1| < 1 / 4 - p.2 ^ 2 := by
  have hpos : 0 < 1 / 2 - |p.1| := lt_of_le_of_lt (Real.sqrt_nonneg _) hp.1
  have hsquare := (Real.sqrt_lt' hpos).mp hp.1
  have habs : |p.1| ^ 2 = p.1 ^ 2 := by rw [sq_abs]
  nlinarith

private lemma edgeRegion_abs_snd_bound {p : ℝ × ℝ} (hp : p ∈ edgeRegion) :
    |p.2| < 1 / 4 - p.1 ^ 2 := by
  have hpos : 0 < 1 / 2 - |p.2| := lt_of_le_of_lt (Real.sqrt_nonneg _) hp.2
  have hsquare := (Real.sqrt_lt' hpos).mp hp.2
  have habs : |p.2| ^ 2 = p.2 ^ 2 := by rw [sq_abs]
  nlinarith

private lemma targetRegion_of_snd_lt_fst_abs {p : ℝ × ℝ}
    (hx0 : p.1 ≠ 0) (hy0 : p.2 ≠ 0)
    (hdom : |p.2| < |p.1|) (hbound : |p.1| < 1 / 4 - p.2 ^ 2) :
    p ∈ targetRegion := by
  have hsmall : |p.2| < alpha := by
    apply lt_alpha_of_lt_quarter_sub_sq (abs_nonneg p.2)
    have hsq : |p.2| ^ 2 = p.2 ^ 2 := by rw [sq_abs]
    nlinarith [hdom, hbound, hsq]
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · rcases lt_or_gt_of_ne hy0 with hyneg | hypos
    · simp [abs_of_neg hxneg, abs_of_neg hyneg] at hdom hbound hsmall
      rw [targetRegion]
      refine Set.mem_iUnion.mpr ⟨(false, false, false), ?_⟩
      simp [sector, sectorMap, signMap, sgn, baseWedge]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by nlinarith⟩⟩
    · simp [abs_of_neg hxneg, abs_of_pos hypos] at hdom hbound hsmall
      rw [targetRegion]
      refine Set.mem_iUnion.mpr ⟨(false, false, true), ?_⟩
      simp [sector, sectorMap, signMap, sgn, baseWedge]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by nlinarith⟩⟩
  · rcases lt_or_gt_of_ne hy0 with hyneg | hypos
    · simp [abs_of_pos hxpos, abs_of_neg hyneg] at hdom hbound hsmall
      rw [targetRegion]
      refine Set.mem_iUnion.mpr ⟨(false, true, false), ?_⟩
      simp [sector, sectorMap, signMap, sgn, baseWedge]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by nlinarith⟩⟩
    · simp [abs_of_pos hxpos, abs_of_pos hypos] at hdom hbound hsmall
      rw [targetRegion]
      refine Set.mem_iUnion.mpr ⟨(false, true, true), ?_⟩
      simp [sector, sectorMap, signMap, sgn, baseWedge]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by nlinarith⟩⟩

private lemma targetRegion_of_fst_lt_snd_abs {p : ℝ × ℝ}
    (hx0 : p.1 ≠ 0) (hy0 : p.2 ≠ 0)
    (hdom : |p.1| < |p.2|) (hbound : |p.2| < 1 / 4 - p.1 ^ 2) :
    p ∈ targetRegion := by
  have hsmall : |p.1| < alpha := by
    apply lt_alpha_of_lt_quarter_sub_sq (abs_nonneg p.1)
    have hsq : |p.1| ^ 2 = p.1 ^ 2 := by rw [sq_abs]
    nlinarith [hdom, hbound, hsq]
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · rcases lt_or_gt_of_ne hy0 with hyneg | hypos
    · simp [abs_of_neg hxneg, abs_of_neg hyneg] at hdom hbound hsmall
      rw [targetRegion]
      refine Set.mem_iUnion.mpr ⟨(true, false, false), ?_⟩
      simp [sector, sectorMap, signMap, sgn, baseWedge]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by nlinarith⟩⟩
    · simp [abs_of_neg hxneg, abs_of_pos hypos] at hdom hbound hsmall
      rw [targetRegion]
      refine Set.mem_iUnion.mpr ⟨(true, false, true), ?_⟩
      simp [sector, sectorMap, signMap, sgn, baseWedge]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by nlinarith⟩⟩
  · rcases lt_or_gt_of_ne hy0 with hyneg | hypos
    · simp [abs_of_pos hxpos, abs_of_neg hyneg] at hdom hbound hsmall
      rw [targetRegion]
      refine Set.mem_iUnion.mpr ⟨(true, true, false), ?_⟩
      simp [sector, sectorMap, signMap, sgn, baseWedge]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by nlinarith⟩⟩
    · simp [abs_of_pos hxpos, abs_of_pos hypos] at hdom hbound hsmall
      rw [targetRegion]
      refine Set.mem_iUnion.mpr ⟨(true, true, true), ?_⟩
      simp [sector, sectorMap, signMap, sgn, baseWedge]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by nlinarith⟩⟩

private lemma edgeRegion_subset_target_union_boundary :
    edgeRegion ⊆ targetRegion ∪ boundaryRegion := by
  intro p hp
  by_cases hx0 : p.1 = 0
  · exact Or.inr (by simp [boundaryRegion, hx0])
  by_cases hy0 : p.2 = 0
  · exact Or.inr (by simp [boundaryRegion, hy0])
  by_cases hdiag : p.1 - p.2 = 0
  · exact Or.inr (by simp [boundaryRegion, hdiag])
  by_cases hanti : p.1 + p.2 = 0
  · exact Or.inr (by simp [boundaryRegion, hanti])
  have habs_ne : |p.1| ≠ |p.2| := by
    intro habs
    rcases abs_eq_abs.mp habs with h | h
    · exact hdiag (by linarith)
    · exact hanti (by linarith)
  rcases lt_or_gt_of_ne habs_ne with hlt | hgt
  · exact Or.inl (targetRegion_of_fst_lt_snd_abs hx0 hy0 hlt (edgeRegion_abs_snd_bound hp))
  · exact Or.inl (targetRegion_of_snd_lt_fst_abs hx0 hy0 hgt (edgeRegion_abs_fst_bound hp))

private lemma vertical_line_null : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = 0} = 0 := by
  have hset : {p : ℝ × ℝ | p.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ := by
    ext p
    simp
  rw [hset]
  rw [Measure.volume_eq_prod ℝ ℝ]
  rw [Measure.prod_prod]
  simp

private lemma horizontal_line_null : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.2 = 0} = 0 := by
  have hset : {p : ℝ × ℝ | p.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by
    ext p
    simp
  rw [hset]
  rw [Measure.volume_eq_prod ℝ ℝ]
  rw [Measure.prod_prod]
  simp

private lemma diagonal_line_null :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 - p.2 = 0} = 0 := by
  have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) volume volume := by
    exact measurePreserving_sub_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have hpre := hmp.measure_preimage (show NullMeasurableSet {p : ℝ × ℝ | p.1 = 0}
      (volume : Measure (ℝ × ℝ)) from
    (measurable_fst (measurableSet_singleton 0)).nullMeasurableSet)
  rw [vertical_line_null] at hpre
  convert hpre using 1
  rfl

private lemma antidiagonal_line_null :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 + p.2 = 0} = 0 := by
  have hmp : MeasurePreserving (fun p : ℝ × ℝ => (-p.1, p.2)) volume volume := by
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  have hpre := hmp.measure_preimage (show NullMeasurableSet {p : ℝ × ℝ | p.1 - p.2 = 0}
      (volume : Measure (ℝ × ℝ)) from
    ((measurable_fst.sub measurable_snd) (measurableSet_singleton 0)).nullMeasurableSet)
  rw [diagonal_line_null] at hpre
  have hset : {p : ℝ × ℝ | p.1 + p.2 = 0} =
      (fun p : ℝ × ℝ => (-p.1, p.2)) ⁻¹' {p : ℝ × ℝ | p.1 - p.2 = 0} := by
    ext p
    simp
    constructor <;> intro h <;> linarith
  rw [hset]
  exact hpre

private lemma boundaryRegion_null : (volume : Measure (ℝ × ℝ)) boundaryRegion = 0 := by
  simpa [boundaryRegion, union_assoc] using
    measure_union_null (measure_union_null (measure_union_null vertical_line_null horizontal_line_null)
      diagonal_line_null) antidiagonal_line_null

private lemma edgeRegion_volume :
    volume edgeRegion = ENNReal.ofReal ((4 * Real.sqrt 2 - 5) / 3) := by
  have hmeasure : (volume : Measure (ℝ × ℝ)) targetRegion = volume edgeRegion := by
    apply measure_eq_measure_of_null_diff targetRegion_subset_edgeRegion
    apply measure_mono_null ?_ boundaryRegion_null
    intro p hp
    exact (edgeRegion_subset_target_union_boundary hp.1).resolve_left hp.2
  rw [← hmeasure]
  exact targetRegion_volume

private def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∀ i : Fin 2, p i ∈ Set.Icc 0 1}

private def unitPerimeter : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ unitSquare | p 0 = 0 ∨ p 0 = 1 ∨ p 1 = 0 ∨ p 1 = 1}

private noncomputable def pairCoord (p : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (p 0 - 1 / 2, p 1 - 1 / 2)

private noncomputable def qLeft (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then 0 else p 1)

private noncomputable def qRight (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then 1 else p 1)

private noncomputable def qBottom (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then p 0 else 0)

private noncomputable def qTop (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then p 0 else 1)

private lemma dist_left (p : EuclideanSpace ℝ (Fin 2)) (hp : 0 ≤ p 0) :
    dist p (qLeft p) = p 0 := by
  rw [← sq_eq_sq₀ (dist_nonneg) hp]
  simp [qLeft, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma dist_right (p : EuclideanSpace ℝ (Fin 2)) (hp : p 0 ≤ 1) :
    dist p (qRight p) = 1 - p 0 := by
  rw [← sq_eq_sq₀ (dist_nonneg) (sub_nonneg.mpr hp)]
  simp [qRight, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  ring

private lemma dist_bottom (p : EuclideanSpace ℝ (Fin 2)) (hp : 0 ≤ p 1) :
    dist p (qBottom p) = p 1 := by
  rw [← sq_eq_sq₀ (dist_nonneg) hp]
  simp [qBottom, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma dist_top (p : EuclideanSpace ℝ (Fin 2)) (hp : p 1 ≤ 1) :
    dist p (qTop p) = 1 - p 1 := by
  rw [← sq_eq_sq₀ (dist_nonneg) (sub_nonneg.mpr hp)]
  simp [qTop, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  ring

private lemma qLeft_mem_perimeter {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitSquare) :
    qLeft p ∈ unitPerimeter := by
  rcases hp 1 with ⟨hy0, hy1⟩
  constructor
  · intro i
    fin_cases i <;> simp [qLeft, hy0, hy1]
  · left
    simp [qLeft]

private lemma qRight_mem_perimeter {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitSquare) :
    qRight p ∈ unitPerimeter := by
  rcases hp 1 with ⟨hy0, hy1⟩
  constructor
  · intro i
    fin_cases i <;> simp [qRight, hy0, hy1]
  · right; left
    simp [qRight]

private lemma qBottom_mem_perimeter {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitSquare) :
    qBottom p ∈ unitPerimeter := by
  rcases hp 0 with ⟨hx0, hx1⟩
  constructor
  · intro i
    fin_cases i <;> simp [qBottom, hx0, hx1]
  · right; right; left
    simp [qBottom]

private lemma qTop_mem_perimeter {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitSquare) :
    qTop p ∈ unitPerimeter := by
  rcases hp 0 with ⟨hx0, hx1⟩
  constructor
  · intro i
    fin_cases i <;> simp [qTop, hx0, hx1]
  · right; right; right
    simp [qTop]

private lemma dist_center (p : EuclideanSpace ℝ (Fin 2)) :
    dist p (WithLp.toLp 2 (fun _ : Fin 2 => (1 / 2 : ℝ))) =
      Real.sqrt ((p 0 - 1 / 2)^2 + (p 1 - 1 / 2)^2) := by
  rw [← sq_eq_sq₀ (dist_nonneg) (Real.sqrt_nonneg _)]
  rw [Real.sq_sqrt]
  · simp [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  · nlinarith [sq_nonneg (p 0 - 1 / 2), sq_nonneg (p 1 - 1 / 2)]

private lemma edgeRegion_edges {p : EuclideanSpace ℝ (Fin 2)} (hp : pairCoord p ∈ edgeRegion) :
    Real.sqrt ((p 0 - 1 / 2)^2 + (p 1 - 1 / 2)^2) < p 0 ∧
    Real.sqrt ((p 0 - 1 / 2)^2 + (p 1 - 1 / 2)^2) < 1 - p 0 ∧
    Real.sqrt ((p 0 - 1 / 2)^2 + (p 1 - 1 / 2)^2) < p 1 ∧
    Real.sqrt ((p 0 - 1 / 2)^2 + (p 1 - 1 / 2)^2) < 1 - p 1 := by
  dsimp [edgeRegion, pairCoord] at hp
  constructor
  · calc
      Real.sqrt ((p 0 - 1 / 2)^2 + (p 1 - 1 / 2)^2) < 1 / 2 - |p 0 - 1 / 2| := hp.1
      _ ≤ p 0 := by
        nlinarith [neg_abs_le (p 0 - 1 / 2)]
  constructor
  · calc
      Real.sqrt ((p 0 - 1 / 2)^2 + (p 1 - 1 / 2)^2) < 1 / 2 - |p 0 - 1 / 2| := hp.1
      _ ≤ 1 - p 0 := by
        nlinarith [le_abs_self (p 0 - 1 / 2)]
  constructor
  · calc
      Real.sqrt ((p 0 - 1 / 2)^2 + (p 1 - 1 / 2)^2) < 1 / 2 - |p 1 - 1 / 2| := hp.2
      _ ≤ p 1 := by
        nlinarith [neg_abs_le (p 1 - 1 / 2)]
  · calc
      Real.sqrt ((p 0 - 1 / 2)^2 + (p 1 - 1 / 2)^2) < 1 / 2 - |p 1 - 1 / 2| := hp.2
      _ ≤ 1 - p 1 := by
        nlinarith [le_abs_self (p 1 - 1 / 2)]

private lemma edgeRegion_square {p : EuclideanSpace ℝ (Fin 2)} (hp : pairCoord p ∈ edgeRegion) :
    p ∈ unitSquare := by
  have hedges := edgeRegion_edges hp
  intro i
  fin_cases i
  · have h0 : 0 ≤ p 0 := (lt_of_le_of_lt (Real.sqrt_nonneg _) hedges.1).le
    have h1 : p 0 ≤ 1 := by
      have h : 0 < 1 - p 0 := lt_of_le_of_lt (Real.sqrt_nonneg _) hedges.2.1
      linarith
    exact ⟨by simpa using h0, by simpa using h1⟩
  · have h0 : 0 ≤ p 1 := (lt_of_le_of_lt (Real.sqrt_nonneg _) hedges.2.2.1).le
    have h1 : p 1 ≤ 1 := by
      have h : 0 < 1 - p 1 := lt_of_le_of_lt (Real.sqrt_nonneg _) hedges.2.2.2
      linarith
    exact ⟨by simpa using h0, by simpa using h1⟩

private lemma closerSet_eq_pairCoord_preimage :
    ({p : EuclideanSpace ℝ (Fin 2) | p ∈ unitSquare ∧
      ∀ q ∈ unitPerimeter,
        dist p (WithLp.toLp 2 (fun _ : Fin 2 => (1 / 2 : ℝ))) < dist p q}
      : Set (EuclideanSpace ℝ (Fin 2))) = pairCoord ⁻¹' edgeRegion := by
  ext p
  constructor
  · intro hp
    rcases hp with ⟨hpsq, hclose⟩
    dsimp [edgeRegion, pairCoord]
    rw [dist_center] at hclose
    have hx0 : 0 ≤ p 0 := (hpsq 0).1
    have hx1 : p 0 ≤ 1 := (hpsq 0).2
    have hy0 : 0 ≤ p 1 := (hpsq 1).1
    have hy1 : p 1 ≤ 1 := (hpsq 1).2
    have hleft : Real.sqrt ((p 0 - 1 / 2)^2 + (p 1 - 1 / 2)^2) < p 0 := by
      simpa [dist_left p hx0] using hclose (qLeft p) (qLeft_mem_perimeter hpsq)
    have hright : Real.sqrt ((p 0 - 1 / 2)^2 + (p 1 - 1 / 2)^2) < 1 - p 0 := by
      simpa [dist_right p hx1] using hclose (qRight p) (qRight_mem_perimeter hpsq)
    have hbottom : Real.sqrt ((p 0 - 1 / 2)^2 + (p 1 - 1 / 2)^2) < p 1 := by
      simpa [dist_bottom p hy0] using hclose (qBottom p) (qBottom_mem_perimeter hpsq)
    have htop : Real.sqrt ((p 0 - 1 / 2)^2 + (p 1 - 1 / 2)^2) < 1 - p 1 := by
      simpa [dist_top p hy1] using hclose (qTop p) (qTop_mem_perimeter hpsq)
    constructor
    · by_cases hu : 0 ≤ p 0 - 1 / 2
      · rw [abs_of_nonneg hu]
        linarith
      · rw [abs_of_neg (lt_of_not_ge hu)]
        linarith
    · by_cases hv : 0 ≤ p 1 - 1 / 2
      · rw [abs_of_nonneg hv]
        linarith
      · rw [abs_of_neg (lt_of_not_ge hv)]
        linarith
  · intro hp
    have hpsq : p ∈ unitSquare := edgeRegion_square hp
    refine ⟨hpsq, ?_⟩
    intro q hq
    rw [dist_center]
    have hedges := edgeRegion_edges hp
    rcases hq with ⟨hqsq, hqedge⟩
    rcases hqedge with hq0 | hq1 | hq2 | hq3
    · have hcoord := PiLp.dist_apply_le p q 0
      have hdist : p 0 ≤ dist p q := by
        calc
          p 0 = dist (p 0) (q 0) := by
            rw [hq0]
            simp [abs_of_nonneg (hpsq 0).1]
          _ ≤ dist p q := hcoord
      exact lt_of_lt_of_le hedges.1 hdist
    · have hcoord := PiLp.dist_apply_le p q 0
      have hdist : 1 - p 0 ≤ dist p q := by
        calc
          1 - p 0 = dist (p 0) (q 0) := by
            rw [hq1]
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hpsq 0).2)]
            ring
          _ ≤ dist p q := hcoord
      exact lt_of_lt_of_le hedges.2.1 hdist
    · have hcoord := PiLp.dist_apply_le p q 1
      have hdist : p 1 ≤ dist p q := by
        calc
          p 1 = dist (p 1) (q 1) := by
            rw [hq2]
            simp [abs_of_nonneg (hpsq 1).1]
          _ ≤ dist p q := hcoord
      exact lt_of_lt_of_le hedges.2.2.1 hdist
    · have hcoord := PiLp.dist_apply_le p q 1
      have hdist : 1 - p 1 ≤ dist p q := by
        calc
          1 - p 1 = dist (p 1) (q 1) := by
            rw [hq3]
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hpsq 1).2)]
            ring
          _ ≤ dist p q := hcoord
      exact lt_of_lt_of_le hedges.2.2.2 hdist

private lemma edgeRegion_measurable : MeasurableSet edgeRegion := by
  dsimp [edgeRegion]
  have hsqrt : Measurable (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) :=
    (by fun_prop : Continuous (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2))).measurable
  exact
    (measurableSet_lt hsqrt
      (by fun_prop : Measurable (fun p : ℝ × ℝ => 1 / 2 - |p.1|))).inter
      (measurableSet_lt hsqrt
        (by fun_prop : Measurable (fun p : ℝ × ℝ => 1 / 2 - |p.2|)))

private lemma pairCoord_measurePreserving : MeasurePreserving pairCoord volume volume := by
  let c : Fin 2 → ℝ := fun _ => -(1 / 2)
  have htrans : MeasurePreserving (fun z : Fin 2 → ℝ => z + c) volume volume := by
    exact measurePreserving_add_right (volume : Measure (Fin 2 → ℝ)) c
  have hfin : MeasurePreserving (fun z : Fin 2 → ℝ => (z 0, z 1)) volume volume := by
    simpa [MeasurableEquiv.finTwoArrow] using volume_preserving_finTwoArrow ℝ
  have hcomp := hfin.comp (htrans.comp (PiLp.volume_preserving_ofLp (Fin 2)))
  convert hcomp using 1
  first
    | rfl
    | (funext p; simp [pairCoord, c, sub_eq_add_neg])

private lemma square_volume (square : Set (EuclideanSpace ℝ (Fin 2)))
    (square_def : square = {p | ∀ i : Fin 2, p i ∈ Set.Icc 0 1}) :
    (volume square).toReal = 1 := by
  rw [square_def]
  let box : Set (Fin 2 → ℝ) := Set.Icc (fun _ : Fin 2 => (0 : ℝ)) (fun _ => (1 : ℝ))
  have hset : {p : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, p i ∈ Set.Icc (0 : ℝ) 1} =
      (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp) ⁻¹' box := by
    ext p
    constructor
    · intro hp
      exact ⟨fun i => (hp i).1, fun i => (hp i).2⟩
    · intro hp i
      exact ⟨hp.1 i, hp.2 i⟩
  rw [hset]
  have hbox_meas : NullMeasurableSet box (volume : Measure (Fin 2 → ℝ)) := by
    exact measurableSet_Icc.nullMeasurableSet
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hbox_meas]
  rw [Real.volume_Icc_pi_toReal]
  · norm_num
  · intro i
    norm_num

/--
A dart, thrown at random, hits a square target. Assuming that any two parts of the target of equal area are equally likely to be hit, find the probability that the point hit is nearer to the center than to any edge. Express your answer in the form $(a\sqrt{b}+c)/d$, where $a$, $b$, $c$, $d$ are integers and $b$, $d$ are positive.
-/
theorem putnam_1989_b1
    (square Scloser perimeter: Set (EuclideanSpace ℝ (Fin 2)))
    (center : EuclideanSpace ℝ (Fin 2))
    (square_def : square = {p | ∀ i : Fin 2, p i ∈ Set.Icc 0 1})
    (perimeter_def : perimeter = {p ∈ square | p 0 = 0 ∨ p 0 = 1 ∨ p 1 = 0 ∨ p 1 = 1})
    (center_def : center =  WithLp.toLp 2 (fun i : Fin 2 => 1 / 2))
    (hScloser : Scloser = {p ∈ square | ∀ q ∈ perimeter, dist p center < dist p q}) :
    let (a, b, c, d) := putnam_1989_b1_solution;
    b > 0 ∧ d > 0 ∧ (¬∃ n : ℤ, n^2 = b) ∧
    (volume Scloser).toReal / (volume square).toReal = (a * Real.sqrt b + c) / d := by
  norm_num [putnam_1989_b1_solution]
  constructor
  · intro n hn
    have hle : n ≤ 1 := by nlinarith [sq_nonneg (n - 1), hn]
    have hge : -1 ≤ n := by nlinarith [sq_nonneg (n + 1), hn]
    interval_cases n <;> norm_num at hn
  · have hsquare : (volume square).toReal = 1 := square_volume square square_def
    have hcloser : Scloser = pairCoord ⁻¹' edgeRegion := by
      rw [hScloser, perimeter_def, square_def, center_def]
      simpa [unitSquare, unitPerimeter] using closerSet_eq_pairCoord_preimage
    have hSvol : (volume Scloser).toReal = (4 * Real.sqrt 2 - 5) / 3 := by
      rw [hcloser]
      have hpre := pairCoord_measurePreserving.measure_preimage edgeRegion_measurable.nullMeasurableSet
      rw [hpre, edgeRegion_volume]
      have hnonneg : 0 ≤ (4 * Real.sqrt 2 - 5) / 3 := by nlinarith [area_nonneg]
      rw [ENNReal.toReal_ofReal hnonneg]
    rw [hsquare, hSvol]
    ring
