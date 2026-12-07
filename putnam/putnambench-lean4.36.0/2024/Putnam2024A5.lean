import Mathlib

open MeasureTheory
open scoped ENNReal
open scoped EuclideanGeometry

noncomputable section

private def putnamPoint (theta : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv _ _).symm ![9 * Real.cos theta, 9 * Real.sin theta]

private lemma line_meets_sphere_iff (m z r : ℝ) (hz : z ∈ Set.Ioo 0 1) :
    (line[ℝ, putnamPoint (2 * Real.pi * m - Real.pi * z),
        putnamPoint (2 * Real.pi * m + Real.pi * z)] : Set (EuclideanSpace ℝ (Fin 2))) ∩
        Metric.sphere ((WithLp.equiv _ _).symm ![r, 0]) 1 ≠ ∅ ↔
      |9 * Real.cos (Real.pi * z) - r * Real.cos (2 * Real.pi * m)| ≤ 1 := by
  have hpz : 0 < Real.pi * z := mul_pos Real.pi_pos hz.1
  have hpz' : Real.pi * z < Real.pi := by
    simpa using mul_lt_mul_of_pos_left hz.2 Real.pi_pos
  have hsin : Real.sin (Real.pi * z) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hpz hpz').ne'
  rw [← Set.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨X, hXline, hXsphere⟩
    have hv : (X -ᵥ putnamPoint (2 * Real.pi * m - Real.pi * z)) +ᵥ
        putnamPoint (2 * Real.pi * m - Real.pi * z) ∈
          line[ℝ, putnamPoint (2 * Real.pi * m - Real.pi * z),
            putnamPoint (2 * Real.pi * m + Real.pi * z)] := by
      simpa using hXline
    rw [vadd_left_mem_affineSpan_pair] at hv
    obtain ⟨u, hu⟩ := hv
    have hXeq : AffineMap.lineMap
        (putnamPoint (2 * Real.pi * m - Real.pi * z))
        (putnamPoint (2 * Real.pi * m + Real.pi * z)) u = X := by
      rw [AffineMap.lineMap_apply, hu, vsub_vadd]
    subst X
    have hdot :
        Real.cos (2 * Real.pi * m) *
              (AffineMap.lineMap
                (putnamPoint (2 * Real.pi * m - Real.pi * z))
                (putnamPoint (2 * Real.pi * m + Real.pi * z)) u) 0 +
            Real.sin (2 * Real.pi * m) *
              (AffineMap.lineMap
                (putnamPoint (2 * Real.pi * m - Real.pi * z))
                (putnamPoint (2 * Real.pi * m + Real.pi * z)) u) 1 =
          9 * Real.cos (Real.pi * z) := by
      simp [putnamPoint, AffineMap.lineMap_apply, Real.cos_sub, Real.cos_add,
        Real.sin_sub, Real.sin_add]
      have htrig := Real.sin_sq_add_cos_sq (2 * Real.pi * m)
      have hscaled :
          (Real.sin (2 * Real.pi * m) ^ 2 + Real.cos (2 * Real.pi * m) ^ 2) *
              (Real.cos (Real.pi * z) * 9) = Real.cos (Real.pi * z) * 9 := by
        rw [htrig]
        ring
      ring_nf at hscaled ⊢
      nlinarith [hscaled]
    have hsphere :
        ((AffineMap.lineMap
              (putnamPoint (2 * Real.pi * m - Real.pi * z))
              (putnamPoint (2 * Real.pi * m + Real.pi * z)) u) 0 - r) ^ 2 +
            ((AffineMap.lineMap
              (putnamPoint (2 * Real.pi * m - Real.pi * z))
              (putnamPoint (2 * Real.pi * m + Real.pi * z)) u) 1) ^ 2 = 1 := by
      rw [Metric.mem_sphere, EuclideanSpace.dist_eq] at hXsphere
      let A :=
        (AffineMap.lineMap
          (putnamPoint (2 * Real.pi * m - Real.pi * z))
          (putnamPoint (2 * Real.pi * m + Real.pi * z)) u) 0 - r
      let B :=
        (AffineMap.lineMap
          (putnamPoint (2 * Real.pi * m - Real.pi * z))
          (putnamPoint (2 * Real.pi * m + Real.pi * z)) u) 1
      have hsqrt : Real.sqrt (A ^ 2 + B ^ 2) = 1 := by
        simpa [A, B, Fin.sum_univ_two, Real.dist_eq, sq_abs] using hXsphere
      have hsqroot := Real.sq_sqrt (show 0 ≤ A ^ 2 + B ^ 2 by positivity)
      dsimp [A, B] at hsqroot hsqrt ⊢
      nlinarith
    rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg
        (Real.sin (2 * Real.pi * m) *
              ((AffineMap.lineMap
                (putnamPoint (2 * Real.pi * m - Real.pi * z))
                (putnamPoint (2 * Real.pi * m + Real.pi * z)) u) 0 - r) -
            Real.cos (2 * Real.pi * m) *
              (AffineMap.lineMap
                (putnamPoint (2 * Real.pi * m - Real.pi * z))
                (putnamPoint (2 * Real.pi * m + Real.pi * z)) u) 1),
        Real.sin_sq_add_cos_sq (2 * Real.pi * m)]
  · intro hgap
    let g := 9 * Real.cos (Real.pi * z) - r * Real.cos (2 * Real.pi * m)
    let q := Real.sqrt (1 - g ^ 2)
    let X : EuclideanSpace ℝ (Fin 2) :=
      (WithLp.equiv _ _).symm
        ![r + g * Real.cos (2 * Real.pi * m) - q * Real.sin (2 * Real.pi * m),
          g * Real.sin (2 * Real.pi * m) + q * Real.cos (2 * Real.pi * m)]
    refine ⟨X, ?_, ?_⟩
    · let u :=
        (-r * Real.sin (2 * Real.pi * m) + q + 9 * Real.sin (Real.pi * z)) /
          (18 * Real.sin (Real.pi * z))
      have hline : AffineMap.lineMap
          (putnamPoint (2 * Real.pi * m - Real.pi * z))
          (putnamPoint (2 * Real.pi * m + Real.pi * z)) u = X := by
        apply (WithLp.equiv _ _).injective
        ext i
        fin_cases i <;>
          simp [X, u, putnamPoint, AffineMap.lineMap_apply, Real.cos_sub, Real.cos_add,
            Real.sin_sub, Real.sin_add]
        all_goals
          field_simp
          dsimp [g]
          have htrig := Real.sin_sq_add_cos_sq (2 * Real.pi * m)
          have hscaled :
              (Real.sin (2 * Real.pi * m) ^ 2 + Real.cos (2 * Real.pi * m) ^ 2) *
                  (r * Real.sin (Real.pi * z) * 18) =
                r * Real.sin (Real.pi * z) * 18 := by
            rw [htrig]
            ring
          ring_nf at hscaled ⊢ <;> nlinarith [hscaled]
      rw [← hline]
      exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    · rw [Metric.mem_sphere, EuclideanSpace.dist_eq]
      have hg2 : g ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one g).2 hgap
      have hq2 : q ^ 2 = 1 - g ^ 2 := by
        dsimp [q]
        rw [Real.sq_sqrt (by linarith)]
      have htrig := Real.sin_sq_add_cos_sq (2 * Real.pi * m)
      rw [show ∑ i, dist (X i) (((WithLp.equiv _ _).symm ![r, 0]) i) ^ 2 = 1 by
        simp [Fin.sum_univ_two, X, Real.dist_eq, sq_abs]
        ring_nf at hq2 htrig ⊢
        nlinarith [hq2, htrig]]
      norm_num

private def circleRep (x : UnitAddCircle) : ℝ :=
  AddCircle.liftIoc 1 0 id x

private def halfCircleRep (x : UnitAddCircle) : UnitAddCircle :=
  (circleRep x / 2 : ℝ)

private lemma circleRep_mem (x : UnitAddCircle) : circleRep x ∈ Set.Ioc (0 : ℝ) 1 := by
  simpa [circleRep] using! (AddCircle.equivIoc 1 0 x).property

private lemma circleRep_coe (x : UnitAddCircle) :
    (circleRep x : UnitAddCircle) = x := by
  change (AddCircle.equivIoc 1 0).symm (AddCircle.equivIoc 1 0 x) = x
  exact (AddCircle.equivIoc 1 0).symm_apply_apply x

private def circleCos : UnitAddCircle → ℝ :=
  AddCircle.liftIoc 1 0 (fun x : ℝ => Real.cos (2 * Real.pi * x))

private lemma circleCos_coe (x : ℝ) :
    circleCos (x : UnitAddCircle) = Real.cos (2 * Real.pi * x) := by
  let y := circleRep (x : UnitAddCircle)
  have hy : y ∈ Set.Ioc (0 : ℝ) 1 := circleRep_mem _
  have hquot : (y : UnitAddCircle) = (x : UnitAddCircle) := circleRep_coe _
  have hmem : y - x ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    QuotientAddGroup.eq_iff_sub_mem.mp hquot
  rw [AddSubgroup.mem_zmultiples_iff] at hmem
  obtain ⟨n, hn⟩ := hmem
  rw [zsmul_eq_mul, mul_one] at hn
  have hyn : y = x + (n : ℝ) := by linarith
  have hyx : 2 * Real.pi * y = 2 * Real.pi * x + (n : ℝ) * (2 * Real.pi) := by
    rw [hyn]
    ring
  rw [← hquot, circleCos, AddCircle.liftIoc_zero_coe_apply hy, hyx,
    Real.cos_add_int_mul_two_pi]

private def circlePoint : UnitAddCircle → EuclideanSpace ℝ (Fin 2) :=
  AddCircle.liftIoc 1 0 (fun x : ℝ => putnamPoint (2 * Real.pi * x))

private lemma circlePoint_coe (x : ℝ) :
    circlePoint (x : UnitAddCircle) = putnamPoint (2 * Real.pi * x) := by
  let y := circleRep (x : UnitAddCircle)
  have hy : y ∈ Set.Ioc (0 : ℝ) 1 := circleRep_mem _
  have hquot : (y : UnitAddCircle) = (x : UnitAddCircle) := circleRep_coe _
  have hmem : y - x ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    QuotientAddGroup.eq_iff_sub_mem.mp hquot
  rw [AddSubgroup.mem_zmultiples_iff] at hmem
  obtain ⟨n, hn⟩ := hmem
  rw [zsmul_eq_mul, mul_one] at hn
  have hyn : y = x + (n : ℝ) := by linarith
  have hyx : 2 * Real.pi * y = 2 * Real.pi * x + (n : ℝ) * (2 * Real.pi) := by
    rw [hyn]
    ring
  rw [← hquot, circlePoint, AddCircle.liftIoc_zero_coe_apply hy]
  apply (WithLp.equiv _ _).injective
  ext i
  fin_cases i
  · simp [putnamPoint, hyx, Real.cos_add_int_mul_two_pi]
  · simp [putnamPoint, hyx, Real.sin_add_int_mul_two_pi]

private lemma circleCos_continuous : Continuous circleCos := by
  apply AddCircle.liftIoc_zero_continuous
  · simp [circleCos]
  · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn

private lemma volume_singleton_unit_zero :
    volume ({0} : Set UnitAddCircle) = 0 := by
  rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
  norm_num

private lemma circleRep_measurable : Measurable circleRep := by
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable

private lemma halfCircleRep_measurable : Measurable halfCircleRep := by
  exact AddCircle.measurable_mk'.comp (circleRep_measurable.div_const 2)

private lemma measurePreserving_shift : MeasurePreserving
    (fun p : UnitAddCircle × UnitAddCircle => (p.1 + halfCircleRep p.2, p.2))
    (volume.prod volume) (volume.prod volume) := by
  have hskew : MeasurePreserving
      (fun p : UnitAddCircle × UnitAddCircle => (p.1, halfCircleRep p.1 + p.2))
      (volume.prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id volume).skew_product
      (g := fun d x => halfCircleRep d + x) ?_ ?_
    · exact (halfCircleRep_measurable.comp measurable_fst).add measurable_snd
    · exact Filter.Eventually.of_forall fun d =>
        (measurePreserving_add_left volume (halfCircleRep d)).map_eq
  have hswap : MeasurePreserving
      (fun p : UnitAddCircle × UnitAddCircle => (p.2, p.1))
      (volume.prod volume) (volume.prod volume) := by
    refine ⟨measurable_swap, ?_⟩
    exact Measure.prod_swap
  convert hswap.comp (hskew.comp hswap) using 1
  ext p <;> simp [Function.comp_apply, add_comm]

private lemma measurePreserving_chordCoordinates : MeasurePreserving
    (fun p : UnitAddCircle × UnitAddCircle =>
      (p.1 + halfCircleRep (p.2 - p.1), p.2 - p.1))
    (volume.prod volume) (volume.prod volume) := by
  exact measurePreserving_shift.comp (measurePreserving_prod_sub volume volume)

private def realChordCoordinates (p : ℝ × ℝ) : UnitAddCircle × UnitAddCircle :=
  let d : UnitAddCircle := (p.2 : UnitAddCircle) - (p.1 : UnitAddCircle)
  ((p.1 : UnitAddCircle) + halfCircleRep d, d)

private lemma measurePreserving_realChordCoordinates : MeasurePreserving
    realChordCoordinates
    ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1)))
    (volume.prod volume) := by
  have hmk := (AddCircle.measurePreserving_mk 1 0).prod
    (AddCircle.measurePreserving_mk 1 0)
  simpa only [zero_add] using! measurePreserving_chordCoordinates.comp hmk

private def chordFiber (a : ℝ) : Set UnitAddCircle :=
  {d | |9 * Real.cos (Real.pi * circleRep d) - a| ≤ 1}

private lemma chordFiber_measurable (a : ℝ) : MeasurableSet (chordFiber a) := by
  apply measurableSet_le
  · exact
      ((measurable_const.mul
        (Real.measurable_cos.comp (measurable_const.mul circleRep_measurable))).sub
        measurable_const).abs
  · exact measurable_const

private def chordLength (a : ℝ) : ℝ :=
  (Real.arccos ((a - 1) / 9) - Real.arccos ((a + 1) / 9)) / Real.pi

private def chordNumerator (a : ℝ) : ℝ :=
  Real.arcsin ((a + 1) / 9) - Real.arcsin ((a - 1) / 9)

private lemma chordNumerator_even (a : ℝ) : chordNumerator (-a) = chordNumerator a := by
  simp only [chordNumerator]
  rw [show (-a + 1) / 9 = -((a - 1) / 9) by ring,
    show (-a - 1) / 9 = -((a + 1) / 9) by ring,
    Real.arcsin_neg, Real.arcsin_neg]
  ring

private lemma chordLength_eq (a : ℝ) :
    chordLength a = chordNumerator a / Real.pi := by
  simp only [chordLength, chordNumerator, Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

private lemma chordNumerator_strictMono :
    StrictMonoOn chordNumerator (Set.Icc (0 : ℝ) 8) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 8)
  · exact
      ((Real.continuous_arcsin.comp
        ((continuous_id.add continuous_const).div_const 9)).sub
        (Real.continuous_arcsin.comp
          ((continuous_id.sub continuous_const).div_const 9))).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    have hp_ne_neg : (x + 1) / 9 ≠ (-1 : ℝ) := by linarith [hx.1, hx.2]
    have hp_ne_one : (x + 1) / 9 ≠ (1 : ℝ) := by linarith [hx.1, hx.2]
    have hm_ne_neg : (x - 1) / 9 ≠ (-1 : ℝ) := by linarith [hx.1, hx.2]
    have hm_ne_one : (x - 1) / 9 ≠ (1 : ℝ) := by linarith [hx.1, hx.2]
    have hp := (Real.hasDerivAt_arcsin hp_ne_neg hp_ne_one).comp x
      (((hasDerivAt_id x).add_const 1).div_const 9)
    have hm := (Real.hasDerivAt_arcsin hm_ne_neg hm_ne_one).comp x
      (((hasDerivAt_id x).sub_const 1).div_const 9)
    rw [show deriv chordNumerator x =
        (1 / Real.sqrt (1 - ((x + 1) / 9) ^ 2)) * (1 / 9) -
          (1 / Real.sqrt (1 - ((x - 1) / 9) ^ 2)) * (1 / 9) by
      exact (hp.sub hm).deriv]
    have hplus : 0 < 1 - ((x + 1) / 9) ^ 2 := by nlinarith [hx.1, hx.2]
    have hminus : 0 < 1 - ((x - 1) / 9) ^ 2 := by nlinarith [hx.1, hx.2]
    have hlt : 1 - ((x + 1) / 9) ^ 2 < 1 - ((x - 1) / 9) ^ 2 := by
      nlinarith [hx.1]
    have hsqrt : Real.sqrt (1 - ((x + 1) / 9) ^ 2) <
        Real.sqrt (1 - ((x - 1) / 9) ^ 2) := by gcongr
    have hinv := one_div_lt_one_div_of_lt (Real.sqrt_pos.2 hplus) hsqrt
    nlinarith

private lemma chordLength_min (a : ℝ) (ha : |a| ≤ 8) :
    chordLength 0 ≤ chordLength a := by
  have ha' : -8 ≤ a ∧ a ≤ 8 := abs_le.mp ha
  by_cases h : 0 ≤ a
  · have hN := chordNumerator_strictMono.monotoneOn
      (show 0 ∈ Set.Icc (0 : ℝ) 8 by norm_num) ⟨h, ha'.2⟩ h
    rw [chordLength_eq, chordLength_eq]
    exact div_le_div_of_nonneg_right hN Real.pi_pos.le
  · have hna : 0 ≤ -a := le_of_lt (neg_pos.2 (lt_of_not_ge h))
    have hN := chordNumerator_strictMono.monotoneOn
      (show 0 ∈ Set.Icc (0 : ℝ) 8 by norm_num)
      ⟨hna, by linarith [ha'.1]⟩ hna
    rw [chordLength_eq, chordLength_eq, ← chordNumerator_even a]
    exact div_le_div_of_nonneg_right hN Real.pi_pos.le

private lemma chordLength_strict_min (a : ℝ) (ha : |a| ≤ 8) (ha0 : a ≠ 0) :
    chordLength 0 < chordLength a := by
  have ha' : -8 ≤ a ∧ a ≤ 8 := abs_le.mp ha
  by_cases h : 0 < a
  · have hN := chordNumerator_strictMono
      (show 0 ∈ Set.Icc (0 : ℝ) 8 by norm_num) ⟨h.le, ha'.2⟩ h
    rw [chordLength_eq, chordLength_eq]
    exact (div_lt_div_iff_of_pos_right Real.pi_pos).2 hN
  · have hna : 0 < -a :=
      neg_pos.2 (lt_of_le_of_ne (le_of_not_gt h) (by simpa [eq_comm] using ha0))
    have hN := chordNumerator_strictMono
      (show 0 ∈ Set.Icc (0 : ℝ) 8 by norm_num)
      ⟨hna.le, by linarith [ha'.1]⟩ hna
    rw [chordLength_eq, chordLength_eq, ← chordNumerator_even a]
    exact (div_lt_div_iff_of_pos_right Real.pi_pos).2 hN

private lemma chordFiber_volume (a : ℝ) (ha : |a| ≤ 8) :
    volume (chordFiber a) = ENNReal.ofReal (chordLength a) := by
  let lo := Real.arccos ((a + 1) / 9) / Real.pi
  let hi := Real.arccos ((a - 1) / 9) / Real.pi
  have hlo0 : 0 ≤ lo := div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
  have hhi1 : hi ≤ 1 := by
    apply (div_le_one Real.pi_pos).2
    exact Real.arccos_le_pi _
  have hscalar : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |9 * Real.cos (Real.pi * x) - a| ≤ 1 ↔ lo ≤ x ∧ x ≤ hi := by
    intro x hx
    dsimp [lo, hi]
    have habs := ha
    have hlo : -1 ≤ (a - 1) / 9 := by rw [abs_le] at habs; linarith
    have hlo' : (a - 1) / 9 ≤ 1 := by rw [abs_le] at habs; linarith
    have hhi : -1 ≤ (a + 1) / 9 := by rw [abs_le] at habs; linarith
    have hhi' : (a + 1) / 9 ≤ 1 := by rw [abs_le] at habs; linarith
    have hpx : Real.pi * x ∈ Set.Icc 0 Real.pi := by
      exact ⟨mul_nonneg Real.pi_pos.le hx.1,
        (mul_le_iff_le_one_right Real.pi_pos).2 hx.2⟩
    have hal : Real.arccos ((a - 1) / 9) ∈ Set.Icc 0 Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hau : Real.arccos ((a + 1) / 9) ∈ Set.Icc 0 Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    rw [abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · apply (div_le_iff₀ Real.pi_pos).2
        rw [mul_comm]
        calc
          Real.arccos ((a + 1) / 9) ≤ Real.arccos (Real.cos (Real.pi * x)) :=
            Real.arccos_le_arccos (by linarith)
          _ = Real.pi * x := Real.arccos_cos hpx.1 hpx.2
      · apply (le_div_iff₀ Real.pi_pos).2
        rw [mul_comm]
        calc
          Real.pi * x = Real.arccos (Real.cos (Real.pi * x)) :=
            (Real.arccos_cos hpx.1 hpx.2).symm
          _ ≤ Real.arccos ((a - 1) / 9) :=
            Real.arccos_le_arccos (by linarith)
    · rintro ⟨h1, h2⟩
      constructor
      · have hangle : Real.pi * x ≤ Real.arccos ((a - 1) / 9) := by
          simpa [mul_comm] using (le_div_iff₀ Real.pi_pos).1 h2
        have hh := Real.cos_le_cos_of_nonneg_of_le_pi hpx.1 hal.2 hangle
        rw [Real.cos_arccos hlo hlo'] at hh
        linarith
      · have hangle : Real.arccos ((a + 1) / 9) ≤ Real.pi * x := by
          simpa [mul_comm] using (div_le_iff₀ Real.pi_pos).1 h1
        have hh := Real.cos_le_cos_of_nonneg_of_le_pi hau.1 hpx.2 hangle
        rw [Real.cos_arccos hhi hhi'] at hh
        linarith
  rw [AddCircle.add_projection_respects_measure 1 0 (chordFiber_measurable a)]
  have hae :
      (QuotientAddGroup.mk ⁻¹' chordFiber a ∩ Set.Ioc 0 (0 + 1) : Set ℝ) =ᵐ[volume]
        Set.Icc lo hi := by
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx0
    simp only [Set.mem_inter_iff, Set.mem_preimage, zero_add]
    constructor
    · rintro ⟨hxf, hxI⟩
      have hxcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hxI.1.le, hxI.2⟩
      have hrep : circleRep (x : UnitAddCircle) = x :=
        AddCircle.liftIoc_zero_coe_apply hxI
      exact (hscalar x hxcc).1 (by simpa [chordFiber, hrep] using hxf)
    · intro hxlh
      have hxI : x ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne (hlo0.trans hxlh.1) (Ne.symm hx0), hxlh.2.trans hhi1⟩
      refine ⟨?_, hxI⟩
      have hrep : circleRep (x : UnitAddCircle) = x :=
        AddCircle.liftIoc_zero_coe_apply hxI
      simpa [chordFiber, hrep] using
        (hscalar x ⟨hxI.1.le, hxI.2⟩).2 hxlh
  rw [measure_congr hae, Real.volume_Icc]
  congr 1
  dsimp [lo, hi, chordLength]
  field_simp <;> ring

private def chordEvent (r : ℝ) : Set (UnitAddCircle × UnitAddCircle) :=
  {p | p.2 ∈ chordFiber (r * circleCos p.1)}

private lemma chordEvent_measurable (r : ℝ) : MeasurableSet (chordEvent r) := by
  change MeasurableSet
    {p : UnitAddCircle × UnitAddCircle |
      |9 * Real.cos (Real.pi * circleRep p.2) - r * circleCos p.1| ≤ 1}
  apply measurableSet_le
  · exact
      ((measurable_const.mul
        (Real.measurable_cos.comp
          (measurable_const.mul (circleRep_measurable.comp measurable_snd)))).sub
        (measurable_const.mul (circleCos_continuous.measurable.comp measurable_fst))).abs
  · exact measurable_const

private lemma abs_circleCos_le_one (m : UnitAddCircle) : |circleCos m| ≤ 1 := by
  obtain ⟨x, -, rfl⟩ := AddCircle.eq_coe_Ico m
  rw [circleCos_coe]
  exact Real.abs_cos_le_one (2 * Real.pi * x)

private lemma chordLength_continuous : Continuous chordLength := by
  exact
    ((Real.continuous_arccos.comp
      ((continuous_id.sub continuous_const).div_const 9)).sub
      (Real.continuous_arccos.comp
        ((continuous_id.add continuous_const).div_const 9))).div_const Real.pi

private lemma chordLength_zero_pos : 0 < chordLength 0 := by
  apply div_pos
  · apply sub_pos.mpr
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  · exact Real.pi_pos

private lemma chordEvent_volume (r : ℝ) (hr : r ∈ Set.Icc 0 8) :
    volume (chordEvent r) =
      ∫⁻ m : UnitAddCircle, ENNReal.ofReal (chordLength (r * circleCos m)) := by
  rw [MeasureTheory.Measure.volume_eq_prod]
  rw [Measure.prod_apply (chordEvent_measurable r)]
  apply lintegral_congr
  intro m
  change volume (chordFiber (r * circleCos m)) = _
  apply chordFiber_volume
  rw [abs_mul]
  calc
    |r| * |circleCos m| ≤ |r| * 1 :=
      mul_le_mul_of_nonneg_left (abs_circleCos_le_one m) (abs_nonneg r)
    _ = r := by rw [mul_one, abs_of_nonneg hr.1]
    _ ≤ 8 := hr.2

private lemma chordEvent_strict_min (r : ℝ) (hr : r ∈ Set.Icc 0 8) (hr0 : r ≠ 0) :
    volume (chordEvent 0) < volume (chordEvent r) := by
  rw [chordEvent_volume 0 (by norm_num), chordEvent_volume r hr]
  let good : Set UnitAddCircle := {m | circleCos m ≠ 0}
  have hgood_open : IsOpen good := by
    exact isOpen_ne.preimage circleCos_continuous
  have hgood_nonempty : good.Nonempty := by
    refine ⟨0, ?_⟩
    change circleCos (0 : UnitAddCircle) ≠ 0
    rw [show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) by rfl, circleCos_coe]
    norm_num
  have hgood_pos : volume good ≠ 0 :=
    (hgood_open.measure_pos volume hgood_nonempty).ne'
  have hmeas : Measurable
      (fun m : UnitAddCircle => ENNReal.ofReal (chordLength (r * circleCos m))) := by
    exact ENNReal.measurable_ofReal.comp
      (chordLength_continuous.measurable.comp
        (measurable_const.mul circleCos_continuous.measurable))
  apply lintegral_strict_mono_of_ae_le_of_ae_lt_on hmeas.aemeasurable
  · simp [UnitAddCircle.measure_univ]
  · exact Filter.Eventually.of_forall fun m => by
      simp only [zero_mul]
      apply ENNReal.ofReal_le_ofReal
      apply chordLength_min
      rw [abs_mul]
      calc
        |r| * |circleCos m| ≤ |r| * 1 :=
          mul_le_mul_of_nonneg_left (abs_circleCos_le_one m) (abs_nonneg r)
        _ = r := by rw [mul_one, abs_of_nonneg hr.1]
        _ ≤ 8 := hr.2
  · exact hgood_pos
  · exact Filter.Eventually.of_forall fun m hm => by
      simp only [zero_mul]
      have ha : |r * circleCos m| ≤ 8 := by
        rw [abs_mul]
        calc
          |r| * |circleCos m| ≤ |r| * 1 :=
            mul_le_mul_of_nonneg_left (abs_circleCos_le_one m) (abs_nonneg r)
          _ = r := by rw [mul_one, abs_of_nonneg hr.1]
          _ ≤ 8 := hr.2
      have ha0 : r * circleCos m ≠ 0 := mul_ne_zero hr0 hm
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg chordLength_zero_pos.le).2
        (chordLength_strict_min _ ha ha0)

private lemma isIntersecting_iff_mem_chordEvent
    (IsIntersecting : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop)
    (IsIntersecting_def : ∀ r P Q,
      IsIntersecting r P Q ↔ (line[ℝ, P, Q] : Set (EuclideanSpace ℝ (Fin 2))) ∩
        Metric.sphere ((WithLp.equiv _ _).symm ![r, 0]) 1 ≠ ∅)
    (r s t : ℝ) (hs : s ∈ Set.Ioc 0 1) (ht : t ∈ Set.Ioc 0 1)
    (hd : (t : UnitAddCircle) - (s : UnitAddCircle) ≠ 0) :
    IsIntersecting r (putnamPoint (2 * Real.pi * s))
        (putnamPoint (2 * Real.pi * t)) ↔
      realChordCoordinates (s, t) ∈ chordEvent r := by
  let d : UnitAddCircle := (t : UnitAddCircle) - (s : UnitAddCircle)
  let z : ℝ := circleRep d
  have hzI : z ∈ Set.Ioc (0 : ℝ) 1 := by
    simpa [z] using circleRep_mem d
  have hz1 : z ≠ 1 := by
    intro h
    apply hd
    change d = 0
    rw [← circleRep_coe d]
    change (z : UnitAddCircle) = 0
    rw [h]
    norm_num
  have hz : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hzI.1, lt_of_le_of_ne hzI.2 hz1⟩
  have hst : (t : UnitAddCircle) = ((s + z : ℝ) : UnitAddCircle) := by
    calc
      (t : UnitAddCircle) = (s : UnitAddCircle) + d := by
        dsimp [d]
        abel
      _ = (s : UnitAddCircle) + (z : UnitAddCircle) := by
        rw [circleRep_coe d]
      _ = ((s + z : ℝ) : UnitAddCircle) := by simp
  have hpoint :
      putnamPoint (2 * Real.pi * t) = putnamPoint (2 * Real.pi * (s + z)) := by
    rw [← circlePoint_coe t, ← circlePoint_coe (s + z), hst]
  rw [IsIntersecting_def, hpoint]
  have hgeom := line_meets_sphere_iff (s + z / 2) z r hz
  have harg1 : 2 * Real.pi * (s + z / 2) - Real.pi * z = 2 * Real.pi * s := by ring
  have harg2 : 2 * Real.pi * (s + z / 2) + Real.pi * z =
      2 * Real.pi * (s + z) := by ring
  have hleft :
      (line[ℝ, putnamPoint (2 * Real.pi * s), putnamPoint (2 * Real.pi * (s + z))] :
          Set (EuclideanSpace ℝ (Fin 2))) ∩
          Metric.sphere ((WithLp.equiv _ _).symm ![r, 0]) 1 ≠ ∅ ↔
        |9 * Real.cos (Real.pi * z) -
          r * Real.cos (2 * Real.pi * (s + z / 2))| ≤ 1 := by
    simpa only [harg1, harg2] using hgeom
  rw [hleft]
  change (|9 * Real.cos (Real.pi * z) -
      r * Real.cos (2 * Real.pi * (s + z / 2))| ≤ 1 ↔
    |9 * Real.cos (Real.pi * z) -
      r * circleCos ((s : UnitAddCircle) + halfCircleRep d)| ≤ 1)
  have hm : (s : UnitAddCircle) + halfCircleRep d =
      ((s + z / 2 : ℝ) : UnitAddCircle) := by
    simp [halfCircleRep, z]
  rw [hm, circleCos_coe]

private lemma probIntersect_eq_chordEvent
    (IsIntersecting : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop)
    (IsIntersecting_def : ∀ r P Q,
      IsIntersecting r P Q ↔ (line[ℝ, P, Q] : Set (EuclideanSpace ℝ (Fin 2))) ∩
        Metric.sphere ((WithLp.equiv _ _).symm ![r, 0]) 1 ≠ ∅)
    (ProbIntersect : ℝ → ℝ≥0∞)
    (ProbIntersect_def : ∀ r,
      ProbIntersect r = volume {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧
        IsIntersecting r
          ((WithLp.equiv _ _).symm
            ![9 * Real.cos (2 * Real.pi * p.1), 9 * Real.sin (2 * Real.pi * p.1)])
          ((WithLp.equiv _ _).symm
            ![9 * Real.cos (2 * Real.pi * p.2), 9 * Real.sin (2 * Real.pi * p.2)]) })
    (r : ℝ) : ProbIntersect r = volume (chordEvent r) := by
  rw [ProbIntersect_def]
  change volume {p : ℝ × ℝ |
      p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧
        IsIntersecting r (putnamPoint (2 * Real.pi * p.1))
          (putnamPoint (2 * Real.pi * p.2))} = _
  let rect : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1
  let actual : Set (ℝ × ℝ) := {p |
    p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioc (0 : ℝ) 1 ∧
      IsIntersecting r (putnamPoint (2 * Real.pi * p.1))
        (putnamPoint (2 * Real.pi * p.2))}
  let model : Set (ℝ × ℝ) := {p |
    p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioc (0 : ℝ) 1 ∧
      realChordCoordinates p ∈ chordEvent r}
  have hboundary :
      volume {p : ℝ × ℝ |
        p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧
          IsIntersecting r (putnamPoint (2 * Real.pi * p.1))
            (putnamPoint (2 * Real.pi * p.2))} = volume actual := by
    have hfst : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
      rw [ae_iff, Measure.volume_eq_prod ℝ ℝ,
        Measure.prod_apply_symm (by measurability)]
      simp
    have hsnd : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
      rw [ae_iff, Measure.volume_eq_prod ℝ ℝ,
        Measure.prod_apply (by measurability)]
      simp
    apply measure_congr
    filter_upwards [hfst, hsnd] with p hp1 hp2
    simp only [Set.mem_setOf_eq, actual]
    constructor
    · rintro ⟨hp1I, hp2I, hP⟩
      exact ⟨⟨lt_of_le_of_ne hp1I.1 (Ne.symm hp1), hp1I.2⟩,
        ⟨lt_of_le_of_ne hp2I.1 (Ne.symm hp2), hp2I.2⟩, hP⟩
    · rintro ⟨hp1I, hp2I, hP⟩
      exact ⟨⟨hp1I.1.le, hp1I.2⟩, ⟨hp2I.1.le, hp2I.2⟩, hP⟩
  rw [hboundary]
  have hrect : MeasurableSet rect := measurableSet_Ioc.prod measurableSet_Ioc
  have hsource :
      (volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Ioc (0 : ℝ) 1)) = volume.restrict rect := by
    exact Measure.prod_restrict _ _
  have hzero :
      volume ({q : UnitAddCircle × UnitAddCircle | q.2 = 0}) = 0 := by
    rw [Measure.volume_eq_prod UnitAddCircle UnitAddCircle,
      Measure.prod_apply (by measurability)]
    simp [volume_singleton_unit_zero]
  have hdiag_source :
      ∀ᵐ p ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) 1))),
        (p.2 : UnitAddCircle) - (p.1 : UnitAddCircle) ≠ 0 := by
    rw [ae_iff]
    simpa [realChordCoordinates] using
      measurePreserving_realChordCoordinates.quasiMeasurePreserving.preimage_null hzero
  rw [hsource] at hdiag_source
  have hdiag : ∀ᵐ p ∂volume,
      p ∈ rect → (p.2 : UnitAddCircle) - (p.1 : UnitAddCircle) ≠ 0 :=
    (ae_restrict_iff' hrect).1 hdiag_source
  have hactual_model : volume actual = volume model := by
    apply measure_congr
    filter_upwards [hdiag] with p hp
    by_cases hpr : p ∈ rect
    · have hp1 : p.1 ∈ Set.Ioc (0 : ℝ) 1 := hpr.1
      have hp2 : p.2 ∈ Set.Ioc (0 : ℝ) 1 := hpr.2
      have heq := isIntersecting_iff_mem_chordEvent
        IsIntersecting IsIntersecting_def r p.1 p.2 hp1 hp2 (hp hpr)
      change ((p.1 ∈ Set.Ioc (0 : ℝ) 1) ∧ (p.2 ∈ Set.Ioc (0 : ℝ) 1) ∧
          IsIntersecting r (putnamPoint (2 * Real.pi * p.1))
            (putnamPoint (2 * Real.pi * p.2)) ↔
        (p.1 ∈ Set.Ioc (0 : ℝ) 1) ∧ (p.2 ∈ Set.Ioc (0 : ℝ) 1) ∧
          realChordCoordinates p ∈ chordEvent r)
      simp only [hp1, hp2, true_and]
      exact heq
    · have hn : ¬(p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioc (0 : ℝ) 1) := hpr
      change ((p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioc (0 : ℝ) 1 ∧
          IsIntersecting r (putnamPoint (2 * Real.pi * p.1))
            (putnamPoint (2 * Real.pi * p.2))) ↔
        (p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioc (0 : ℝ) 1 ∧
          realChordCoordinates p ∈ chordEvent r))
      constructor <;> intro h <;> exact (hn ⟨h.1, h.2.1⟩).elim
  rw [hactual_model]
  have hmodel : model = rect ∩ realChordCoordinates ⁻¹' chordEvent r := by
    ext p
    simp [model, rect, and_assoc]
  rw [hmodel]
  have hrestrict :
      (volume.restrict rect) (realChordCoordinates ⁻¹' chordEvent r) =
        volume (rect ∩ realChordCoordinates ⁻¹' chordEvent r) := by
    have hpre : MeasurableSet (realChordCoordinates ⁻¹' chordEvent r) :=
      measurePreserving_realChordCoordinates.measurable (chordEvent_measurable r)
    rw [Measure.restrict_apply hpre] <;> ac_rfl
  rw [← hrestrict]
  rw [← hsource]
  rw [Measure.volume_eq_prod UnitAddCircle UnitAddCircle]
  rw [← measurePreserving_realChordCoordinates.map_eq,
    Measure.map_apply measurePreserving_realChordCoordinates.measurable
      (chordEvent_measurable r)]

--{0}
/--
Consider a circle $\Omega$ with radius $9$ and center at the origin $(0, 0)$ and a disk $\Delta$ with radius $1$ and center at $(r, 0)$ where $0 \le r \le 8$. Two points $P$ and $Q$ are chosen independently and uniformly at random
on $\Omega$. Which value(s) of $r$ minimize the probability that the chord $\overline{PQ}$ intersects $\Delta$?
-/
theorem putnam_2024_a5
    (IsIntersecting : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop)
    (IsIntersecting_def : ∀ r P Q,
      IsIntersecting r P Q ↔ (line[ℝ,P,Q] : Set (EuclideanSpace ℝ (Fin 2)))
      ∩ Metric.sphere ((WithLp.equiv _ _).symm ![r, 0]) 1 ≠ ∅)
    (ProbIntersect : ℝ → ℝ≥0∞)
    (ProbIntersect_def : ∀ r,
      ProbIntersect r = volume {(s, t) : ℝ × ℝ | s ∈ Set.Icc 0 1 ∧ t ∈ Set.Icc 0 1 ∧
        IsIntersecting r
          ((WithLp.equiv _ _).symm ![9 * Real.cos (2 * Real.pi * s), 9 * Real.sin (2 * Real.pi * s)])
          ((WithLp.equiv _ _).symm ![9 * Real.cos (2 * Real.pi * t), 9 * Real.sin (2 * Real.pi * t)]) }) :
    {r | r ∈ Set.Icc 0 8 ∧ ProbIntersect r = ⨅ x ∈ Set.Icc 0 8, ProbIntersect x} =
      (({0}) : Set ℝ ) := by
  have hprob : ∀ r, ProbIntersect r = volume (chordEvent r) :=
    probIntersect_eq_chordEvent IsIntersecting IsIntersecting_def
      ProbIntersect ProbIntersect_def
  have hmin : ∀ x ∈ Set.Icc (0 : ℝ) 8, ProbIntersect 0 ≤ ProbIntersect x := by
    intro x hx
    by_cases hx0 : x = 0
    · subst x
      rfl
    · rw [hprob 0, hprob x]
      exact (chordEvent_strict_min x hx hx0).le
  have hinf : (⨅ x ∈ Set.Icc (0 : ℝ) 8, ProbIntersect x) = ProbIntersect 0 := by
    apply le_antisymm
    · exact iInf_le_of_le 0 (iInf_le_of_le (by norm_num : (0 : ℝ) ∈ Set.Icc 0 8) le_rfl)
    · exact le_iInf fun x => le_iInf fun hx => hmin x hx
  ext r
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hr, heq⟩
    by_contra hr0
    have hstrict : ProbIntersect 0 < ProbIntersect r := by
      rw [hprob 0, hprob r]
      exact chordEvent_strict_min r hr hr0
    have hre : ProbIntersect r = ProbIntersect 0 := heq.trans hinf
    exact hstrict.ne hre.symm
  · intro hr
    subst r
    exact ⟨by norm_num, hinf.symm⟩
