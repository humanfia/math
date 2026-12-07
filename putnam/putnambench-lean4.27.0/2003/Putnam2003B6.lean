import Mathlib

open Set MeasureTheory

private lemma putnam_2003_b6_mul_le_abs_of_abs_le_one {c t : ℝ} (hc : |c| ≤ 1) :
    c * t ≤ |t| := by
  calc
    c * t ≤ |c * t| := le_abs_self _
    _ = |c| * |t| := abs_mul _ _
    _ ≤ 1 * |t| := by
      exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ = |t| := one_mul _

private lemma putnam_2003_b6_coeffs_exist
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    ∃ A B C : ℝ,
      |A| ≤ 1 ∧ |B| ≤ 1 ∧ |C| ≤ 1 ∧
      p * A + q * C = (1 / 2 : ℝ) ∧
      p * C + q * B = (-1 / 2 : ℝ) := by
  by_cases hqp : q ≤ p
  · have hp_pos : 0 < p := by
      nlinarith
    let C : ℝ := (q - p) / (2 * p)
    let A : ℝ := 1 - (p - q) ^ 2 / (2 * p ^ 2)
    let B : ℝ := -1
    refine ⟨A, B, C, ?_, ?_, ?_, ?_, ?_⟩
    · have hA_nonneg : 0 ≤ A := by
        dsimp [A]
        have hsq : (p - q) ^ 2 ≤ p ^ 2 := by
          nlinarith [sq_nonneg q, hqp, hp]
        have hden : 0 < 2 * p ^ 2 := by positivity
        have hfrac : (p - q) ^ 2 / (2 * p ^ 2) ≤ (1 / 2 : ℝ) := by
          calc
            (p - q) ^ 2 / (2 * p ^ 2) ≤ p ^ 2 / (2 * p ^ 2) :=
              div_le_div_of_nonneg_right hsq hden.le
            _ = (1 / 2 : ℝ) := by
              field_simp [hp_pos.ne']
        nlinarith
      have hA_le : A ≤ 1 := by
        dsimp [A]
        have hnonneg : 0 ≤ (p - q) ^ 2 / (2 * p ^ 2) := by positivity
        linarith
      rw [abs_of_nonneg hA_nonneg]
      exact hA_le
    · simp [B]
    · have hC_nonpos : C ≤ 0 := by
        dsimp [C]
        have hden : 0 ≤ 2 * p := by positivity
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hqp) hden
      have hC_ge : -1 ≤ C := by
        dsimp [C]
        field_simp [hp_pos.ne']
        nlinarith [hp, hq, hqp]
      rw [abs_of_nonpos hC_nonpos]
      linarith
    · dsimp [A, C]
      field_simp [hp_pos.ne']
      ring_nf
      nlinarith [hpq]
    · dsimp [B, C]
      field_simp [hp_pos.ne']
      nlinarith [hpq]
  · have hp_leq : p ≤ q := le_of_not_ge hqp
    have hq_pos : 0 < q := by
      nlinarith
    let A : ℝ := 1
    let C : ℝ := (q - p) / (2 * q)
    let B : ℝ := -1 + (q - p) ^ 2 / (2 * q ^ 2)
    refine ⟨A, B, C, ?_, ?_, ?_, ?_, ?_⟩
    · simp [A]
    · have hB_nonpos : B ≤ 0 := by
        dsimp [B]
        have hsq : (q - p) ^ 2 ≤ q ^ 2 := by
          nlinarith [sq_nonneg p, hp_leq, hq]
        have hden : 0 < 2 * q ^ 2 := by positivity
        have hfrac : (q - p) ^ 2 / (2 * q ^ 2) ≤ (1 / 2 : ℝ) := by
          calc
            (q - p) ^ 2 / (2 * q ^ 2) ≤ q ^ 2 / (2 * q ^ 2) :=
              div_le_div_of_nonneg_right hsq hden.le
            _ = (1 / 2 : ℝ) := by
              field_simp [hq_pos.ne']
        nlinarith
      have hB_ge : -1 ≤ B := by
        dsimp [B]
        have hnonneg : 0 ≤ (q - p) ^ 2 / (2 * q ^ 2) := by positivity
        linarith
      rw [abs_of_nonpos hB_nonpos]
      linarith
    · have hC_nonneg : 0 ≤ C := by
        dsimp [C]
        have hden : 0 ≤ 2 * q := by positivity
        exact div_nonneg (sub_nonneg.mpr hp_leq) hden
      have hC_le : C ≤ 1 := by
        dsimp [C]
        field_simp [hq_pos.ne']
        nlinarith [hp, hq, hp_leq]
      rw [abs_of_nonneg hC_nonneg]
      exact hC_le
    · dsimp [A, C]
      field_simp [hq_pos.ne']
      nlinarith [hpq]
    · dsimp [B, C]
      field_simp [hq_pos.ne']
      ring_nf
      nlinarith [hpq]

private lemma putnam_2003_b6_measure
    (μ : Measure ℝ) [IsFiniteMeasure μ] [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf_meas : Measurable f) (hf_int : Integrable f μ) :
    (∫ x, (∫ y, |f x + f y| ∂μ) ∂μ) ≥ (∫ x, |f x| ∂μ) := by
  let P : Set ℝ := {x | 0 ≤ f x}
  let N : Set ℝ := {x | f x < 0}
  have hP : MeasurableSet P := by
    dsimp [P]
    exact measurableSet_le measurable_const hf_meas
  have hN : MeasurableSet N := by
    dsimp [N]
    exact measurableSet_lt hf_meas measurable_const
  have hN_eq : N = Pᶜ := by
    ext x
    dsimp [P, N]
    exact lt_iff_not_ge
  let p : ℝ := μ.real P
  let q : ℝ := μ.real N
  have hp : 0 ≤ p := by positivity
  have hq : 0 ≤ q := by positivity
  have hpq : p + q = 1 := by
    have hcompl : μ.real P + μ.real Pᶜ = 1 := by
      simpa using probReal_add_probReal_compl (μ := μ) hP
    simpa [q, hN_eq] using hcompl
  obtain ⟨A, B, C, hA, hB, hC, hrowP, hrowN⟩ :=
    putnam_2003_b6_coeffs_exist p q hp hq hpq
  let χP : ℝ → ℝ := P.indicator (fun _ => (1 : ℝ))
  let χN : ℝ → ℝ := N.indicator (fun _ => (1 : ℝ))
  let k : ℝ × ℝ → ℝ := fun z =>
    A * χP z.1 * χP z.2 +
    C * χP z.1 * χN z.2 +
    C * χN z.1 * χP z.2 +
    B * χN z.1 * χN z.2
  have hχP_int : Integrable χP μ := by
    dsimp [χP]
    exact (integrable_const (1 : ℝ)).indicator hP
  have hχN_int : Integrable χN μ := by
    dsimp [χN]
    exact (integrable_const (1 : ℝ)).indicator hN
  have hχP_meas : AEStronglyMeasurable χP μ := hχP_int.aestronglyMeasurable
  have hχN_meas : AEStronglyMeasurable χN μ := hχN_int.aestronglyMeasurable
  have hχP_bound : ∀ᵐ x ∂μ, ‖χP x‖ ≤ (1 : ℝ) := by
    refine Filter.Eventually.of_forall ?_
    intro x
    dsimp [χP, P]
    by_cases hx : 0 ≤ f x <;> simp [hx]
  have hχN_bound : ∀ᵐ x ∂μ, ‖χN x‖ ≤ (1 : ℝ) := by
    refine Filter.Eventually.of_forall ?_
    intro x
    dsimp [χN, N]
    by_cases hx : f x < 0 <;> simp [hx]
  have hχPf_int : Integrable (fun x => χP x * f x) μ :=
    hf_int.bdd_mul hχP_meas hχP_bound
  have hχNf_int : Integrable (fun x => χN x * f x) μ :=
    hf_int.bdd_mul hχN_meas hχN_bound
  have hχP_int_eq : (∫ x, χP x ∂μ) = p := by
    dsimp [χP, p]
    simpa using integral_indicator_one (μ := μ) hP
  have hχN_int_eq : (∫ x, χN x ∂μ) = q := by
    dsimp [χN, q]
    simpa using integral_indicator_one (μ := μ) hN
  have habs_decomp :
      (∫ x, |f x| ∂μ)
        = (∫ x, χP x * f x ∂μ) - (∫ x, χN x * f x ∂μ) := by
    have hpoint :
        (fun x => |f x|) = fun x => χP x * f x - χN x * f x := by
      funext x
      dsimp [χP, χN, P, N]
      by_cases hx : 0 ≤ f x
      · simp [hx, not_lt.mpr hx, abs_of_nonneg hx]
      · have hx' : f x < 0 := lt_of_not_ge hx
        simp [hx, hx', abs_of_neg hx']
    rw [hpoint]
    exact integral_sub hχPf_int hχNf_int
  have hsum_int : Integrable (fun z : ℝ × ℝ => f z.1 + f z.2) (μ.prod μ) :=
    (hf_int.comp_fst μ).add (hf_int.comp_snd μ)
  have hk_meas : AEStronglyMeasurable k (μ.prod μ) := by
    have hχP_m : Measurable χP := by
      dsimp [χP]
      exact measurable_const.indicator hP
    have hχN_m : Measurable χN := by
      dsimp [χN]
      exact measurable_const.indicator hN
    have hχP_fst : Measurable fun z : ℝ × ℝ => χP z.1 := hχP_m.comp measurable_fst
    have hχP_snd : Measurable fun z : ℝ × ℝ => χP z.2 := hχP_m.comp measurable_snd
    have hχN_fst : Measurable fun z : ℝ × ℝ => χN z.1 := hχN_m.comp measurable_fst
    have hχN_snd : Measurable fun z : ℝ × ℝ => χN z.2 := hχN_m.comp measurable_snd
    dsimp [k]
    exact
      ((((measurable_const.mul hχP_fst).mul hχP_snd).add
        (((measurable_const.mul hχP_fst).mul hχN_snd))).add
        (((measurable_const.mul hχN_fst).mul hχP_snd))).add
        (((measurable_const.mul hχN_fst).mul hχN_snd)) |>.aestronglyMeasurable
  have hk_bound_all : ∀ z : ℝ × ℝ, |k z| ≤ 1 := by
    intro z
    dsimp [k, χP, χN, P, N]
    by_cases hx : 0 ≤ f z.1
    · by_cases hy : 0 ≤ f z.2
      · simp [hx, hy, not_lt.mpr hx, not_lt.mpr hy, hA]
      · have hy' : f z.2 < 0 := lt_of_not_ge hy
        simp [hx, hy, hy', not_lt.mpr hx, hC]
    · have hx' : f z.1 < 0 := lt_of_not_ge hx
      by_cases hy : 0 ≤ f z.2
      · simp [hx, hx', hy, not_lt.mpr hy, hC]
      · have hy' : f z.2 < 0 := lt_of_not_ge hy
        simp [hx, hx', hy, hy', hB]
  have hk_bound : ∀ᵐ z ∂(μ.prod μ), ‖k z‖ ≤ (1 : ℝ) := by
    refine Filter.Eventually.of_forall ?_
    intro z
    simpa [Real.norm_eq_abs] using hk_bound_all z
  have hlower_int : Integrable (fun z : ℝ × ℝ => k z * (f z.1 + f z.2)) (μ.prod μ) :=
    hsum_int.bdd_mul hk_meas hk_bound
  have habs_int : Integrable (fun z : ℝ × ℝ => |f z.1 + f z.2|) (μ.prod μ) :=
    hsum_int.abs
  have hpoint : ∀ z : ℝ × ℝ, k z * (f z.1 + f z.2) ≤ |f z.1 + f z.2| := by
    intro z
    exact putnam_2003_b6_mul_le_abs_of_abs_le_one (hk_bound_all z)
  have hmono :
      (∫ z : ℝ × ℝ, k z * (f z.1 + f z.2) ∂(μ.prod μ))
        ≤ (∫ z : ℝ × ℝ, |f z.1 + f z.2| ∂(μ.prod μ)) :=
    integral_mono hlower_int habs_int hpoint
  have hleft_eq :
      (∫ z : ℝ × ℝ, k z * (f z.1 + f z.2) ∂(μ.prod μ))
        = (∫ x, |f x| ∂μ) := by
    have h1 : Integrable (fun z : ℝ × ℝ => (χP z.1 * f z.1) * χP z.2) (μ.prod μ) :=
      hχPf_int.mul_prod hχP_int
    have h2 : Integrable (fun z : ℝ × ℝ => (χP z.1 * f z.1) * χN z.2) (μ.prod μ) :=
      hχPf_int.mul_prod hχN_int
    have h3 : Integrable (fun z : ℝ × ℝ => (χN z.1 * f z.1) * χP z.2) (μ.prod μ) :=
      hχNf_int.mul_prod hχP_int
    have h4 : Integrable (fun z : ℝ × ℝ => (χN z.1 * f z.1) * χN z.2) (μ.prod μ) :=
      hχNf_int.mul_prod hχN_int
    have h5 : Integrable (fun z : ℝ × ℝ => χP z.1 * (χP z.2 * f z.2)) (μ.prod μ) :=
      hχP_int.mul_prod hχPf_int
    have h6 : Integrable (fun z : ℝ × ℝ => χP z.1 * (χN z.2 * f z.2)) (μ.prod μ) :=
      hχP_int.mul_prod hχNf_int
    have h7 : Integrable (fun z : ℝ × ℝ => χN z.1 * (χP z.2 * f z.2)) (μ.prod μ) :=
      hχN_int.mul_prod hχPf_int
    have h8 : Integrable (fun z : ℝ × ℝ => χN z.1 * (χN z.2 * f z.2)) (μ.prod μ) :=
      hχN_int.mul_prod hχNf_int
    have ht1 : Integrable
        (fun z : ℝ × ℝ => A * ((χP z.1 * f z.1) * χP z.2)) (μ.prod μ) :=
      h1.const_mul A
    have ht2 : Integrable
        (fun z : ℝ × ℝ => C * ((χP z.1 * f z.1) * χN z.2)) (μ.prod μ) :=
      h2.const_mul C
    have ht3 : Integrable
        (fun z : ℝ × ℝ => C * ((χN z.1 * f z.1) * χP z.2)) (μ.prod μ) :=
      h3.const_mul C
    have ht4 : Integrable
        (fun z : ℝ × ℝ => B * ((χN z.1 * f z.1) * χN z.2)) (μ.prod μ) :=
      h4.const_mul B
    have ht5 : Integrable
        (fun z : ℝ × ℝ => A * (χP z.1 * (χP z.2 * f z.2))) (μ.prod μ) :=
      h5.const_mul A
    have ht6 : Integrable
        (fun z : ℝ × ℝ => C * (χP z.1 * (χN z.2 * f z.2))) (μ.prod μ) :=
      h6.const_mul C
    have ht7 : Integrable
        (fun z : ℝ × ℝ => C * (χN z.1 * (χP z.2 * f z.2))) (μ.prod μ) :=
      h7.const_mul C
    have ht8 : Integrable
        (fun z : ℝ × ℝ => B * (χN z.1 * (χN z.2 * f z.2))) (μ.prod μ) :=
      h8.const_mul B
    have hr7 : Integrable
        (fun z : ℝ × ℝ =>
          C * (χN z.1 * (χP z.2 * f z.2)) +
          B * (χN z.1 * (χN z.2 * f z.2))) (μ.prod μ) :=
      ht7.add ht8
    have hr6 : Integrable
        (fun z : ℝ × ℝ =>
          C * (χP z.1 * (χN z.2 * f z.2)) +
          (C * (χN z.1 * (χP z.2 * f z.2)) +
          B * (χN z.1 * (χN z.2 * f z.2)))) (μ.prod μ) :=
      ht6.add hr7
    have hr5 : Integrable
        (fun z : ℝ × ℝ =>
          A * (χP z.1 * (χP z.2 * f z.2)) +
          (C * (χP z.1 * (χN z.2 * f z.2)) +
          (C * (χN z.1 * (χP z.2 * f z.2)) +
          B * (χN z.1 * (χN z.2 * f z.2))))) (μ.prod μ) :=
      ht5.add hr6
    have hr4 : Integrable
        (fun z : ℝ × ℝ =>
          B * ((χN z.1 * f z.1) * χN z.2) +
          (A * (χP z.1 * (χP z.2 * f z.2)) +
          (C * (χP z.1 * (χN z.2 * f z.2)) +
          (C * (χN z.1 * (χP z.2 * f z.2)) +
          B * (χN z.1 * (χN z.2 * f z.2)))))) (μ.prod μ) :=
      ht4.add hr5
    have hr3 : Integrable
        (fun z : ℝ × ℝ =>
          C * ((χN z.1 * f z.1) * χP z.2) +
          (B * ((χN z.1 * f z.1) * χN z.2) +
          (A * (χP z.1 * (χP z.2 * f z.2)) +
          (C * (χP z.1 * (χN z.2 * f z.2)) +
          (C * (χN z.1 * (χP z.2 * f z.2)) +
          B * (χN z.1 * (χN z.2 * f z.2))))))) (μ.prod μ) :=
      ht3.add hr4
    have hr2 : Integrable
        (fun z : ℝ × ℝ =>
          C * ((χP z.1 * f z.1) * χN z.2) +
          (C * ((χN z.1 * f z.1) * χP z.2) +
          (B * ((χN z.1 * f z.1) * χN z.2) +
          (A * (χP z.1 * (χP z.2 * f z.2)) +
          (C * (χP z.1 * (χN z.2 * f z.2)) +
          (C * (χN z.1 * (χP z.2 * f z.2)) +
          B * (χN z.1 * (χN z.2 * f z.2)))))))) (μ.prod μ) :=
      ht2.add hr3
    have hint1 :
        (∫ z : ℝ × ℝ, A * ((χP z.1 * f z.1) * χP z.2) ∂(μ.prod μ))
          = A * ((∫ x, χP x * f x ∂μ) * (∫ x, χP x ∂μ)) := by
      rw [integral_const_mul]
      congr 1
      simpa using integral_prod_mul (μ := μ) (ν := μ) (fun x => χP x * f x) χP
    have hint2 :
        (∫ z : ℝ × ℝ, C * ((χP z.1 * f z.1) * χN z.2) ∂(μ.prod μ))
          = C * ((∫ x, χP x * f x ∂μ) * (∫ x, χN x ∂μ)) := by
      rw [integral_const_mul]
      congr 1
      simpa using integral_prod_mul (μ := μ) (ν := μ) (fun x => χP x * f x) χN
    have hint3 :
        (∫ z : ℝ × ℝ, C * ((χN z.1 * f z.1) * χP z.2) ∂(μ.prod μ))
          = C * ((∫ x, χN x * f x ∂μ) * (∫ x, χP x ∂μ)) := by
      rw [integral_const_mul]
      congr 1
      simpa using integral_prod_mul (μ := μ) (ν := μ) (fun x => χN x * f x) χP
    have hint4 :
        (∫ z : ℝ × ℝ, B * ((χN z.1 * f z.1) * χN z.2) ∂(μ.prod μ))
          = B * ((∫ x, χN x * f x ∂μ) * (∫ x, χN x ∂μ)) := by
      rw [integral_const_mul]
      congr 1
      simpa using integral_prod_mul (μ := μ) (ν := μ) (fun x => χN x * f x) χN
    have hint5 :
        (∫ z : ℝ × ℝ, A * (χP z.1 * (χP z.2 * f z.2)) ∂(μ.prod μ))
          = A * ((∫ x, χP x ∂μ) * (∫ x, χP x * f x ∂μ)) := by
      rw [integral_const_mul]
      congr 1
      simpa using integral_prod_mul (μ := μ) (ν := μ) χP (fun x => χP x * f x)
    have hint6 :
        (∫ z : ℝ × ℝ, C * (χP z.1 * (χN z.2 * f z.2)) ∂(μ.prod μ))
          = C * ((∫ x, χP x ∂μ) * (∫ x, χN x * f x ∂μ)) := by
      rw [integral_const_mul]
      congr 1
      simpa using integral_prod_mul (μ := μ) (ν := μ) χP (fun x => χN x * f x)
    have hint7 :
        (∫ z : ℝ × ℝ, C * (χN z.1 * (χP z.2 * f z.2)) ∂(μ.prod μ))
          = C * ((∫ x, χN x ∂μ) * (∫ x, χP x * f x ∂μ)) := by
      rw [integral_const_mul]
      congr 1
      simpa using integral_prod_mul (μ := μ) (ν := μ) χN (fun x => χP x * f x)
    have hint8 :
        (∫ z : ℝ × ℝ, B * (χN z.1 * (χN z.2 * f z.2)) ∂(μ.prod μ))
          = B * ((∫ x, χN x ∂μ) * (∫ x, χN x * f x ∂μ)) := by
      rw [integral_const_mul]
      congr 1
      simpa using integral_prod_mul (μ := μ) (ν := μ) χN (fun x => χN x * f x)
    have h_expand :
        (fun z : ℝ × ℝ => k z * (f z.1 + f z.2)) =
          fun z : ℝ × ℝ =>
            A * ((χP z.1 * f z.1) * χP z.2) +
            (C * ((χP z.1 * f z.1) * χN z.2) +
            (C * ((χN z.1 * f z.1) * χP z.2) +
            (B * ((χN z.1 * f z.1) * χN z.2) +
            (A * (χP z.1 * (χP z.2 * f z.2)) +
            (C * (χP z.1 * (χN z.2 * f z.2)) +
            (C * (χN z.1 * (χP z.2 * f z.2)) +
            B * (χN z.1 * (χN z.2 * f z.2)))))))) := by
      funext z
      dsimp [k]
      ring
    rw [h_expand]
    rw [integral_add ht1 hr2]
    rw [integral_add ht2 hr3]
    rw [integral_add ht3 hr4]
    rw [integral_add ht4 hr5]
    rw [integral_add ht5 hr6]
    rw [integral_add ht6 hr7]
    rw [integral_add ht7 ht8]
    rw [hint1, hint2, hint3, hint4, hint5, hint6, hint7, hint8]
    rw [hχP_int_eq, hχN_int_eq]
    rw [habs_decomp]
    ring_nf
    linear_combination
      (2 * (∫ x, χP x * f x ∂μ)) * hrowP +
      (2 * (∫ x, χN x * f x ∂μ)) * hrowN
  have hprod :
      (∫ z : ℝ × ℝ, |f z.1 + f z.2| ∂(μ.prod μ))
        ≥ (∫ x, |f x| ∂μ) := by
    simpa [hleft_eq] using hmono
  rw [integral_prod _ habs_int] at hprod
  simpa using hprod

/--
Let  $f(x)$  be  a continuous real-valued function defined on the interval $[0,1]$. Show that \[ \int_0^1 \int_0^1 | f(x) + f(y) |\,dx\,dy \geq \int_0^1 |f(x)|\,dx. \]
-/
theorem putnam_2003_b6
(f : ℝ → ℝ)
(hf : Continuous f)
: (∫ x in (0 : ℝ)..1, (∫ y in (0 : ℝ)..1, |f x + f y|)) ≥ (∫ x in (0 : ℝ)..1, |f x|) :=
by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  haveI : IsProbabilityMeasure μ := by
    rw [isProbabilityMeasure_iff_real]
    simp [μ, Real.volume_real_Ioc_of_le zero_le_one]
  have hf_int : Integrable f μ := by
    simpa [μ] using (hf.integrableOn_Ioc (a := (0 : ℝ)) (b := 1) (μ := volume))
  have h := putnam_2003_b6_measure μ f hf.measurable hf_int
  simpa [μ, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using h
