import Mathlib

open Set Function Filter Topology Polynomial Real MeasureTheory

open scoped ENNReal BigOperators Topology

noncomputable abbrev putnam_1982_b2_solution : Polynomial ℝ :=
  Polynomial.C Real.pi * (2 * Polynomial.X - 1)^2
-- C Real.pi * (2*X - 1)^2

private lemma putnam_1982_b2_solution_eval (g : ℝ) :
    putnam_1982_b2_solution.eval g = Real.pi * (2 * g - 1)^2 := by
  simp [putnam_1982_b2_solution]

private lemma putnam_1982_b2_summable_nat_gaussian :
    Summable fun n : ℕ => Real.exp (-(n : ℝ)^2) := by
  refine Summable.of_nonneg_of_le (f := fun n : ℕ => Real.exp (-(n : ℝ))) ?_ ?_
    Real.summable_exp_neg_nat
  · intro n
    positivity
  · intro n
    rw [Real.exp_le_exp]
    suffices (n : ℝ) ≤ (n : ℝ)^2 by linarith
    by_cases hn : n = 0
    · simp [hn]
    · have hn1 : (1 : ℝ) ≤ n := by
        exact_mod_cast (Nat.succ_le_iff.mpr (Nat.pos_iff_ne_zero.mpr hn))
      nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) (sub_nonneg.mpr hn1)]

private lemma putnam_1982_b2_summable_nat_gaussian_succ :
    Summable fun n : ℕ => Real.exp (-((n + 1 : ℝ)^2)) := by
  have hcomp :
      Summable (((fun n : ℕ => Real.exp (-(n : ℝ)^2)) ∘ fun n : ℕ => n + 1)) :=
    putnam_1982_b2_summable_nat_gaussian.comp_injective
      (show Function.Injective fun n : ℕ => n + 1 by
        intro a b h
        exact Nat.succ.inj h)
  have hfun :
      (fun n : ℕ => Real.exp (-((n + 1 : ℝ)^2))) =
        ((fun n : ℕ => Real.exp (-(n : ℝ)^2)) ∘ fun n : ℕ => n + 1) := by
    funext n
    norm_num
  simpa [hfun]

private lemma putnam_1982_b2_int_tsum_eq_nat_tsum :
    (∑' z : ℤ, Real.exp (-(z : ℝ)^2)) =
      2 * (∑' n : ℕ, Real.exp (-(n : ℝ)^2)) - 1 := by
  classical
  let f : ℤ → ℝ := fun z => Real.exp (-(z : ℝ)^2)
  have hf_nat : Summable fun n : ℕ => f n := by
    simpa [f] using putnam_1982_b2_summable_nat_gaussian
  have hf_neg : Summable fun n : ℕ => f (-(n + 1 : ℤ)) := by
    convert putnam_1982_b2_summable_nat_gaussian_succ using 1 with n
    simp [f]
    ring_nf
  have hneg_tsum :
      (∑' n : ℕ, f (-(n + 1 : ℤ))) =
        ∑' n : ℕ, Real.exp (-((n + 1 : ℝ)^2)) := by
    apply tsum_congr
    intro n
    simp [f]
    ring_nf
  calc
    (∑' z : ℤ, Real.exp (-(z : ℝ)^2))
        = (∑' n : ℕ, f n) + ∑' n : ℕ, f (-(n + 1 : ℤ)) := by
          simpa [f] using tsum_of_nat_of_neg_add_one (f := f) hf_nat hf_neg
    _ = (∑' n : ℕ, Real.exp (-(n : ℝ)^2)) +
          ∑' n : ℕ, Real.exp (-((n + 1 : ℝ)^2)) := by
          rw [hneg_tsum]
          simp [f]
    _ = (∑' n : ℕ, Real.exp (-(n : ℝ)^2)) +
          ((∑' n : ℕ, Real.exp (-(n : ℝ)^2)) - 1) := by
          rw [putnam_1982_b2_summable_nat_gaussian.tsum_eq_zero_add]
          simp
    _ = 2 * (∑' n : ℕ, Real.exp (-(n : ℝ)^2)) - 1 := by ring_nf

private lemma putnam_1982_b2_summable_int_gaussian :
    Summable fun z : ℤ => Real.exp (-(z : ℝ)^2) := by
  classical
  let f : ℤ → ℝ := fun z => Real.exp (-(z : ℝ)^2)
  have hf_nat : Summable fun n : ℕ => f n := by
    simpa [f] using putnam_1982_b2_summable_nat_gaussian
  have hf_neg : Summable fun n : ℕ => f (-(n + 1 : ℤ)) := by
    convert putnam_1982_b2_summable_nat_gaussian_succ using 1 with n
    simp [f]
    ring_nf
  exact Summable.of_nat_of_neg_add_one hf_nat hf_neg

private lemma putnam_1982_b2_tsum_prod_gaussian :
    (∑' p : ℤ × ℤ, Real.exp (-((p.1 : ℝ)^2 + (p.2 : ℝ)^2))) =
      (∑' z : ℤ, Real.exp (-(z : ℝ)^2))^2 := by
  classical
  let f : ℤ → ℝ := fun z => Real.exp (-(z : ℝ)^2)
  have hf : Summable f := by
    simpa [f] using putnam_1982_b2_summable_int_gaussian
  have hf_nonneg : 0 ≤ f := by
    intro z
    positivity
  have hprod : Summable fun p : ℤ × ℤ => f p.1 * f p.2 :=
    hf.mul_of_nonneg hf hf_nonneg hf_nonneg
  have hmul := hf.tsum_mul_tsum hf hprod
  calc
    (∑' p : ℤ × ℤ, Real.exp (-((p.1 : ℝ)^2 + (p.2 : ℝ)^2)))
        = ∑' p : ℤ × ℤ, f p.1 * f p.2 := by
          apply tsum_congr
          intro p
          simp [f, Real.exp_add]
          ring_nf
    _ = (∑' z : ℤ, f z) * (∑' z : ℤ, f z) := hmul.symm
    _ = (∑' z : ℤ, Real.exp (-(z : ℝ)^2))^2 := by
          simp [f, pow_two]

private lemma putnam_1982_b2_lattice_finite (x y : ℝ) :
    {p : ℤ × ℤ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ x^2 + y^2}.Finite := by
  classical
  let r : ℝ := Real.sqrt (x^2 + y^2)
  have hr_nonneg : 0 ≤ r := by
    simp [r]
  let lo : ℤ := ⌈-r⌉
  let hi : ℤ := ⌊r⌋
  refine ((Set.finite_Icc lo hi).prod (Set.finite_Icc lo hi)).subset ?_
  intro p hp
  simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc] at hp ⊢
  have hsum_nonneg : 0 ≤ x^2 + y^2 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have h1sq : (p.1 : ℝ)^2 ≤ x^2 + y^2 := by
    nlinarith [hp, sq_nonneg (p.2 : ℝ)]
  have h2sq : (p.2 : ℝ)^2 ≤ x^2 + y^2 := by
    nlinarith [hp, sq_nonneg (p.1 : ℝ)]
  have hr_sq : r^2 = x^2 + y^2 := by
    simpa [r] using Real.sq_sqrt hsum_nonneg
  have h1abs : |(p.1 : ℝ)| ≤ r := by
    have hs : (p.1 : ℝ)^2 ≤ r^2 := by
      exact h1sq.trans_eq hr_sq.symm
    simpa [r, abs_of_nonneg hr_nonneg] using (sq_le_sq.mp hs)
  have h2abs : |(p.2 : ℝ)| ≤ r := by
    have hs : (p.2 : ℝ)^2 ≤ r^2 := by
      exact h2sq.trans_eq hr_sq.symm
    simpa [r, abs_of_nonneg hr_nonneg] using (sq_le_sq.mp hs)
  constructor
  · exact ⟨(Int.ceil_le).2 (abs_le.mp h1abs).1, (Int.le_floor).2 (abs_le.mp h1abs).2⟩
  · exact ⟨(Int.ceil_le).2 (abs_le.mp h2abs).1, (Int.le_floor).2 (abs_le.mp h2abs).2⟩

private lemma putnam_1982_b2_lattice_ncard_eq_tsum_indicator (x y : ℝ) :
    ({p : ℤ × ℤ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ x^2 + y^2}.ncard : ℝ) =
      ∑' p : ℤ × ℤ,
        if (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ x^2 + y^2 then (1 : ℝ) else 0 := by
  classical
  let s : Set (ℤ × ℤ) :=
    {p : ℤ × ℤ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ x^2 + y^2}
  have hs : s.Finite := putnam_1982_b2_lattice_finite x y
  calc
    (s.ncard : ℝ) = ∑' p : s, (1 : ℝ) := by
      haveI := hs.fintype
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_coe_set_eq,
        Nat.card_eq_fintype_card]
      simp
    _ = ∑' p : ℤ × ℤ, s.indicator (fun _ => (1 : ℝ)) p := by
      simpa using (tsum_subtype s (fun _ : ℤ × ℤ => (1 : ℝ)))
    _ = ∑' p : ℤ × ℤ,
        if (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ x^2 + y^2 then (1 : ℝ) else 0 := by
      apply tsum_congr
      intro p
      by_cases hp : (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ x^2 + y^2
      · simp [s, hp]
      · simp [s, hp]

private lemma putnam_1982_b2_integral_Ioi_mul_exp_neg_sq (a : ℝ) :
    ∫ r : ℝ in Ioi a, r * Real.exp (-r^2) = Real.exp (-a^2) / 2 := by
  have hderiv :
      ∀ r ∈ Ici a,
        HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * Real.exp (-t^2))
          (r * Real.exp (-r^2)) r := by
    intro r _hr
    have hsq : HasDerivAt (fun t : ℝ => -t^2) (-(2 * r)) r := by
      exact ((hasDerivAt_pow 2 r).neg).congr_deriv (by norm_num)
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t^2))
        (Real.exp (-r^2) * (-(2 * r))) r := hsq.exp
    convert hexp.const_mul (-(1 / 2 : ℝ)) using 1
    ring_nf
  have hint : IntegrableOn (fun r : ℝ => r * Real.exp (-r^2)) (Ioi a) := by
    have hglobal : Integrable fun r : ℝ => r * Real.exp (-(1 : ℝ) * r^2) :=
      integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    convert hglobal.integrableOn using 1
    ext r
    ring_nf
  have htend :
      Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * Real.exp (-t^2)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ => -(1 : ℝ) * t^2) atTop atBot :=
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop_of_neg
        (by norm_num : (-(1 : ℝ)) < 0)
    have hexp0 : Tendsto (fun t : ℝ => Real.exp (-(1 : ℝ) * t^2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hpow
    convert (hexp0.const_mul (-(1 / 2 : ℝ))) using 1
    · ext t
      ring_nf
    · ring_nf
  have htail :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [htail]
  ring_nf

private lemma putnam_1982_b2_radial_tail_condition (c : ℝ) (hc : 0 ≤ c) :
    ∫ r : ℝ in Ioi (0 : ℝ),
        (if c ≤ r^2 then r * Real.exp (-r^2) else 0) =
      Real.exp (-c) / 2 := by
  classical
  let a : ℝ := Real.sqrt c
  by_cases hc0 : c = 0
  · subst c
    have hfun :
        EqOn
          (fun r : ℝ => if (0 : ℝ) ≤ r^2 then r * Real.exp (-r^2) else 0)
          (fun r : ℝ => r * Real.exp (-r^2)) (Ioi (0 : ℝ)) := by
      intro r _hr
      simp [sq_nonneg r]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun]
    simpa using putnam_1982_b2_integral_Ioi_mul_exp_neg_sq 0
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hapos : 0 < a := by
      simpa [a] using Real.sqrt_pos.2 hcpos
    have hfun :
        EqOn
          (fun r : ℝ => if c ≤ r^2 then r * Real.exp (-r^2) else 0)
          ((Ici a).indicator fun r : ℝ => r * Real.exp (-r^2))
          (Ioi (0 : ℝ)) := by
      intro r hr
      have hr_nonneg : 0 ≤ r := le_of_lt hr
      have hiff : c ≤ r^2 ↔ a ≤ r := by
        change c ≤ r^2 ↔ Real.sqrt c ≤ r
        rw [Real.sqrt_le_iff]
        exact ⟨fun h => ⟨hr_nonneg, h⟩, fun h => h.2⟩
      by_cases hcr : c ≤ r^2
      · have har : r ∈ Ici a := by
          exact hiff.mp hcr
        simp [hcr, har]
      · have har : r ∉ Ici a := by
          intro har
          exact hcr (hiff.mpr har)
        simp [hcr, har]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun]
    rw [setIntegral_indicator measurableSet_Ici]
    have hset : Ioi (0 : ℝ) ∩ Ici a = Ici a := by
      ext r
      constructor
      · intro hr
        exact hr.2
      · intro hr
        exact ⟨lt_of_lt_of_le hapos hr, hr⟩
    rw [hset]
    rw [integral_Ici_eq_integral_Ioi]
    rw [putnam_1982_b2_integral_Ioi_mul_exp_neg_sq a]
    simp [a, Real.sq_sqrt hc]

private lemma putnam_1982_b2_gaussian_tail_integral (c : ℝ) (hc : 0 ≤ c) :
    ∫ q : ℝ × ℝ in {q : ℝ × ℝ | c ≤ q.1^2 + q.2^2},
        Real.exp (-(q.1^2 + q.2^2)) =
      Real.pi * Real.exp (-c) := by
  classical
  let s : Set (ℝ × ℝ) := {q : ℝ × ℝ | c ≤ q.1^2 + q.2^2}
  let F : ℝ × ℝ → ℝ := fun q => Real.exp (-(q.1^2 + q.2^2))
  let radial : ℝ → ℝ := fun r => if c ≤ r^2 then r * Real.exp (-r^2) else 0
  have hs : MeasurableSet s := by
    dsimp [s]
    measurability
  have hpolar :
      (∫ p : ℝ × ℝ in polarCoord.target,
          p.1 • (s.indicator F) (polarCoord.symm p)) =
        ∫ p : ℝ × ℝ in polarCoord.target, radial p.1 * (1 : ℝ) := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet ?_
    intro p hp
    have hnorm : ((polarCoord.symm p).1)^2 + ((polarCoord.symm p).2)^2 = p.1^2 := by
      simp [polarCoord_symm_apply]
      calc
        (p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2 =
            p.1^2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring_nf
        _ = p.1^2 := by rw [Real.cos_sq_add_sin_sq]; ring_nf
    have hnorm' : (p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2 = p.1^2 := by
      simpa [polarCoord_symm_apply] using hnorm
    by_cases hcond : c ≤ p.1^2
    · have hmem : polarCoord.symm p ∈ s := by
        dsimp [s]
        simpa [polarCoord_symm_apply, hnorm'] using hcond
      have hind : s.indicator F (polarCoord.symm p) = Real.exp (-p.1^2) := by
        rw [Set.indicator_of_mem hmem]
        dsimp [F]
        rw [hnorm]
      calc
        p.1 • (s.indicator F) (polarCoord.symm p)
            = p.1 * (s.indicator F) (polarCoord.symm p) := by rw [smul_eq_mul]
        _ = p.1 * Real.exp (-p.1^2) := by rw [hind]
        _ = radial p.1 * (1 : ℝ) := by simp [radial, hcond]
    · have hmem : polarCoord.symm p ∉ s := by
        intro hmem
        apply hcond
        dsimp [s] at hmem
        simpa [polarCoord_symm_apply, hnorm'] using hmem
      have hind : s.indicator F (polarCoord.symm p) = 0 := by
        rw [Set.indicator_of_notMem hmem]
      calc
        p.1 • (s.indicator F) (polarCoord.symm p)
            = p.1 * (s.indicator F) (polarCoord.symm p) := by rw [smul_eq_mul]
        _ = 0 := by rw [hind, mul_zero]
        _ = radial p.1 * (1 : ℝ) := by simp [radial, hcond]
  calc
    ∫ q : ℝ × ℝ in {q : ℝ × ℝ | c ≤ q.1^2 + q.2^2},
        Real.exp (-(q.1^2 + q.2^2))
        = ∫ q : ℝ × ℝ, s.indicator F q := by
          simpa [s, F] using (integral_indicator (μ := volume) (f := F) hs).symm
    _ = ∫ p : ℝ × ℝ in polarCoord.target,
          p.1 • (s.indicator F) (polarCoord.symm p) := by
          simpa using (integral_comp_polarCoord_symm (s.indicator F)).symm
    _ = ∫ p : ℝ × ℝ in polarCoord.target, radial p.1 * (1 : ℝ) := hpolar
    _ = (∫ r : ℝ in Ioi (0 : ℝ), radial r) *
          ∫ θ : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
          simpa [polarCoord_target, ← Measure.volume_eq_prod] using
            (setIntegral_prod_mul (μ := volume) (ν := volume)
              (f := radial) (g := fun _ : ℝ => (1 : ℝ))
              (s := Ioi (0 : ℝ)) (t := Ioo (-Real.pi) Real.pi))
    _ = Real.pi * Real.exp (-c) := by
          rw [putnam_1982_b2_radial_tail_condition c hc]
          simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
            univ_inter, smul_eq_mul, mul_one]
          rw [volume_real_Ioo_of_le (by linarith [Real.pi_nonneg])]
          ring_nf

private lemma putnam_1982_b2_prod_gaussian_integrable :
    Integrable fun q : ℝ × ℝ => Real.exp (-(q.1^2 + q.2^2)) := by
  have h1 : Integrable fun x : ℝ => Real.exp (-(1 : ℝ) * x^2) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hprod : Integrable fun q : ℝ × ℝ =>
      Real.exp (-(1 : ℝ) * q.1^2) * Real.exp (-(1 : ℝ) * q.2^2) :=
    h1.mul_prod h1
  convert hprod using 1
  ext q
  rw [← Real.exp_add]
  congr 1
  ring_nf

private noncomputable def putnam_1982_b2_tail (p : ℤ × ℤ) (q : ℝ × ℝ) : ℝ :=
  (({q : ℝ × ℝ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2} :
      Set (ℝ × ℝ)).indicator
    (fun q : ℝ × ℝ => Real.exp (-(q.1^2 + q.2^2)))) q

private lemma putnam_1982_b2_tail_measurableSet (p : ℤ × ℤ) :
    MeasurableSet
      {q : ℝ × ℝ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2} := by
  measurability

private lemma putnam_1982_b2_tail_integrable (p : ℤ × ℤ) :
    Integrable (putnam_1982_b2_tail p) := by
  have hbase :=
    putnam_1982_b2_prod_gaussian_integrable.indicator
      (putnam_1982_b2_tail_measurableSet p)
  refine hbase.congr ?_
  filter_upwards with q
  by_cases hq :
      q ∈ ({q : ℝ × ℝ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2} :
        Set (ℝ × ℝ))
  · simp [putnam_1982_b2_tail, hq]
  · simp [putnam_1982_b2_tail, hq]

private lemma putnam_1982_b2_tail_integral (p : ℤ × ℤ) :
    ∫ q : ℝ × ℝ, putnam_1982_b2_tail p q =
      Real.pi * Real.exp (-((p.1 : ℝ)^2 + (p.2 : ℝ)^2)) := by
  let c : ℝ := (p.1 : ℝ)^2 + (p.2 : ℝ)^2
  have hc : 0 ≤ c := by
    dsimp [c]
    nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
  have hs : MeasurableSet {q : ℝ × ℝ | c ≤ q.1^2 + q.2^2} := by
    measurability
  have htail_eq :
      (fun q : ℝ × ℝ => putnam_1982_b2_tail p q) =ᶠ[ae volume]
        fun q : ℝ × ℝ =>
          ({q : ℝ × ℝ | c ≤ q.1^2 + q.2^2}.indicator
            fun q : ℝ × ℝ => Real.exp (-(q.1^2 + q.2^2))) q := by
    filter_upwards with q
    by_cases hq :
        q ∈ ({q : ℝ × ℝ | c ≤ q.1^2 + q.2^2} : Set (ℝ × ℝ))
    · have hq' :
          q ∈ ({q : ℝ × ℝ |
            (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2} : Set (ℝ × ℝ)) := by
          simpa [c] using hq
      simp [putnam_1982_b2_tail, hq, hq']
    · have hq' :
          q ∉ ({q : ℝ × ℝ |
            (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2} : Set (ℝ × ℝ)) := by
          simpa [c] using hq
      simp [putnam_1982_b2_tail, hq, hq']
  calc
    ∫ q : ℝ × ℝ, putnam_1982_b2_tail p q
        = ∫ q : ℝ × ℝ,
            ({q : ℝ × ℝ | c ≤ q.1^2 + q.2^2}.indicator
              fun q : ℝ × ℝ => Real.exp (-(q.1^2 + q.2^2))) q := by
          exact integral_congr_ae htail_eq
    _ = ∫ q : ℝ × ℝ in {q : ℝ × ℝ | c ≤ q.1^2 + q.2^2},
            Real.exp (-(q.1^2 + q.2^2)) := by
          exact
            (integral_indicator (μ := volume)
              (f := fun q : ℝ × ℝ => Real.exp (-(q.1^2 + q.2^2))) hs)
    _ = Real.pi * Real.exp (-c) := putnam_1982_b2_gaussian_tail_integral c hc
    _ = Real.pi * Real.exp (-((p.1 : ℝ)^2 + (p.2 : ℝ)^2)) := by simp [c]

private lemma putnam_1982_b2_tail_norm_integral (p : ℤ × ℤ) :
    ∫ q : ℝ × ℝ, ‖putnam_1982_b2_tail p q‖ =
      Real.pi * Real.exp (-((p.1 : ℝ)^2 + (p.2 : ℝ)^2)) := by
  have hnonneg : ∀ q : ℝ × ℝ, 0 ≤ putnam_1982_b2_tail p q := by
    intro q
    by_cases hq :
        q ∈ ({q : ℝ × ℝ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2} :
          Set (ℝ × ℝ))
    · rw [putnam_1982_b2_tail, Set.indicator_of_mem hq]
      positivity
    · rw [putnam_1982_b2_tail, Set.indicator_of_notMem hq]
  rw [← putnam_1982_b2_tail_integral p]
  apply integral_congr_ae
  filter_upwards with q
  exact Real.norm_of_nonneg (hnonneg q)

private lemma putnam_1982_b2_prod_gaussian_summable :
    Summable fun p : ℤ × ℤ =>
      Real.exp (-((p.1 : ℝ)^2 + (p.2 : ℝ)^2)) := by
  classical
  let f : ℤ → ℝ := fun z => Real.exp (-(z : ℝ)^2)
  have hf : Summable f := by
    simpa [f] using putnam_1982_b2_summable_int_gaussian
  have hf_nonneg : 0 ≤ f := by
    intro z
    positivity
  have hprod : Summable fun p : ℤ × ℤ => f p.1 * f p.2 :=
    hf.mul_of_nonneg hf hf_nonneg hf_nonneg
  refine hprod.congr ?_
  intro p
  simp [f, Real.exp_add]
  ring_nf

private lemma putnam_1982_b2_tail_norm_integrals_summable :
    Summable fun p : ℤ × ℤ =>
      ∫ q : ℝ × ℝ, ‖putnam_1982_b2_tail p q‖ := by
  have hscaled : Summable fun p : ℤ × ℤ =>
      Real.pi * Real.exp (-((p.1 : ℝ)^2 + (p.2 : ℝ)^2)) :=
    Summable.mul_left Real.pi putnam_1982_b2_prod_gaussian_summable
  exact hscaled.congr fun p => (putnam_1982_b2_tail_norm_integral p).symm

private lemma putnam_1982_b2_tail_tsum_eq_lattice_count (q : ℝ × ℝ) :
    (∑' p : ℤ × ℤ, putnam_1982_b2_tail p q) =
      ({p : ℤ × ℤ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2}.ncard : ℝ) *
        Real.exp (-(q.1^2 + q.2^2)) := by
  classical
  let e : ℝ := Real.exp (-(q.1^2 + q.2^2))
  calc
    (∑' p : ℤ × ℤ, putnam_1982_b2_tail p q)
        = ∑' p : ℤ × ℤ,
            (if (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2 then (1 : ℝ) else 0) * e := by
          apply tsum_congr
          intro p
          by_cases hp : (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2
          · have hmem :
                q ∈ ({q : ℝ × ℝ |
                  (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2} : Set (ℝ × ℝ)) := hp
            simp [putnam_1982_b2_tail, e, hp, hmem]
          · have hmem :
                q ∉ ({q : ℝ × ℝ |
                  (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2} : Set (ℝ × ℝ)) := by
                exact hp
            simp [putnam_1982_b2_tail, e, hp, hmem]
    _ = (∑' p : ℤ × ℤ,
            if (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2 then (1 : ℝ) else 0) * e := by
          rw [tsum_mul_right]
    _ = ({p : ℤ × ℤ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2}.ncard : ℝ) *
        Real.exp (-(q.1^2 + q.2^2)) := by
          rw [← putnam_1982_b2_lattice_ncard_eq_tsum_indicator q.1 q.2]

private lemma putnam_1982_b2_tail_summable_at (q : ℝ × ℝ) :
    Summable fun p : ℤ × ℤ => putnam_1982_b2_tail p q := by
  classical
  let s : Set (ℤ × ℤ) :=
    {p : ℤ × ℤ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2}
  have hs : s.Finite := putnam_1982_b2_lattice_finite q.1 q.2
  refine summable_of_ne_finset_zero (s := hs.toFinset) ?_
  intro p hps'
  have hps : p ∉ s := by simpa using hps'
  have hq :
      q ∉ ({q : ℝ × ℝ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2} :
        Set (ℝ × ℝ)) := by
    simpa [s] using hps
  simp [putnam_1982_b2_tail, hq]

private lemma putnam_1982_b2_tail_tsum_aestronglyMeasurable :
    AEStronglyMeasurable
      (fun q : ℝ × ℝ => ∑' p : ℤ × ℤ, putnam_1982_b2_tail p q) := by
  let L : SummationFilter (ℤ × ℤ) := SummationFilter.unconditional (ℤ × ℤ)
  refine aestronglyMeasurable_of_tendsto_ae
    (μ := volume) L.filter
    (f := fun s : Finset (ℤ × ℤ) =>
      fun q : ℝ × ℝ => ∑ p ∈ s, putnam_1982_b2_tail p q)
    (g := fun q : ℝ × ℝ => ∑' p : ℤ × ℤ, putnam_1982_b2_tail p q) ?_ ?_
  · intro s
    exact s.aestronglyMeasurable_fun_sum fun p _hp =>
      (putnam_1982_b2_tail_integrable p).1
  · filter_upwards with q
    exact (putnam_1982_b2_tail_summable_at q).hasSum

private lemma putnam_1982_b2_tail_tsum_integrable :
    Integrable (fun q : ℝ × ℝ => ∑' p : ℤ × ℤ, putnam_1982_b2_tail p q) := by
  refine ⟨putnam_1982_b2_tail_tsum_aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hlin_terms :
      (∑' p : ℤ × ℤ, ∫⁻ q : ℝ × ℝ, ‖putnam_1982_b2_tail p q‖ₑ) < ⊤ := by
    have hrewrite :
        (fun p : ℤ × ℤ => ∫⁻ q : ℝ × ℝ, ‖putnam_1982_b2_tail p q‖ₑ) =
          fun p : ℤ × ℤ => ENNReal.ofReal (∫ q : ℝ × ℝ, ‖putnam_1982_b2_tail p q‖) := by
      funext p
      exact (ofReal_integral_norm_eq_lintegral_enorm
        (putnam_1982_b2_tail_integrable p)).symm
    rw [hrewrite]
    exact putnam_1982_b2_tail_norm_integrals_summable.tsum_ofReal_lt_top
  have hlin :
      ∫⁻ q : ℝ × ℝ, (∑' p : ℤ × ℤ, ‖putnam_1982_b2_tail p q‖ₑ) < ⊤ := by
    rw [lintegral_tsum fun p => (putnam_1982_b2_tail_integrable p).1.enorm]
    exact hlin_terms
  exact (lintegral_mono fun q => enorm_tsum_le_tsum_enorm).trans_lt hlin

private lemma putnam_1982_b2_lattice_count_integrable :
    Integrable fun q : ℝ × ℝ =>
      ({p : ℤ × ℤ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2}.ncard : ℝ) *
        Real.exp (-(q.1^2 + q.2^2)) :=
  putnam_1982_b2_tail_tsum_integrable.congr <|
    Eventually.of_forall fun q => putnam_1982_b2_tail_tsum_eq_lattice_count q

private lemma putnam_1982_b2_lattice_count_product_integral :
    ∫ q : ℝ × ℝ,
      ({p : ℤ × ℤ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2}.ncard : ℝ) *
        Real.exp (-(q.1^2 + q.2^2)) =
      Real.pi *
        (2 * (∑' n : ℕ, Real.exp (-(n : ℝ)^2)) - 1)^2 := by
  classical
  have hswap :
      (∑' p : ℤ × ℤ, ∫ q : ℝ × ℝ, putnam_1982_b2_tail p q) =
        ∫ q : ℝ × ℝ, ∑' p : ℤ × ℤ, putnam_1982_b2_tail p q :=
    integral_tsum_of_summable_integral_norm
      (fun p : ℤ × ℤ => putnam_1982_b2_tail_integrable p)
      putnam_1982_b2_tail_norm_integrals_summable
  calc
    ∫ q : ℝ × ℝ,
      ({p : ℤ × ℤ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2}.ncard : ℝ) *
        Real.exp (-(q.1^2 + q.2^2))
        = ∫ q : ℝ × ℝ, ∑' p : ℤ × ℤ, putnam_1982_b2_tail p q := by
          exact integral_congr_ae <|
            Eventually.of_forall fun q => (putnam_1982_b2_tail_tsum_eq_lattice_count q).symm
    _ = ∑' p : ℤ × ℤ, ∫ q : ℝ × ℝ, putnam_1982_b2_tail p q := hswap.symm
    _ = ∑' p : ℤ × ℤ,
          Real.pi * Real.exp (-((p.1 : ℝ)^2 + (p.2 : ℝ)^2)) := by
          apply tsum_congr
          intro p
          exact putnam_1982_b2_tail_integral p
    _ = Real.pi *
          (∑' p : ℤ × ℤ, Real.exp (-((p.1 : ℝ)^2 + (p.2 : ℝ)^2))) := by
          rw [tsum_mul_left]
    _ = Real.pi * (∑' z : ℤ, Real.exp (-(z : ℝ)^2))^2 := by
          rw [putnam_1982_b2_tsum_prod_gaussian]
    _ = Real.pi *
          (2 * (∑' n : ℕ, Real.exp (-(n : ℝ)^2)) - 1)^2 := by
          rw [putnam_1982_b2_int_tsum_eq_nat_tsum]

/--
Let $A(x, y)$ denote the number of points $(m, n)$ with integer coordinates $m$ and $n$ where $m^2 + n^2 \le x^2 + y^2$. Also, let $g = \sum_{k = 0}^{\infty} e^{-k^2}$. Express the value $$\int_{-\infty}^{\infty}\int_{-\infty}^{\infty} A(x, y)e^{-x^2 - y^2} dx dy$$ as a polynomial in $g$.
-/
theorem putnam_1982_b2
(A : ℝ × ℝ → ℕ)
(g I : ℝ)
(hA : A = fun (x, y) => {(m, n) : ℤ × ℤ | m^2 + n^2 ≤ x^2 + y^2}.ncard)
(hg : g = ∑' k : ℕ, Real.exp (-k^2))
(hI : I = ∫ y : ℝ, ∫ x : ℝ, A (x, y) * Real.exp (-x^2 - y^2))
: I = putnam_1982_b2_solution.eval g :=
by
  classical
  let F : ℝ × ℝ → ℝ := fun q =>
    ({p : ℤ × ℤ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2}.ncard : ℝ) *
      Real.exp (-(q.1^2 + q.2^2))
  have hiter :
      (∫ y : ℝ, ∫ x : ℝ, A (x, y) * Real.exp (-x^2 - y^2)) =
        ∫ y : ℝ, ∫ x : ℝ, F (x, y) := by
    rw [hA]
    apply integral_congr_ae
    filter_upwards with y
    apply integral_congr_ae
    filter_upwards with x
    change
      (({p : ℤ × ℤ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ x^2 + y^2}.ncard : ℝ) *
          Real.exp (-x^2 - y^2)) =
        (({p : ℤ × ℤ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ x^2 + y^2}.ncard : ℝ) *
          Real.exp (-(x^2 + y^2)))
    congr 1
    ring_nf
  have hprod_iter :
      ∫ q : ℝ × ℝ, F q = ∫ y : ℝ, ∫ x : ℝ, F (x, y) := by
    simpa [F, ← Measure.volume_eq_prod] using
      (integral_prod_symm
        (f := fun q : ℝ × ℝ =>
          ({p : ℤ × ℤ | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ q.1^2 + q.2^2}.ncard : ℝ) *
            Real.exp (-(q.1^2 + q.2^2)))
        putnam_1982_b2_lattice_count_integrable)
  have hvalue : I = Real.pi * (2 * g - 1)^2 := by
    calc
      I = ∫ y : ℝ, ∫ x : ℝ, A (x, y) * Real.exp (-x^2 - y^2) := hI
      _ = ∫ y : ℝ, ∫ x : ℝ, F (x, y) := hiter
      _ = ∫ q : ℝ × ℝ, F q := hprod_iter.symm
      _ = Real.pi *
          (2 * (∑' n : ℕ, Real.exp (-(n : ℝ)^2)) - 1)^2 := by
          simpa [F] using putnam_1982_b2_lattice_count_product_integral
      _ = Real.pi * (2 * g - 1)^2 := by
          rw [hg]
  rw [putnam_1982_b2_solution_eval]
  exact hvalue
