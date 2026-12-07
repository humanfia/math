import Mathlib

open intervalIntegral MvPolynomial Real

noncomputable section

private abbrev putnam_2009_b4_D : Submodule ℝ (MvPolynomial (Fin 2) ℝ) :=
  MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2009

private lemma putnam_2009_b4_fin2_sum (s : Fin 2 →₀ ℕ) :
    s.sum (fun _ e => e) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype]
  · simp [Fin.sum_univ_two]
  · intro i
    rfl

private def putnam_2009_b4_trigMonomial (a b : ℕ) (t : ℝ) : ℝ :=
  cos t ^ a * sin t ^ b

private lemma putnam_2009_b4_trigMonomial_add_pi {a b : ℕ} (h : Odd (a + b)) (t : ℝ) :
    putnam_2009_b4_trigMonomial a b (t + π) = -putnam_2009_b4_trigMonomial a b t := by
  unfold putnam_2009_b4_trigMonomial
  rw [Real.cos_add_pi, Real.sin_add_pi]
  calc
    (-cos t) ^ a * (-sin t) ^ b =
        (-1 : ℝ) ^ a * cos t ^ a * ((-1 : ℝ) ^ b * sin t ^ b) := by
      rw [show -cos t = (-1 : ℝ) * cos t by ring,
        show -sin t = (-1 : ℝ) * sin t by ring]
      rw [mul_pow, mul_pow]
    _ = (-1 : ℝ) ^ (a + b) * (cos t ^ a * sin t ^ b) := by
      rw [pow_add]
      ring
    _ = -(cos t ^ a * sin t ^ b) := by
      rw [h.neg_one_pow]
      ring

private lemma putnam_2009_b4_trigMonomial_intervalIntegrable (a b : ℕ) (u v : ℝ) :
    IntervalIntegrable (putnam_2009_b4_trigMonomial a b) MeasureTheory.volume u v := by
  exact ((continuous_cos.pow a).mul (continuous_sin.pow b)).intervalIntegrable u v

private lemma putnam_2009_b4_integral_trigMonomial_odd {a b : ℕ} (h : Odd (a + b)) :
    (∫ t in (0 : ℝ)..(2 * π), putnam_2009_b4_trigMonomial a b t) = 0 := by
  have hsplit :
      (∫ t in (0 : ℝ)..(2 * π), putnam_2009_b4_trigMonomial a b t) =
        (∫ t in (0 : ℝ)..π, putnam_2009_b4_trigMonomial a b t) +
          (∫ t in π..(2 * π), putnam_2009_b4_trigMonomial a b t) := by
    rw [show (2 : ℝ) * π = π + π by ring]
    exact (integral_add_adjacent_intervals
      (putnam_2009_b4_trigMonomial_intervalIntegrable a b 0 π)
      (putnam_2009_b4_trigMonomial_intervalIntegrable a b π (π + π))).symm
  rw [hsplit]
  have hshift :
      (∫ t in π..(2 * π), putnam_2009_b4_trigMonomial a b t) =
        (∫ t in (0 : ℝ)..π, putnam_2009_b4_trigMonomial a b (t + π)) := by
    rw [show (2 : ℝ) * π = π + π by ring]
    simpa only [zero_add] using (intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := π)
      (f := fun t => putnam_2009_b4_trigMonomial a b t) π).symm
  rw [hshift]
  simp_rw [putnam_2009_b4_trigMonomial_add_pi h]
  rw [integral_neg]
  ring

private def putnam_2009_b4_angularCoeff (s : Fin 2 →₀ ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * π), cos t ^ (s 0) * sin t ^ (s 1)

private lemma putnam_2009_b4_angularCoeff_eq_zero_of_odd {s : Fin 2 →₀ ℕ}
    (h : Odd (s.sum (fun _ e => e))) :
    putnam_2009_b4_angularCoeff s = 0 := by
  unfold putnam_2009_b4_angularCoeff
  change (∫ t in (0 : ℝ)..(2 * π),
    putnam_2009_b4_trigMonomial (s 0) (s 1) t) = 0
  exact putnam_2009_b4_integral_trigMonomial_odd
    (by simpa [putnam_2009_b4_fin2_sum] using h)

private noncomputable def putnam_2009_b4_meanLinear :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] Polynomial ℝ :=
  (Finsupp.linearCombination ℝ (fun s : Fin 2 →₀ ℕ =>
    putnam_2009_b4_angularCoeff s •
      (Polynomial.X : Polynomial ℝ) ^ (s.sum (fun _ e => e)))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

private lemma putnam_2009_b4_meanLinear_apply (P : MvPolynomial (Fin 2) ℝ) :
    putnam_2009_b4_meanLinear P =
      P.coeff.sum fun s c => c •
        (putnam_2009_b4_angularCoeff s •
          (Polynomial.X : Polynomial ℝ) ^ (s.sum fun _ e => e)) := by
  change Finsupp.linearCombination ℝ (fun s : Fin 2 →₀ ℕ =>
    putnam_2009_b4_angularCoeff s •
      (Polynomial.X : Polynomial ℝ) ^ (s.sum (fun _ e => e))) P.coeff = _
  rw [Finsupp.linearCombination_apply]

private lemma putnam_2009_b4_meanLinear_monomial (s : Fin 2 →₀ ℕ) (c : ℝ) :
    putnam_2009_b4_meanLinear (MvPolynomial.monomial s c) =
      c • (putnam_2009_b4_angularCoeff s •
        (Polynomial.X : Polynomial ℝ) ^ (s.sum (fun _ e => e))) := by
  change Finsupp.linearCombination ℝ (fun s : Fin 2 →₀ ℕ =>
    putnam_2009_b4_angularCoeff s •
      (Polynomial.X : Polynomial ℝ) ^ (s.sum (fun _ e => e))) (MvPolynomial.monomial s c).coeff = _
  have hmc : (MvPolynomial.monomial s c).coeff = Finsupp.single s c := by
    first
    | rfl
    | (ext m; simp [MvPolynomial.coeff_monomial, Finsupp.single_apply])
  rw [hmc, Finsupp.linearCombination_single]

private lemma putnam_2009_b4_eval_meanLinear_monomial
    (s : Fin 2 →₀ ℕ) (c r : ℝ) :
    Polynomial.eval r (putnam_2009_b4_meanLinear (MvPolynomial.monomial s c)) =
      c * r ^ (s.sum (fun _ e => e)) * putnam_2009_b4_angularCoeff s := by
  rw [putnam_2009_b4_meanLinear_monomial]
  simp [mul_comm, mul_left_comm]

private lemma putnam_2009_b4_continuous_circle_eval
    (P : MvPolynomial (Fin 2) ℝ) (r : ℝ) :
    Continuous fun t : ℝ => MvPolynomial.eval ![r * Real.cos t, r * Real.sin t] P := by
  refine (MvPolynomial.continuous_eval (p := P)).comp ?_
  refine continuous_pi ?_
  intro i
  fin_cases i <;> simp <;> fun_prop

private lemma putnam_2009_b4_intervalIntegrable_circle_eval
    (P : MvPolynomial (Fin 2) ℝ) (r a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => MvPolynomial.eval ![r * Real.cos t, r * Real.sin t] P)
      MeasureTheory.volume a b :=
  (putnam_2009_b4_continuous_circle_eval P r).intervalIntegrable a b

private noncomputable def putnam_2009_b4_circleIntegralLinear (r : ℝ) :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun P := ∫ t in (0 : ℝ)..(2 * π),
    MvPolynomial.eval ![r * Real.cos t, r * Real.sin t] P
  map_add' P Q := by
    simp_rw [MvPolynomial.eval_add]
    exact intervalIntegral.integral_add
      (putnam_2009_b4_intervalIntegrable_circle_eval P r 0 (2 * π))
      (putnam_2009_b4_intervalIntegrable_circle_eval Q r 0 (2 * π))
  map_smul' c P := by
    change (∫ t in (0 : ℝ)..(2 * π),
        MvPolynomial.eval ![r * Real.cos t, r * Real.sin t] (c • P)) =
      c • (∫ t in (0 : ℝ)..(2 * π),
        MvPolynomial.eval ![r * Real.cos t, r * Real.sin t] P)
    simp_rw [smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C]
    exact intervalIntegral.integral_const_mul c
      (fun t : ℝ => MvPolynomial.eval ![r * Real.cos t, r * Real.sin t] P)

private lemma putnam_2009_b4_eval_circle_monomial
    (s : Fin 2 →₀ ℕ) (c r t : ℝ) :
    MvPolynomial.eval ![r * Real.cos t, r * Real.sin t] (MvPolynomial.monomial s c) =
      c * r ^ (s.sum (fun _ e => e)) * (Real.cos t ^ s 0 * Real.sin t ^ s 1) := by
  rw [MvPolynomial.eval_monomial]
  rw [Finsupp.prod]
  rw [show (∏ x ∈ s.support,
      (![r * Real.cos t, r * Real.sin t] : Fin 2 → ℝ) x ^ s x) =
      ∏ x : Fin 2, (![r * Real.cos t, r * Real.sin t] : Fin 2 → ℝ) x ^ s x by
    apply Finset.prod_subset
    · intro x hx
      simp
    · intro x hxall hxnot
      have hsx : s x = 0 := by simpa [Finsupp.mem_support_iff] using hxnot
      simp [hsx]]
  rw [Fin.prod_univ_two]
  simp
  rw [putnam_2009_b4_fin2_sum, pow_add]
  ring

private lemma putnam_2009_b4_circleIntegralLinear_monomial
    (s : Fin 2 →₀ ℕ) (c r : ℝ) :
    putnam_2009_b4_circleIntegralLinear r (MvPolynomial.monomial s c) =
      c * r ^ (s.sum (fun _ e => e)) * putnam_2009_b4_angularCoeff s := by
  change (∫ t in (0 : ℝ)..(2 * π),
    MvPolynomial.eval ![r * Real.cos t, r * Real.sin t] (MvPolynomial.monomial s c)) = _
  simp_rw [putnam_2009_b4_eval_circle_monomial s c r]
  rw [show (fun t : ℝ => c * r ^ s.sum (fun x e => e) *
      (Real.cos t ^ s 0 * Real.sin t ^ s 1)) =
      fun t : ℝ => (c * r ^ s.sum (fun x e => e)) *
        (Real.cos t ^ s 0 * Real.sin t ^ s 1) by rfl]
  rw [intervalIntegral.integral_const_mul]
  simp [putnam_2009_b4_angularCoeff]

private lemma putnam_2009_b4_circleIntegralLinear_eq_eval_meanLinear (r : ℝ) :
    putnam_2009_b4_circleIntegralLinear r =
      (Polynomial.leval r).comp putnam_2009_b4_meanLinear := by
  ext s
  change putnam_2009_b4_circleIntegralLinear r (MvPolynomial.monomial s (1 : ℝ)) =
    Polynomial.eval r (putnam_2009_b4_meanLinear (MvPolynomial.monomial s (1 : ℝ)))
  rw [putnam_2009_b4_circleIntegralLinear_monomial,
    putnam_2009_b4_eval_meanLinear_monomial]

private lemma putnam_2009_b4_polynomial_eq_zero_of_eval_pos (p : Polynomial ℝ)
    (h : ∀ r : ℝ, 0 < r → Polynomial.eval r p = 0) : p = 0 := by
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (f := fun i : Fin (p.natDegree + 1) => (i : ℝ) + 1) ?inj ?eval ?card
  · intro a b hab
    apply Fin.ext
    have : ((a : ℕ) : ℝ) = (b : ℕ) := by linarith
    exact_mod_cast this
  · intro i
    exact h ((i : ℝ) + 1) (by positivity)
  · simp

private lemma putnam_2009_b4_balanced_iff_meanLinear_eq_zero
    (IsBalanced : MvPolynomial (Fin 2) ℝ → Prop)
    (IsBalanced_def : ∀ P, IsBalanced P ↔ ∀ r > 0,
      (∫ t in (0 : ℝ)..(2 * π), MvPolynomial.eval ![r * Real.cos t, r * Real.sin t] P) /
          (2 * π * r) = 0)
    (P : MvPolynomial (Fin 2) ℝ) :
    IsBalanced P ↔ putnam_2009_b4_meanLinear P = 0 := by
  rw [IsBalanced_def P]
  constructor
  · intro h
    apply putnam_2009_b4_polynomial_eq_zero_of_eval_pos
    intro r hr
    have hzero := h r hr
    have hden : 2 * π * r ≠ 0 := by positivity
    have hintegral :
        (∫ t in (0 : ℝ)..(2 * π),
          MvPolynomial.eval ![r * Real.cos t, r * Real.sin t] P) = 0 := by
      exact (div_eq_zero_iff.mp hzero).resolve_right hden
    change ((Polynomial.leval r).comp putnam_2009_b4_meanLinear) P = 0
    rw [← LinearMap.congr_fun (putnam_2009_b4_circleIntegralLinear_eq_eval_meanLinear r) P]
    exact hintegral
  · intro hmean r hr
    have hintegral :
        (∫ t in (0 : ℝ)..(2 * π),
          MvPolynomial.eval ![r * Real.cos t, r * Real.sin t] P) = 0 := by
      change putnam_2009_b4_circleIntegralLinear r P = 0
      rw [LinearMap.congr_fun (putnam_2009_b4_circleIntegralLinear_eq_eval_meanLinear r) P]
      simp [hmean]
    rw [hintegral]
    simp

private lemma putnam_2009_b4_coeff_meanLinear_eq_zero_of_odd {n : ℕ} (hn : Odd n)
    (P : MvPolynomial (Fin 2) ℝ) :
    (putnam_2009_b4_meanLinear P).coeff n = 0 := by
  rw [putnam_2009_b4_meanLinear_apply]
  rw [Finsupp.sum]
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro s hs
  by_cases hns : n = s.sum (fun _ e => e)
  · have hsodd : Odd (s.sum (fun _ e => e)) := hns ▸ hn
    simp [hns, putnam_2009_b4_angularCoeff_eq_zero_of_odd hsodd]
  · simp [Polynomial.coeff_smul, Polynomial.coeff_X_pow, hns]

private lemma putnam_2009_b4_coeff_meanLinear_eq_zero_of_gt {n : ℕ} (hn : 2009 < n)
    (p : putnam_2009_b4_D) :
    (putnam_2009_b4_meanLinear p.1).coeff n = 0 := by
  rw [putnam_2009_b4_meanLinear_apply]
  rw [Finsupp.sum]
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro s hs
  have hsdeg : s.sum (fun _ e => e) ≤ 2009 := by
    have hp := p.2
    change p.1 ∈ MvPolynomial.restrictSupport ℝ
      {s : Fin 2 →₀ ℕ | s.sum (fun _ e => e) ≤ 2009} at hp
    rw [MvPolynomial.mem_restrictSupport_iff] at hp
    exact hp hs
  simp [Polynomial.coeff_smul, Polynomial.coeff_X_pow,
    if_neg (by omega : n ≠ s.sum (fun _ e => e))]

private noncomputable def putnam_2009_b4_averageCoeffs :
    putnam_2009_b4_D →ₗ[ℝ] (Fin 1005 → ℝ) :=
  LinearMap.pi (fun k : Fin 1005 =>
    (Polynomial.lcoeff ℝ (2 * (k : ℕ))).comp
      (putnam_2009_b4_meanLinear.comp putnam_2009_b4_D.subtype))

private lemma putnam_2009_b4_averageCoeffs_apply
    (p : putnam_2009_b4_D) (k : Fin 1005) :
    putnam_2009_b4_averageCoeffs p k =
      (putnam_2009_b4_meanLinear p.1).coeff (2 * (k : ℕ)) := by
  simp [putnam_2009_b4_averageCoeffs, Polynomial.lcoeff_apply]

private lemma putnam_2009_b4_averageCoeffs_eq_zero_iff_meanLinear_eq_zero
    (p : putnam_2009_b4_D) :
    putnam_2009_b4_averageCoeffs p = 0 ↔ putnam_2009_b4_meanLinear p.1 = 0 := by
  constructor
  · intro h
    ext n
    by_cases hnodd : Odd n
    · simpa using putnam_2009_b4_coeff_meanLinear_eq_zero_of_odd hnodd p.1
    · rcases Nat.not_odd_iff_even.mp hnodd with ⟨k, hk⟩
      have hn2 : n = 2 * k := by omega
      by_cases hklt : k < 1005
      · let j : Fin 1005 := ⟨k, hklt⟩
        have hj := congr_fun h j
        rw [Pi.zero_apply] at hj
        simpa [putnam_2009_b4_averageCoeffs_apply, j, hn2] using hj
      · have hgt : 2009 < n := by omega
        simpa using putnam_2009_b4_coeff_meanLinear_eq_zero_of_gt hgt p
  · intro h
    ext k
    simp [putnam_2009_b4_averageCoeffs_apply, h]

private def putnam_2009_b4_xEven (k : Fin 1005) : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) (2 * (k : ℕ))

private lemma putnam_2009_b4_xEven_sum (k : Fin 1005) :
    (putnam_2009_b4_xEven k).sum (fun _ e => e) = 2 * (k : ℕ) := by
  rw [putnam_2009_b4_fin2_sum]
  simp [putnam_2009_b4_xEven]

private lemma putnam_2009_b4_xEven_memD (k : Fin 1005) :
    MvPolynomial.monomial (putnam_2009_b4_xEven k) (1 : ℝ) ∈ putnam_2009_b4_D := by
  rw [MvPolynomial.mem_restrictTotalDegree]
  rw [MvPolynomial.totalDegree_monomial _ (one_ne_zero : (1 : ℝ) ≠ 0)]
  rw [putnam_2009_b4_xEven_sum]
  omega

private def putnam_2009_b4_xEvenD (k : Fin 1005) : putnam_2009_b4_D :=
  ⟨MvPolynomial.monomial (putnam_2009_b4_xEven k) (1 : ℝ),
    putnam_2009_b4_xEven_memD k⟩

private lemma putnam_2009_b4_angularCoeff_xEven_pos (k : Fin 1005) :
    0 < putnam_2009_b4_angularCoeff (putnam_2009_b4_xEven k) := by
  unfold putnam_2009_b4_angularCoeff putnam_2009_b4_xEven
  simp
  apply intervalIntegral.integral_pos (by positivity)
  · exact (continuous_cos.pow (2 * (k : ℕ))).continuousOn
  · intro x hx
    rw [show 2 * (k : ℕ) = (k : ℕ) + (k : ℕ) by ring, pow_add]
    exact mul_self_nonneg _
  · refine ⟨0, ?_, ?_⟩
    · exact Set.left_mem_Icc.mpr (by positivity)
    · simp

private lemma putnam_2009_b4_averageCoeffs_xEvenD (k j : Fin 1005) :
    putnam_2009_b4_averageCoeffs (putnam_2009_b4_xEvenD k) j =
      if j = k then putnam_2009_b4_angularCoeff (putnam_2009_b4_xEven k) else 0 := by
  rw [putnam_2009_b4_averageCoeffs_apply]
  by_cases h : j = k
  · subst j
    simp [putnam_2009_b4_xEvenD, putnam_2009_b4_meanLinear_monomial,
      putnam_2009_b4_xEven_sum]
  · have hmul : 2 * (j : ℕ) ≠ 2 * (k : ℕ) := by
      intro hmul
      exact h (Fin.ext (by omega))
    simp [putnam_2009_b4_xEvenD, putnam_2009_b4_meanLinear_monomial,
      putnam_2009_b4_xEven_sum, h, hmul]

private lemma putnam_2009_b4_averageCoeffs_surjective :
    Function.Surjective putnam_2009_b4_averageCoeffs := by
  intro f
  let pre : putnam_2009_b4_D :=
    ∑ k : Fin 1005,
      (f k / putnam_2009_b4_angularCoeff (putnam_2009_b4_xEven k)) •
        putnam_2009_b4_xEvenD k
  refine ⟨pre, ?_⟩
  ext j
  simp only [pre, map_sum, LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [putnam_2009_b4_averageCoeffs_xEvenD]
    simp
    exact div_mul_cancel₀ (f j)
      (ne_of_gt (putnam_2009_b4_angularCoeff_xEven_pos j))
  · intro k hk hkj
    rw [putnam_2009_b4_averageCoeffs_xEvenD]
    have hjk : j ≠ k := fun h => hkj h.symm
    simp [hjk]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private abbrev putnam_2009_b4_BPair := {p : ℕ × ℕ // p.1 + p.2 ≤ 2009}

private def putnam_2009_b4_pairDeg (p : putnam_2009_b4_BPair) : Fin 2010 :=
  ⟨p.1.1 + p.1.2, Nat.lt_succ_of_le p.2⟩

private noncomputable def putnam_2009_b4_expPairEquiv :
    {s : Fin 2 →₀ ℕ // s.sum (fun _ e => e) ≤ 2009} ≃ putnam_2009_b4_BPair where
  toFun s := ⟨(s.1 0, s.1 1), by simpa [putnam_2009_b4_fin2_sum] using s.2⟩
  invFun p :=
    ⟨Finsupp.single (0 : Fin 2) p.1.1 + Finsupp.single (1 : Fin 2) p.1.2, by
      rw [putnam_2009_b4_fin2_sum]
      simpa using p.2⟩
  left_inv s := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext <;> simp

private noncomputable def putnam_2009_b4_pairFiberEquiv (d : Fin 2010) :
    {p : putnam_2009_b4_BPair // putnam_2009_b4_pairDeg p = d} ≃ Fin ((d : ℕ) + 1) where
  toFun p := ⟨p.1.1.1, by
    have hdeg : p.1.1.1 + p.1.1.2 = (d : ℕ) := by
      exact congrArg Fin.val p.2
    omega⟩
  invFun a :=
    ⟨⟨((a : ℕ), (d : ℕ) - (a : ℕ)), by
      have ha : (a : ℕ) ≤ (d : ℕ) := Nat.le_of_lt_succ a.2
      have hd : (d : ℕ) < 2010 := d.2
      omega⟩, by
      apply Fin.ext
      simp [putnam_2009_b4_pairDeg]
      have ha : (a : ℕ) ≤ (d : ℕ) := Nat.le_of_lt_succ a.2
      omega⟩
  left_inv p := by
    ext <;> simp [putnam_2009_b4_pairDeg]
    have hdeg : p.1.1.1 + p.1.1.2 = (d : ℕ) := congrArg Fin.val p.2
    omega
  right_inv a := by
    apply Fin.ext
    simp

private lemma putnam_2009_b4_natCard_BPair : Nat.card putnam_2009_b4_BPair = 2021055 := by
  classical
  haveI : ∀ d : Fin 2010,
      Fintype {p : putnam_2009_b4_BPair // putnam_2009_b4_pairDeg p = d} := fun d =>
    Fintype.ofEquiv (Fin ((d : ℕ) + 1)) (putnam_2009_b4_pairFiberEquiv d).symm
  have hfiber : ∀ d : Fin 2010,
      Fintype.card {p : putnam_2009_b4_BPair // putnam_2009_b4_pairDeg p = d} =
        (d : ℕ) + 1 := by
    intro d
    rw [Fintype.card_congr (putnam_2009_b4_pairFiberEquiv d)]
    simp
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv putnam_2009_b4_pairDeg)
  rw [← h]
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_sigma]
  simp_rw [hfiber]
  rw [show (∑ d : Fin 2010, ((d : ℕ) + 1)) =
      ∑ i ∈ Finset.range 2010, (i + 1) by
    exact Fin.sum_univ_eq_sum_range (fun i => i + 1) 2010]
  rw [Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const, Finset.card_range]
  norm_num

private lemma putnam_2009_b4_natCard_exponents :
    Nat.card {s : Fin 2 →₀ ℕ // s.sum (fun _ e => e) ≤ 2009} = 2021055 := by
  rw [Nat.card_congr putnam_2009_b4_expPairEquiv]
  exact putnam_2009_b4_natCard_BPair

private lemma putnam_2009_b4_finrank_D : Module.finrank ℝ putnam_2009_b4_D = 2021055 := by
  classical
  let B : Module.Basis {s : Fin 2 →₀ ℕ // s.sum (fun _ e => e) ≤ 2009}
      ℝ putnam_2009_b4_D :=
    MvPolynomial.basisRestrictSupport ℝ
      {s : Fin 2 →₀ ℕ | s.sum (fun _ e => e) ≤ 2009}
  rw [Module.finrank_eq_nat_card_basis B]
  exact putnam_2009_b4_natCard_exponents

private lemma putnam_2009_b4_finrank_ker_averageCoeffs :
    Module.finrank ℝ (LinearMap.ker putnam_2009_b4_averageCoeffs) = 2020050 := by
  have hrange_top : LinearMap.range putnam_2009_b4_averageCoeffs = ⊤ :=
    LinearMap.range_eq_top.mpr putnam_2009_b4_averageCoeffs_surjective
  have hrange : Module.finrank ℝ (LinearMap.range putnam_2009_b4_averageCoeffs) = 1005 := by
    rw [hrange_top, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hnull := LinearMap.finrank_range_add_finrank_ker putnam_2009_b4_averageCoeffs
  rw [hrange, putnam_2009_b4_finrank_D] at hnull
  omega

abbrev putnam_2009_b4_solution : ℕ := 2020050
-- 2020050
/--
Say that a polynomial with real coefficients in two variables, $x,y$, is \emph{balanced} if the average value of the polynomial on each circle centered at the origin is $0$. The balanced polynomials of degree at most $2009$ form a vector space $V$ over $\mathbb{R}$. Find the dimension of $V$.
-/
theorem putnam_2009_b4
    (IsBalanced : MvPolynomial (Fin 2) ℝ → Prop)
    (IsBalanced_def : ∀ P, IsBalanced P ↔ ∀ r > 0,
      (∫ t in (0 : ℝ)..(2 * π), eval ![r * cos t, r * sin t] P) / (2 * π * r) = 0)
    (V : Submodule ℝ (MvPolynomial (Fin 2) ℝ))
    (V_def : ∀ P, P ∈ V ↔ IsBalanced P ∧ P.totalDegree ≤ 2009) :
    Module.rank ℝ V = putnam_2009_b4_solution := by
  let e : V ≃ₗ[ℝ] LinearMap.ker putnam_2009_b4_averageCoeffs :=
  { toFun := fun (p : V) => by
      have hpV := (V_def p.1).mp p.2
      have hpD : p.1 ∈ putnam_2009_b4_D := by
        rw [MvPolynomial.mem_restrictTotalDegree]
        exact hpV.2
      have hmean : putnam_2009_b4_meanLinear p.1 = 0 :=
        (putnam_2009_b4_balanced_iff_meanLinear_eq_zero IsBalanced IsBalanced_def p.1).mp hpV.1
      have hcoeff : putnam_2009_b4_averageCoeffs ⟨p.1, hpD⟩ = 0 :=
        (putnam_2009_b4_averageCoeffs_eq_zero_iff_meanLinear_eq_zero ⟨p.1, hpD⟩).mpr
          hmean
      exact ⟨⟨p.1, hpD⟩, hcoeff⟩
    invFun := fun (p : LinearMap.ker putnam_2009_b4_averageCoeffs) => by
      have hpdeg : p.1.1.totalDegree ≤ 2009 := by
        exact (MvPolynomial.mem_restrictTotalDegree (σ := Fin 2) (R := ℝ) (m := 2009)
          p.1.1).mp p.1.2
      have hmean : putnam_2009_b4_meanLinear p.1.1 = 0 :=
        (putnam_2009_b4_averageCoeffs_eq_zero_iff_meanLinear_eq_zero p.1).mp p.2
      have hpbal : IsBalanced p.1.1 :=
        (putnam_2009_b4_balanced_iff_meanLinear_eq_zero IsBalanced IsBalanced_def p.1.1).mpr
          hmean
      exact ⟨p.1.1, (V_def p.1.1).mpr ⟨hpbal, hpdeg⟩⟩
    left_inv := by
      intro p
      ext
      rfl
    right_inv := by
      intro p
      ext
      rfl
    map_add' := by
      intro p q
      ext
      rfl
    map_smul' := by
      intro c p
      ext
      rfl }
  have hrankKer :
      Module.rank ℝ (LinearMap.ker putnam_2009_b4_averageCoeffs) = (2020050 : ℕ) := by
    rw [← (LinearMap.ker putnam_2009_b4_averageCoeffs).finrank_eq_rank,
      putnam_2009_b4_finrank_ker_averageCoeffs]
  rw [show Module.rank ℝ V =
      Module.rank ℝ (LinearMap.ker putnam_2009_b4_averageCoeffs) from e.rank_eq]
  simpa [putnam_2009_b4_solution] using hrankKer
