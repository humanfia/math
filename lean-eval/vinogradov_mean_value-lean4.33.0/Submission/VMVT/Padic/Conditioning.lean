import Submission.VMVT.Padic.Uniform

noncomputable section

open scoped BigOperators ComplexConjugate

namespace Submission.VMVT.Padic

lemma exists_small_tau_lambdaStar_gt_lambda_sub
    {p k : ℕ} [Fact p.Prime] (s θ : ℕ) (bound η : ℝ)
    (hk : 0 < k) (hkp : k < p) (hbound : 0 < bound) (hη : 0 < η) :
    ∃ n : ℕ, 0 < (1 / (n + 1 : ℝ)) ∧ (1 / (n + 1 : ℝ)) < bound ∧
      lambda (p := p) (k := k) s θ - η <
        lambdaStar (p := p) (k := k) s θ (1 / (n + 1 : ℝ)) := by
  let u : ℕ → ℝ := fun n =>
    lambdaStar (p := p) (k := k) s θ (1 / (n + 1 : ℝ))
  have hu_cob : Filter.atTop.IsCoboundedUnder (· ≤ ·) u :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun n =>
      lambdaStar_nonneg s θ (1 / (n + 1 : ℝ)) hk hkp
  have hlt : lambda (p := p) (k := k) s θ - η <
      Filter.limsup u Filter.atTop := by
    simpa [lambda, u] using sub_lt_self
      (lambda (p := p) (k := k) s θ) hη
  have hfrequent : ∃ᶠ n : ℕ in Filter.atTop,
      lambda (p := p) (k := k) s θ - η < u n :=
    Filter.frequently_lt_of_lt_limsup hu_cob hlt
  rw [Filter.frequently_atTop] at hfrequent
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hbound
  obtain ⟨n, hmn, hn⟩ := hfrequent m
  refine ⟨n, by positivity, ?_, ?_⟩
  · have hdenom : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right hmn 1
    exact (one_div_le_one_div_of_le (by positivity) hdenom).trans_lt hm
  · exact hn

lemma phaseChar_eq_of_intCast_eq (p B k : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B)) (x y : ℤ)
    (hxy : (x : ZMod (p ^ B)) = y) :
    phaseChar p B k φ α x = phaseChar p B k φ α y := by
  unfold phaseChar
  apply congrArg ZMod.stdAddChar
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  unfold polyEvalMod
  rw [hxy]

lemma residueNumerator_mul_conj_one (p B k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B))
    (ξ : ZMod (p ^ B)) :
    residueNumerator p B B k γ φ α ξ *
        conj (residueNumerator p B B k γ φ α ξ) =
      ∑ x ∈ γ.support.filter (fun n : ℤ => (n : ZMod (p ^ B)) = ξ),
        ∑ y ∈ γ.support.filter (fun n : ℤ => (n : ZMod (p ^ B)) = ξ),
          γ x * conj (γ y) := by
  classical
  unfold residueNumerator
  rw [map_sum]
  simp_rw [map_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  have hxξ := (Finset.mem_filter.mp hx).2
  have hyξ := (Finset.mem_filter.mp hy).2
  have hxy : (x : ZMod (p ^ B)) = y := hxξ.trans hyξ.symm
  have hphase := phaseChar_eq_of_intCast_eq p B k φ α x y hxy
  calc
    γ x * phaseChar p B k φ α x *
        (conj (γ y) * conj (phaseChar p B k φ α y)) =
      γ x * conj (γ y) *
        (phaseChar p B k φ α x * conj (phaseChar p B k φ α y)) := by
          ring
    _ = γ x * conj (γ y) := by
      rw [hphase, Complex.mul_conj, ← Complex.sq_norm, norm_phaseChar]
      norm_num

lemma residueWeightedMoment_one (p B k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B))
    (ξ : ZMod (p ^ B)) :
    (((residueMassSq p B γ ξ *
        ‖normalizedResidueSum p B B k γ φ α ξ‖ ^ 2 : ℝ) : ℂ)) =
      ∑ x ∈ γ.support.filter (fun n : ℤ => (n : ZMod (p ^ B)) = ξ),
        ∑ y ∈ γ.support.filter (fun n : ℤ => (n : ZMod (p ^ B)) = ξ),
          γ x * conj (γ y) := by
  let m := residueMassSq p B γ ξ
  let z := residueNumerator p B B k γ φ α ξ
  have hnum := residueNumerator_mul_conj_one p B k γ φ α ξ
  change (((m * ‖(if m = 0 then 0 else z / Real.sqrt m)‖ ^ 2 : ℝ) : ℂ)) = _
  by_cases hm : m = 0
  · rw [if_pos hm, hm]
    simp only [zero_mul, Complex.ofReal_zero]
    have hz : z = 0 := by
      dsimp [z, m] at hm ⊢
      exact residueNumerator_eq_zero p B B k γ φ α ξ hm
    change z * conj z = _ at hnum
    simpa [hz] using hnum
  · rw [if_neg hm]
    have hmpos : 0 < m := lt_of_le_of_ne (residueMassSq_nonneg p B γ ξ) (Ne.symm hm)
    have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.2 hmpos
    have hsqrtnorm : ‖(Real.sqrt m : ℂ)‖ = Real.sqrt m := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg m)]
    have hreal : m * ‖z / (Real.sqrt m : ℂ)‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [norm_div, hsqrtnorm, div_pow]
      field_simp
      rw [Real.sq_sqrt hmpos.le]
      ring
    rw [hreal, Complex.sq_norm, ← Complex.mul_conj]
    change z * conj z = _
    change z * conj z = _ at hnum
    exact hnum

lemma sum_residue_pair (p B : ℕ) [Fact p.Prime]
    (γ : Coeff) (A : ℤ → ℤ → ℂ) :
    (∑ ξ : ZMod (p ^ B),
      ∑ x ∈ γ.support.filter (fun n : ℤ => (n : ZMod (p ^ B)) = ξ),
        ∑ y ∈ γ.support.filter (fun n : ℤ => (n : ZMod (p ^ B)) = ξ), A x y) =
      ∑ x ∈ γ.support, ∑ y ∈ γ.support,
        if (x : ZMod (p ^ B)) = y then A x y else 0 := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hxy : (x : ZMod (p ^ B)) = y
  · rw [if_pos hxy.symm, if_pos hxy]
  · have hyx : ¬(y : ZMod (p ^ B)) = x := fun h => hxy h.symm
    rw [if_neg hyx, if_neg hxy]

lemma ofReal_Ures_one_eq_residuePairSum (p B k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) :
    ((Ures p B B 1 k γ φ : ℝ) : ℂ) =
      (((massSq γ)⁻¹ : ℝ) : ℂ) *
        ∑ x : γ.support, ∑ y : γ.support,
          if (x.1 : ZMod (p ^ B)) = y.1 then γ x.1 * conj (γ y.1) else 0 := by
  classical
  by_cases hM : massSq γ = 0
  · simp [Ures, hM]
  rw [Ures, if_neg hM]
  push_cast
  congr 1
  calc
    (∑ ξ : ZMod (p ^ B),
        ((residueMassSq p B γ ξ : ℂ) *
          ↑(padicAverage p B k (fun α =>
            ‖normalizedResidueSum p B B k γ φ α ξ‖ ^ (2 * 1))))) =
      ∑ ξ : ZMod (p ^ B),
        ∑ x ∈ γ.support.filter (fun n : ℤ => (n : ZMod (p ^ B)) = ξ),
          ∑ y ∈ γ.support.filter (fun n : ℤ => (n : ZMod (p ^ B)) = ξ),
            γ x * conj (γ y) := by
      apply Finset.sum_congr rfl
      intro ξ hξ
      rw [show (2 * 1 : ℕ) = 2 by norm_num]
      rw [← Complex.ofReal_mul]
      rw [← padicAverage_smul]
      rw [ofReal_padicAverage]
      simp_rw [residueWeightedMoment_one]
      rw [padicAverage_const]
    _ = ∑ x ∈ γ.support, ∑ y ∈ γ.support,
          if (x : ZMod (p ^ B)) = y then γ x * conj (γ y) else 0 :=
      sum_residue_pair p B γ (fun x y => γ x * conj (γ y))
    _ = _ := by
      rw [← γ.support.sum_attach]
      apply Finset.sum_congr rfl
      intro x hx
      rw [← γ.support.sum_attach]
      rw [Finset.attach_eq_univ]

lemma spaced_degree_one_eval_injective (p B c : ℕ) [Fact p.Prime]
    (φ : Fin 1 → Polynomial ℤ) (hφ : SpacedSystem p c 1 φ)
    (hc : 0 < c) (x y : ℤ)
    (hxy : polyEvalMod (p ^ B) (φ 0) x = polyEvalMod (p ^ B) (φ 0) y) :
    (x : ZMod (p ^ B)) = y := by
  have hpoly : Polynomial.C (p ^ c : ℤ) ∣ φ 0 - Polynomial.X := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro n
    simpa [Polynomial.coeff_sub] using
      spaced_coeff_sub_monomial_dvd p c 1 φ hφ 0 n
  obtain ⟨ψ, hψ⟩ := hpoly
  have hψdiv : x - y ∣ ψ.eval x - ψ.eval y :=
    Polynomial.sub_dvd_eval_sub x y ψ
  obtain ⟨r, hr⟩ := hψdiv
  have heval : (φ 0).eval x - (φ 0).eval y =
      (x - y) * (1 + (p ^ c : ℤ) * r) := by
    have hx := congrArg (Polynomial.eval x) hψ
    have hy := congrArg (Polynomial.eval y) hψ
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C] at hx hy
    calc
      (φ 0).eval x - (φ 0).eval y =
          (x - y) + (p ^ c : ℤ) * (ψ.eval x - ψ.eval y) := by linarith [hx, hy]
      _ = (x - y) * (1 + (p ^ c : ℤ) * r) := by rw [hr]; ring
  have hzero : ((x - y : ℤ) : ZMod (p ^ B)) *
      (1 + (p ^ c : ℤ) * r : ℤ) = 0 := by
    have hlhs : (((φ 0).eval x - (φ 0).eval y : ℤ) : ZMod (p ^ B)) = 0 := by
      rw [Int.cast_sub, sub_eq_zero]
      simpa [polyEvalMod_eq_intCast_eval] using hxy
    rw [← Int.cast_mul, ← heval]
    exact hlhs
  let t : ZMod (p ^ B) := (p ^ c : ℤ) * r
  have htNil : IsNilpotent t := by
    refine ⟨B, ?_⟩
    have hBc : B ≤ c * B := by
      calc B = 1 * B := by simp
        _ ≤ c * B := Nat.mul_le_mul_right B hc
    dsimp [t]
    rw [mul_pow]
    rw [Int.cast_pow, Int.cast_natCast]
    rw [← pow_mul]
    rw [zmod_pow_eq_zero_of_le p B (c * B) hBc, zero_mul]
  have hunit : IsUnit (1 + t) := htNil.isUnit_one_add
  have hfactor : ((1 + (p ^ c : ℤ) * r : ℤ) : ZMod (p ^ B)) = 1 + t := by
    simp [t]
  rw [hfactor] at hzero
  have hsub : ((x - y : ℤ) : ZMod (p ^ B)) = 0 := by
    apply (hunit.mul_left_inj).mp
    simpa using hzero
  rw [Int.cast_sub, sub_eq_zero] at hsub
  exact hsub

lemma modularFrequency_one_one_eq_zero_iff (p B : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin 1 → Polynomial ℤ)
    (x y : Fin 1 → γ.support) :
    modularFrequency p B 1 1 γ φ x y = 0 ↔
      polyEvalMod (p ^ B) (φ 0) (x 0) = polyEvalMod (p ^ B) (φ 0) (y 0) := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simpa [modularFrequency, sub_eq_zero] using h0
  · intro h
    funext j
    fin_cases j
    simpa [modularFrequency, sub_eq_zero] using h

lemma polyEvalMod_degree_one_eq_iff_intCast (p B c : ℕ) [Fact p.Prime]
    (φ : Fin 1 → Polynomial ℤ) (hφ : SpacedSystem p c 1 φ) (hc : 0 < c)
    (x y : ℤ) :
    polyEvalMod (p ^ B) (φ 0) x = polyEvalMod (p ^ B) (φ 0) y ↔
      (x : ZMod (p ^ B)) = y := by
  constructor
  · exact spaced_degree_one_eval_injective p B c φ hφ hc x y
  · intro hxy
    unfold polyEvalMod
    rw [hxy]

lemma ofReal_U_one_one_eq_residuePairSum (p B c : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin 1 → Polynomial ℤ)
    (hφ : SpacedSystem p c 1 φ) (hc : 0 < c) :
    ((U p B 1 1 γ φ : ℝ) : ℂ) =
      (((massSq γ)⁻¹ : ℝ) : ℂ) *
        ∑ x : γ.support, ∑ y : γ.support,
          if (x.1 : ZMod (p ^ B)) = y.1 then γ x.1 * conj (γ y.1) else 0 := by
  rw [U_eq_weightedSolutionSum]
  unfold weightedSolutionSum
  simp only [pow_one]
  congr 1
  calc
    (∑ x : Fin 1 → γ.support, ∑ y : Fin 1 → γ.support,
      if modularFrequency p B 1 1 γ φ x y = 0 then
        (∏ i, γ (x i).1) * conj (∏ i, γ (y i).1)
      else 0) =
      ∑ x : Fin 1 → γ.support, ∑ y : Fin 1 → γ.support,
        if ((x 0).1 : ZMod (p ^ B)) = (y 0).1 then
          γ (x 0).1 * conj (γ (y 0).1)
        else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [if_congr ((modularFrequency_one_one_eq_zero_iff p B γ φ x y).trans
        (polyEvalMod_degree_one_eq_iff_intCast p B c φ hφ hc (x 0) (y 0))) rfl rfl]
      simp
    _ = _ := by
      apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) γ.support)
        (fun x : Fin 1 → γ.support => ∑ y : Fin 1 → γ.support,
          if ((x 0).1 : ZMod (p ^ B)) = (y 0).1 then
            γ (x 0).1 * conj (γ (y 0).1)
          else 0)
        (fun x : γ.support => ∑ y : γ.support,
          if (x.1 : ZMod (p ^ B)) = y.1 then γ x.1 * conj (γ y.1) else 0)
      intro x
      apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) γ.support)
        (fun y : Fin 1 → γ.support =>
          if ((x 0).1 : ZMod (p ^ B)) = (y 0).1 then
            γ (x 0).1 * conj (γ (y 0).1)
          else 0)
        (fun y : γ.support =>
          if ((Equiv.funUnique (Fin 1) γ.support x).1 : ZMod (p ^ B)) = y.1 then
            γ (Equiv.funUnique (Fin 1) γ.support x).1 * conj (γ y.1)
          else 0)
      intro y
      rfl

lemma U_eq_Ures_degree_one (p B c : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin 1 → Polynomial ℤ)
    (hφ : SpacedSystem p c 1 φ) (hc : 0 < c) :
    U p B 1 1 γ φ = Ures p B B 1 1 γ φ := by
  apply Complex.ofReal_injective
  rw [ofReal_U_one_one_eq_residuePairSum p B c γ φ hφ hc,
    ofReal_Ures_one_eq_residuePairSum]

lemma rawConcentrationRatio_degree_one_eq_zero (p B c : ℕ) [Fact p.Prime]
    (τ : ℝ) (datum : ConcentrationDatum p B B 1 1 τ) (hc : 0 < c)
    (hspace : c = datum.spacingDepth) :
    rawConcentrationRatio p B B 1 1 datum.coeff datum.system = 0 := by
  subst c
  have hmeans := U_eq_Ures_degree_one p B datum.spacingDepth
    datum.coeff datum.system datum.admissible.spaced hc
  unfold rawConcentrationRatio
  by_cases hB : B = 0
  · simp [hB]
  rw [if_neg (not_or_intro hB datum.restrictedMean_pos.ne')]
  rw [hmeans, div_self datum.restrictedMean_pos.ne', Real.log_one, zero_div]

lemma worstRatio_degree_one_eq_zero (p B : ℕ) [Fact p.Prime] (τ : ℝ)
    (hspacing : 0 < Nat.ceil (τ * B)) :
    worstRatio p B B 1 1 τ = 0 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  apply le_antisymm
  · apply csSup_le (worstRatioSet_nonempty p B B 1 1 τ (by norm_num) hp)
    intro r hr
    rcases hr with ⟨datum, rfl⟩
    have hc : 0 < datum.spacingDepth := hspacing.trans_le datum.spacing
    exact (rawConcentrationRatio_degree_one_eq_zero p B datum.spacingDepth τ datum hc rfl).le
  · exact worstRatio_nonneg p B B 1 1 τ (by norm_num) hp

lemma lambdaStar_one_one_eq_zero (p : ℕ) [Fact p.Prime] (τ : ℝ) (hτ : 0 < τ) :
    lambdaStar (p := p) (k := 1) 1 1 τ = 0 := by
  unfold lambdaStar
  have hevent : ∀ᶠ B : ℕ in Filter.atTop,
      worstRatio p B (Nat.ceil (B / ((1 : ℕ) : ℝ))) 1 1 τ = 0 := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun B hB => ?_⟩
    have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    have hceil : 0 < Nat.ceil (τ * B) := Nat.ceil_pos.mpr (mul_pos hτ hBpos)
    simpa using worstRatio_degree_one_eq_zero p B τ hceil
  rw [Filter.limsup_congr hevent, Filter.limsup_const]

theorem lambda_one_one (p : ℕ) [Fact p.Prime] :
    lambda (p := p) (k := 1) 1 1 = 0 := by
  unfold lambda
  have hpoint : (fun n : ℕ =>
      lambdaStar (p := p) (k := 1) 1 1 (1 / (n + 1 : ℝ))) = fun _ => 0 := by
    funext n
    exact lambdaStar_one_one_eq_zero p _ (by positivity)
  rw [hpoint, Filter.limsup_const]

private lemma reduceResidue_trans (p ν a b : ℕ) [Fact p.Prime]
    (hνa : ν ≤ a) (hab : a ≤ b) (ζ : ZMod (p ^ b)) :
    reduceResidue p ν b (hνa.trans hab) ζ =
      reduceResidue p ν a hνa (reduceResidue p a b hab ζ) := by
  unfold reduceResidue
  rw [← RingHom.comp_apply, ZMod.castHom_comp]

private lemma reduceResidue_eq_val (p ν a : ℕ) [Fact p.Prime]
    (hνa : ν ≤ a) (ξ : ZMod (p ^ a)) :
    reduceResidue p ν a hνa ξ = ((ξ.val : ℕ) : ZMod (p ^ ν)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
  simp [reduceResidue]

private lemma refinement_separated (p ν a b : ℕ) [Fact p.Prime]
    (hνa : ν ≤ a) (hab : a ≤ b)
    (ξ η : ZMod (p ^ a))
    (hξη : ((ξ.val : ℕ) : ZMod (p ^ ν)) ≠
      ((η.val : ℕ) : ZMod (p ^ ν)))
    (ζ ω : ZMod (p ^ b))
    (hζ : ζ ∈ refinementFiber p a b hab ξ)
    (hω : ω ∈ refinementFiber p a b hab η) :
    ((ζ.val : ℕ) : ZMod (p ^ ν)) ≠
      ((ω.val : ℕ) : ZMod (p ^ ν)) := by
  intro hζω
  have hζred : reduceResidue p a b hab ζ = ξ := (Finset.mem_filter.mp hζ).2
  have hωred : reduceResidue p a b hab ω = η := (Finset.mem_filter.mp hω).2
  apply hξη
  rw [← reduceResidue_eq_val p ν a hνa ξ,
    ← reduceResidue_eq_val p ν a hνa η]
  rw [← hζred, ← hωred]
  rw [← reduceResidue_trans p ν a b hνa hab,
    ← reduceResidue_trans p ν a b hνa hab]
  simpa only [reduceResidue_eq_val p ν b (hνa.trans hab)] using hζω

private lemma padicAverage_finset_sum
    (p B k : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (F : ι → (Fin k → ZMod (p ^ B)) → ℝ) :
    padicAverage p B k (fun α => ∑ i ∈ s, F i α) =
      ∑ i ∈ s, padicAverage p B k (F i) := by
  unfold padicAverage
  rw [Finset.sum_comm, Finset.sum_div]

private lemma mixed_integrand_refine
    (p B a b K k : ℕ) [Fact p.Prime] (hab : a ≤ b) (hK : 1 ≤ K)
    (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (α : Fin k → ZMod (p ^ B)) (ξ η : ZMod (p ^ a)) :
    residueMassSq p a γ ξ * residueMassSq p a γ η *
        ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ 2 *
        ‖normalizedResidueSum p B a k γ φ α η‖ ^ (2 * K - 2) ≤
      ((p : ℝ) ^ (b - a)) ^ K *
        ∑ ζ ∈ refinementFiber p a b hab ξ,
          ∑ ω ∈ refinementFiber p a b hab η,
            residueMassSq p b γ ζ * residueMassSq p b γ ω *
              ‖normalizedResidueSum p B b k γ φ α ζ‖ ^ 2 *
              ‖normalizedResidueSum p B b k γ φ α ω‖ ^ (2 * K - 2) := by
  let q : ℝ := (p : ℝ) ^ (b - a)
  let A : ZMod (p ^ b) → ℝ := fun ζ =>
    residueMassSq p b γ ζ *
      ‖normalizedResidueSum p B b k γ φ α ζ‖ ^ 2
  let D : ZMod (p ^ b) → ℝ := fun ω =>
    residueMassSq p b γ ω *
      ‖normalizedResidueSum p B b k γ φ α ω‖ ^ (2 * (K - 1))
  have hξ : residueMassSq p a γ ξ *
        ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ 2 ≤
      q * ∑ ζ ∈ refinementFiber p a b hab ξ, A ζ := by
    simpa [q, A] using
      normalizedResidueSum_refine p B a b 1 k hab γ φ α ξ
  have hη : residueMassSq p a γ η *
        ‖normalizedResidueSum p B a k γ φ α η‖ ^ (2 * (K - 1)) ≤
      q ^ (K - 1) * ∑ ω ∈ refinementFiber p a b hab η, D ω := by
    simpa [q, D] using
      normalizedResidueSum_refine p B a b (K - 1) k hab γ φ α η
  have hright : 0 ≤ residueMassSq p a γ η *
      ‖normalizedResidueSum p B a k γ φ α η‖ ^ (2 * (K - 1)) :=
    mul_nonneg (residueMassSq_nonneg p a γ η)
      (pow_nonneg (norm_nonneg _) _)
  have hqsum : 0 ≤ q * ∑ ζ ∈ refinementFiber p a b hab ξ, A ζ := by
    apply mul_nonneg (pow_nonneg (Nat.cast_nonneg p) _)
    exact Finset.sum_nonneg fun ζ _ =>
      mul_nonneg (residueMassSq_nonneg p b γ ζ) (sq_nonneg _)
  have hmul := mul_le_mul hξ hη hright hqsum
  have hqpow : q ^ K = q * q ^ (K - 1) := by
    calc
      q ^ K = q ^ (1 + (K - 1)) := by congr 1; omega
      _ = q * q ^ (K - 1) := by rw [pow_add, pow_one]
  rw [show 2 * K - 2 = 2 * (K - 1) by omega]
  change _ ≤ q ^ K * _
  calc
    _ = (residueMassSq p a γ ξ *
          ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ 2) *
        (residueMassSq p a γ η *
          ‖normalizedResidueSum p B a k γ φ α η‖ ^
            (2 * (K - 1))) := by ring
    _ ≤ (q * ∑ ζ ∈ refinementFiber p a b hab ξ, A ζ) *
        (q ^ (K - 1) * ∑ ω ∈ refinementFiber p a b hab η, D ω) := hmul
    _ = q ^ K * ∑ ζ ∈ refinementFiber p a b hab ξ,
        ∑ ω ∈ refinementFiber p a b hab η, A ζ * D ω := by
      rw [hqpow]
      calc
        _ = q * q ^ (K - 1) *
            ((∑ ζ ∈ refinementFiber p a b hab ξ, A ζ) *
              ∑ ω ∈ refinementFiber p a b hab η, D ω) := by ring
        _ = _ := by rw [Finset.sum_mul_sum]
    _ = q ^ K *
        ∑ ζ ∈ refinementFiber p a b hab ξ,
          ∑ ω ∈ refinementFiber p a b hab η,
            residueMassSq p b γ ζ * residueMassSq p b γ ω *
              ‖normalizedResidueSum p B b k γ φ α ζ‖ ^ 2 *
              ‖normalizedResidueSum p B b k γ φ α ω‖ ^
                (2 * (K - 1)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro ζ hζ
      apply Finset.sum_congr rfl
      intro ω hω
      dsimp [A, D]
      ring

private lemma mixed_average_refine
    (p B a b K k : ℕ) [Fact p.Prime] (hab : a ≤ b) (hK : 1 ≤ K)
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ξ η : ZMod (p ^ a)) :
    residueMassSq p a γ ξ * residueMassSq p a γ η *
        padicAverage p B k (fun α =>
          ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ 2 *
          ‖normalizedResidueSum p B a k γ φ α η‖ ^ (2 * K - 2)) ≤
      ((p : ℝ) ^ (b - a)) ^ K *
        ∑ ζ ∈ refinementFiber p a b hab ξ,
          ∑ ω ∈ refinementFiber p a b hab η,
            residueMassSq p b γ ζ * residueMassSq p b γ ω *
              padicAverage p B k (fun α =>
                ‖normalizedResidueSum p B b k γ φ α ζ‖ ^ 2 *
                ‖normalizedResidueSum p B b k γ φ α ω‖ ^
                  (2 * K - 2)) := by
  calc
    _ = padicAverage p B k (fun α =>
        residueMassSq p a γ ξ * residueMassSq p a γ η *
          (‖normalizedResidueSum p B a k γ φ α ξ‖ ^ 2 *
           ‖normalizedResidueSum p B a k γ φ α η‖ ^
            (2 * K - 2))) := by
      rw [padicAverage_smul]
    _ ≤ padicAverage p B k (fun α =>
        ((p : ℝ) ^ (b - a)) ^ K *
          ∑ ζ ∈ refinementFiber p a b hab ξ,
            ∑ ω ∈ refinementFiber p a b hab η,
              residueMassSq p b γ ζ * residueMassSq p b γ ω *
                ‖normalizedResidueSum p B b k γ φ α ζ‖ ^ 2 *
                ‖normalizedResidueSum p B b k γ φ α ω‖ ^
                  (2 * K - 2)) := by
      apply padicAverage_mono
      intro α
      simpa only [mul_assoc] using
        mixed_integrand_refine p B a b K k hab hK γ φ α ξ η
    _ = _ := by
      rw [padicAverage_smul]
      congr 1
      rw [padicAverage_finset_sum]
      apply Finset.sum_congr rfl
      intro ζ hζ
      rw [padicAverage_finset_sum]
      apply Finset.sum_congr rfl
      intro ω hω
      rw [show (fun α =>
          residueMassSq p b γ ζ * residueMassSq p b γ ω *
            ‖normalizedResidueSum p B b k γ φ α ζ‖ ^ 2 *
            ‖normalizedResidueSum p B b k γ φ α ω‖ ^ (2 * K - 2)) =
          (fun α =>
            (residueMassSq p b γ ζ * residueMassSq p b γ ω) *
              (‖normalizedResidueSum p B b k γ φ α ζ‖ ^ 2 *
                ‖normalizedResidueSum p B b k γ φ α ω‖ ^
                  (2 * K - 2))) by
        funext α
        ring]
      rw [padicAverage_smul]

lemma mixedK_refine_same
    (p B a b c ν K k : ℕ) [Fact p.Prime]
    (hνa : ν ≤ a) (hab : a ≤ b) (hK : 1 ≤ K)
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) :
    mixedK p B a a c ν 1 K k γ φ ≤
      ((p : ℝ) ^ (b - a)) ^ K * mixedK p B b b c ν 1 K k γ φ := by
  by_cases hM : massSq γ = 0
  · simp [mixedK, hM]
  rw [mixedK, if_neg hM, mixedK, if_neg hM]
  let F : ZMod (p ^ b) → ZMod (p ^ b) → ℝ := fun ζ ω =>
    if ((ζ.val : ℕ) : ZMod (p ^ ν)) = ((ω.val : ℕ) : ZMod (p ^ ν)) then 0
    else residueMassSq p b γ ζ * residueMassSq p b γ ω *
      padicAverage p B k (fun α =>
        ‖normalizedResidueSum p B b k γ φ α ζ‖ ^ 2 *
        ‖normalizedResidueSum p B b k γ φ α ω‖ ^ (2 * K - 2))
  have hF : ∀ ζ ω, 0 ≤ F ζ ω := by
    intro ζ ω
    dsimp [F]
    split
    · exact le_rfl
    · apply mul_nonneg
        (mul_nonneg (residueMassSq_nonneg p b γ ζ)
          (residueMassSq_nonneg p b γ ω))
      exact padicAverage_nonneg p B k _ fun α =>
        mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _)
  have hpair : ∀ ξ η : ZMod (p ^ a),
      (if ((ξ.val : ℕ) : ZMod (p ^ ν)) = ((η.val : ℕ) : ZMod (p ^ ν))
        then 0
        else residueMassSq p a γ ξ * residueMassSq p a γ η *
          padicAverage p B k (fun α =>
            ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ 2 *
            ‖normalizedResidueSum p B a k γ φ α η‖ ^ (2 * K - 2))) ≤
        ((p : ℝ) ^ (b - a)) ^ K *
          ∑ ζ ∈ refinementFiber p a b hab ξ,
            ∑ ω ∈ refinementFiber p a b hab η, F ζ ω := by
    intro ξ η
    by_cases hξη : ((ξ.val : ℕ) : ZMod (p ^ ν)) =
        ((η.val : ℕ) : ZMod (p ^ ν))
    · rw [if_pos hξη]
      apply mul_nonneg (pow_nonneg (pow_nonneg (Nat.cast_nonneg p) _) _)
      exact Finset.sum_nonneg fun ζ _ =>
        Finset.sum_nonneg fun ω _ => hF ζ ω
    · rw [if_neg hξη]
      calc
        _ ≤ ((p : ℝ) ^ (b - a)) ^ K *
            ∑ ζ ∈ refinementFiber p a b hab ξ,
              ∑ ω ∈ refinementFiber p a b hab η,
                residueMassSq p b γ ζ * residueMassSq p b γ ω *
                  padicAverage p B k (fun α =>
                    ‖normalizedResidueSum p B b k γ φ α ζ‖ ^ 2 *
                    ‖normalizedResidueSum p B b k γ φ α ω‖ ^
                      (2 * K - 2)) :=
          mixed_average_refine p B a b K k hab hK γ φ ξ η
        _ = _ := by
          congr 1
          apply Finset.sum_congr rfl
          intro ζ hζ
          apply Finset.sum_congr rfl
          intro ω hω
          rw [show F ζ ω = residueMassSq p b γ ζ * residueMassSq p b γ ω *
              padicAverage p B k (fun α =>
                ‖normalizedResidueSum p B b k γ φ α ζ‖ ^ 2 *
                ‖normalizedResidueSum p B b k γ φ α ω‖ ^
                  (2 * K - 2)) by
            simp only [F, if_neg
              (refinement_separated p ν a b hνa hab ξ η hξη ζ ω hζ hω)]]
  have hsum :
      (∑ ξ : ZMod (p ^ a), ∑ η : ZMod (p ^ a),
        if ((ξ.val : ℕ) : ZMod (p ^ ν)) = ((η.val : ℕ) : ZMod (p ^ ν))
        then 0
        else residueMassSq p a γ ξ * residueMassSq p a γ η *
          padicAverage p B k (fun α =>
            ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ 2 *
            ‖normalizedResidueSum p B a k γ φ α η‖ ^ (2 * K - 2))) ≤
      ((p : ℝ) ^ (b - a)) ^ K *
        ∑ ζ : ZMod (p ^ b), ∑ ω : ZMod (p ^ b), F ζ ω := by
    calc
      _ ≤ ∑ ξ : ZMod (p ^ a), ∑ η : ZMod (p ^ a),
          ((p : ℝ) ^ (b - a)) ^ K *
            ∑ ζ ∈ refinementFiber p a b hab ξ,
              ∑ ω ∈ refinementFiber p a b hab η, F ζ ω := by
        apply Finset.sum_le_sum
        intro ξ hξ
        apply Finset.sum_le_sum
        intro η hη
        exact hpair ξ η
      _ = ((p : ℝ) ^ (b - a)) ^ K *
          ∑ ξ : ZMod (p ^ a), ∑ η : ZMod (p ^ a),
            ∑ ζ ∈ refinementFiber p a b hab ξ,
              ∑ ω ∈ refinementFiber p a b hab η, F ζ ω := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ξ hξ
        rw [Finset.mul_sum]
      _ = ((p : ℝ) ^ (b - a)) ^ K *
          ∑ ξ : ZMod (p ^ a),
            ∑ ζ ∈ refinementFiber p a b hab ξ,
              ∑ η : ZMod (p ^ a),
                ∑ ω ∈ refinementFiber p a b hab η, F ζ ω := by
        congr 1
        apply Finset.sum_congr rfl
        intro ξ hξ
        rw [Finset.sum_comm]
      _ = ((p : ℝ) ^ (b - a)) ^ K *
          ∑ ξ : ZMod (p ^ a),
            ∑ ζ ∈ refinementFiber p a b hab ξ,
              ∑ ω : ZMod (p ^ b), F ζ ω := by
        congr 1
        apply Finset.sum_congr rfl
        intro ξ hξ
        apply Finset.sum_congr rfl
        intro ζ hζ
        exact sum_refinementFibers p a b hab (F ζ)
      _ = ((p : ℝ) ^ (b - a)) ^ K *
          ∑ ζ : ZMod (p ^ b), ∑ ω : ZMod (p ^ b), F ζ ω := by
        congr 1
        exact sum_refinementFibers p a b hab
          (fun ζ => ∑ ω : ZMod (p ^ b), F ζ ω)
  calc
    (massSq γ)⁻¹ ^ 2 * _ ≤
        (massSq γ)⁻¹ ^ 2 *
          (((p : ℝ) ^ (b - a)) ^ K *
            ∑ ζ : ZMod (p ^ b), ∑ ω : ZMod (p ^ b), F ζ ω) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = ((p : ℝ) ^ (b - a)) ^ K *
        ((massSq γ)⁻¹ ^ 2 *
          ∑ ζ : ZMod (p ^ b), ∑ ω : ZMod (p ^ b),
            if ((ζ.val : ℕ) : ZMod (p ^ ν)) =
              ((ω.val : ℕ) : ZMod (p ^ ν)) then 0
            else residueMassSq p b γ ζ * residueMassSq p b γ ω *
              padicAverage p B k (fun α =>
                ‖normalizedResidueSum p B b k γ φ α ζ‖ ^ 2 *
                ‖normalizedResidueSum p B b k γ φ α ω‖ ^
                  (2 * K - 2))) := by
      dsimp [F]
      ring


private lemma middle_pow_le_half (x y : ℝ) (K : ℕ) (hK : 2 ≤ K) :
    (x * y) ^ K ≤
      (x ^ 2 * y ^ (2 * K - 2) + y ^ 2 * x ^ (2 * K - 2)) / 2 := by
  let A := x * y ^ (K - 1)
  let D := y * x ^ (K - 1)
  have hpow (z : ℝ) : z * z ^ (K - 1) = z ^ K := by
    rw [← pow_succ']
    congr 1
    omega
  have hAB : A * D = (x * y) ^ K := by
    dsimp [A, D]
    rw [mul_pow]
    calc
      x * y ^ (K - 1) * (y * x ^ (K - 1)) =
          (x * x ^ (K - 1)) * (y * y ^ (K - 1)) := by ring
      _ = x ^ K * y ^ K := by rw [hpow, hpow]
  have hA : A ^ 2 = x ^ 2 * y ^ (2 * K - 2) := by
    dsimp [A]
    rw [mul_pow, ← pow_mul]
    congr 2
    omega
  have hD : D ^ 2 = y ^ 2 * x ^ (2 * K - 2) := by
    dsimp [D]
    rw [mul_pow, ← pow_mul]
    congr 2
    omega
  rw [← hAB, ← hA, ← hD]
  nlinarith [sq_nonneg (A - D)]

private lemma offDiagonal_sum_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    (hw_sum : ∑ i, w i = 1) (K : ℕ) (hK : 2 ≤ K) :
    (∑ q : ι × ι, if q.1 = q.2 then 0
      else Real.sqrt (w q.1) * Real.sqrt (w q.2) * z q.1 * z q.2) ^ K ≤
      (Fintype.card ι : ℝ) ^ K *
        ∑ q : ι × ι, if q.1 = q.2 then 0
          else w q.1 * w q.2 * z q.1 ^ 2 * z q.2 ^ (2 * K - 2) := by
  let off : ι × ι → ℝ := fun q => if q.1 = q.2 then 0
    else Real.sqrt (w q.1) * Real.sqrt (w q.2) * z q.1 * z q.2
  let weight : ι × ι → ℝ := fun q => w q.1 * w q.2
  let pairSq : ι × ι → ℝ := fun q => if q.1 = q.2 then 0
    else (z q.1 * z q.2) ^ 2
  let target : ι × ι → ℝ := fun q => if q.1 = q.2 then 0
    else w q.1 * w q.2 * z q.1 ^ 2 * z q.2 ^ (2 * K - 2)
  change (∑ q, off q) ^ K ≤ (Fintype.card ι : ℝ) ^ K * ∑ q, target q
  have hoff_nonneg : ∀ q, 0 ≤ off q := by
    intro q
    dsimp [off]
    split
    · exact le_rfl
    · exact mul_nonneg
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hz q.1))
        (hz q.2)
  have hweight_nonneg : ∀ q, 0 ≤ weight q := fun q => mul_nonneg (hw q.1) (hw q.2)
  have hpairSq_nonneg : ∀ q, 0 ≤ pairSq q := by
    intro q
    dsimp [pairSq]
    split
    · exact le_rfl
    · positivity
  have hweight_sum : ∑ q, weight q = 1 := by
    rw [Fintype.sum_prod_type]
    dsimp [weight]
    rw [← Finset.sum_mul_sum]
    simp [hw_sum]
  have hoff_sq : ∀ q, off q ^ 2 = weight q * pairSq q := by
    intro q
    dsimp [off, weight, pairSq]
    split
    · simp
    · rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hw q.1),
        Real.sq_sqrt (hw q.2)]
      ring
  have hcauchy : (∑ q, off q) ^ 2 ≤
      (Fintype.card ι : ℝ) ^ 2 * ∑ q, weight q * pairSq q := by
    calc
      (∑ q, off q) ^ 2 ≤ (Fintype.card (ι × ι) : ℝ) * ∑ q, off q ^ 2 := by
        simpa using (sq_sum_le_card_mul_sum_sq
          (s := Finset.univ) (f := off))
      _ = (Fintype.card ι : ℝ) ^ 2 * ∑ q, weight q * pairSq q := by
        rw [Fintype.card_prod]
        push_cast
        simp_rw [hoff_sq]
        ring
  let exponent : ℝ := K / 2
  have hexponent : 1 ≤ exponent := by
    dsimp [exponent]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast hK
  have hjensen : (∑ q, weight q * pairSq q) ^ exponent ≤
      ∑ q, weight q * pairSq q ^ exponent :=
    Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ weight pairSq
      (fun q _ => hweight_nonneg q) (by simpa using hweight_sum)
      (fun q _ => hpairSq_nonneg q) hexponent
  have hpair_rpow : ∀ q, pairSq q ^ exponent =
      if q.1 = q.2 then 0 else (z q.1 * z q.2) ^ K := by
    intro q
    dsimp [pairSq, exponent]
    split
    · rw [Real.zero_rpow (show (K / 2 : ℝ) ≠ 0 by positivity)]
    · have hprod : 0 ≤ z q.1 * z q.2 := mul_nonneg (hz q.1) (hz q.2)
      rw [← Real.rpow_two]
      rw [← Real.rpow_mul hprod]
      rw [show (2 : ℝ) * (K / 2 : ℝ) = K by ring]
      exact Real.rpow_natCast _ _
  have hmiddle : ∑ q, weight q * pairSq q ^ exponent ≤ ∑ q, target q := by
    calc
      ∑ q, weight q * pairSq q ^ exponent =
          ∑ q, if q.1 = q.2 then 0
            else weight q * (z q.1 * z q.2) ^ K := by
          apply Finset.sum_congr rfl
          intro q _
          rw [hpair_rpow]
          by_cases hq : q.1 = q.2
          · simp [hq]
          · simp [hq]
      _ ≤ ∑ q, if q.1 = q.2 then 0 else weight q *
          ((z q.1 ^ 2 * z q.2 ^ (2 * K - 2) +
            z q.2 ^ 2 * z q.1 ^ (2 * K - 2)) / 2) := by
          apply Finset.sum_le_sum
          intro q _
          split
          · exact le_rfl
          · exact mul_le_mul_of_nonneg_left
              (middle_pow_le_half (z q.1) (z q.2) K hK)
              (hweight_nonneg q)
      _ = ∑ q, target q := by
          have hswap :
              (∑ q : ι × ι, if q.1 = q.2 then 0 else
                weight q * (z q.2 ^ 2 * z q.1 ^ (2 * K - 2))) =
              ∑ q : ι × ι, target q := by
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            dsimp [weight, target]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            by_cases hij : i = j
            · simp [hij]
            · simp only [if_neg hij, if_neg (Ne.symm hij)]
              ring
          calc
            (∑ q : ι × ι, if q.1 = q.2 then 0 else weight q *
                ((z q.1 ^ 2 * z q.2 ^ (2 * K - 2) +
                  z q.2 ^ 2 * z q.1 ^ (2 * K - 2)) / 2)) =
              ∑ q : ι × ι, (target q +
                (if q.1 = q.2 then 0 else
                  weight q * (z q.2 ^ 2 * z q.1 ^ (2 * K - 2)))) / 2 := by
                apply Finset.sum_congr rfl
                intro q _
                by_cases hq : q.1 = q.2
                · simp [target, hq]
                · simp only [target, if_neg hq]
                  ring
            _ = ((∑ q : ι × ι, target q) +
                ∑ q : ι × ι, if q.1 = q.2 then 0 else
                  weight q * (z q.2 ^ 2 * z q.1 ^ (2 * K - 2))) / 2 := by
              rw [← Finset.sum_div, Finset.sum_add_distrib]
            _ = ∑ q, target q := by
              rw [hswap]
              ring
  have hmean : (∑ q, weight q * pairSq q) ^ exponent ≤ ∑ q, target q :=
    hjensen.trans hmiddle
  have hleft_nonneg : 0 ≤ ∑ q, off q := Finset.sum_nonneg fun q _ => hoff_nonneg q
  have hmean_nonneg : 0 ≤ ∑ q, weight q * pairSq q :=
    Finset.sum_nonneg fun q _ => mul_nonneg (hweight_nonneg q) (hpairSq_nonneg q)
  have hcard_nonneg : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  have hcardpow : ((Fintype.card ι : ℝ) ^ 2) ^ exponent =
      (Fintype.card ι : ℝ) ^ K := by
    rw [← Real.rpow_two]
    rw [← Real.rpow_mul hcard_nonneg]
    rw [show (2 : ℝ) * exponent = K by dsimp [exponent]; ring]
    exact Real.rpow_natCast _ _
  calc
    (∑ q, off q) ^ K = ((∑ q, off q) ^ 2) ^ exponent := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_two]
      rw [← Real.rpow_mul hleft_nonneg]
      congr 1
      dsimp [exponent]
      ring
    _ ≤ ((Fintype.card ι : ℝ) ^ 2 * ∑ q, weight q * pairSq q) ^ exponent :=
      Real.rpow_le_rpow (sq_nonneg _) hcauchy (by positivity)
    _ = (Fintype.card ι : ℝ) ^ K *
        (∑ q, weight q * pairSq q) ^ exponent := by
      rw [Real.mul_rpow (sq_nonneg _) hmean_nonneg]
      rw [hcardpow]
    _ ≤ (Fintype.card ι : ℝ) ^ K * ∑ q, target q :=
      mul_le_mul_of_nonneg_left hmean (by positivity)

private lemma norm_sqrtWeighted_sum_pow_le_diagonal_offDiagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (z : ι → ℂ) (hw : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (K : ℕ) (hK : 2 ≤ K) :
    ‖∑ i, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ ^ (2 * K) ≤
      2 ^ (K - 1) *
        ((∑ i, w i * ‖z i‖ ^ (2 * K)) +
          (Fintype.card ι : ℝ) ^ K *
            ∑ q : ι × ι, if q.1 = q.2 then 0 else
              w q.1 * w q.2 * ‖z q.1‖ ^ 2 * ‖z q.2‖ ^ (2 * K - 2)) := by
  let term : ι → ℝ := fun i => Real.sqrt (w i) * ‖z i‖
  let diagonal : ℝ := ∑ i, w i * ‖z i‖ ^ 2
  let offDiagonal : ℝ := ∑ q : ι × ι, if q.1 = q.2 then 0 else
    Real.sqrt (w q.1) * Real.sqrt (w q.2) * ‖z q.1‖ * ‖z q.2‖
  have hterm_nonneg : ∀ i, 0 ≤ term i := fun i =>
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hnorm : ‖∑ i, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ ≤ ∑ i, term i := by
    refine (norm_sum_le Finset.univ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    simp [term, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsum_sq : (∑ i, term i) ^ 2 = diagonal + offDiagonal := by
    calc
      (∑ i, term i) ^ 2 = (∑ i, term i) * ∑ j, term j := by rw [pow_two]
      _ = ∑ i, ∑ j, term i * term j := by
        rw [← Finset.sum_mul_sum]
      _ = ∑ i, ∑ j, ((if i = j then term i ^ 2 else 0) +
          if i = j then 0 else term i * term j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i = j
        · subst j
          simp [pow_two]
        · simp [hij]
      _ = diagonal + offDiagonal := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · calc
            (∑ i, ∑ j, if i = j then term i ^ 2 else 0) =
                ∑ i, term i ^ 2 := by
              apply Finset.sum_congr rfl
              intro i _
              simp
            _ = diagonal := by
              dsimp [term, diagonal]
              apply Finset.sum_congr rfl
              intro i _
              rw [mul_pow, Real.sq_sqrt (hw i)]
        · dsimp [offDiagonal]
          rw [Fintype.sum_prod_type]
          dsimp [term]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          by_cases hij : i = j
          · simp [hij]
          · simp only [if_neg hij]
            ring
  have hnorm_sq : ‖∑ i, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ ^ 2 ≤
      diagonal + offDiagonal := by
    calc
      _ ≤ (∑ i, term i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = _ := hsum_sq
  have hdiagonal_nonneg : 0 ≤ diagonal := by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hoffDiagonal_nonneg : 0 ≤ offDiagonal := by
    dsimp [offDiagonal]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      dsimp [offDiagonal]
      split
      · exact le_rfl
      · positivity
  have hdiagonal_pow : diagonal ^ K ≤ ∑ i, w i * ‖z i‖ ^ (2 * K) := by
    have hjensen := Real.pow_arith_mean_le_arith_mean_pow Finset.univ w
      (fun i => ‖z i‖ ^ 2) (fun i _ => hw i) (by simpa using hw_sum)
      (fun i _ => sq_nonneg _) K
    dsimp [diagonal]
    calc
      _ ≤ ∑ i, w i * (‖z i‖ ^ 2) ^ K := hjensen
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_mul]
  have hoffDiagonal_pow : offDiagonal ^ K ≤ (Fintype.card ι : ℝ) ^ K *
      ∑ q : ι × ι, if q.1 = q.2 then 0 else
        w q.1 * w q.2 * ‖z q.1‖ ^ 2 * ‖z q.2‖ ^ (2 * K - 2) := by
    dsimp [offDiagonal]
    exact offDiagonal_sum_pow_le w (fun i => ‖z i‖) hw (fun i => norm_nonneg _)
      hw_sum K hK
  calc
    ‖∑ i, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ ^ (2 * K) =
        (‖∑ i, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ ^ 2) ^ K := by
      rw [pow_mul]
    _ ≤ (diagonal + offDiagonal) ^ K :=
      pow_le_pow_left₀ (sq_nonneg _) hnorm_sq K
    _ ≤ 2 ^ (K - 1) * (diagonal ^ K + offDiagonal ^ K) :=
      add_pow_le hdiagonal_nonneg hoffDiagonal_nonneg K
    _ ≤ 2 ^ (K - 1) *
        ((∑ i, w i * ‖z i‖ ^ (2 * K)) +
          (Fintype.card ι : ℝ) ^ K *
            ∑ q : ι × ι, if q.1 = q.2 then 0 else
              w q.1 * w q.2 * ‖z q.1‖ ^ 2 * ‖z q.2‖ ^ (2 * K - 2)) := by
      apply mul_le_mul_of_nonneg_left (add_le_add hdiagonal_pow hoffDiagonal_pow)
      positivity


private lemma initial_moment_decomposition
    (p B c ν K k : ℕ) [Fact p.Prime] (hK : 2 ≤ K)
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) :
    U p B K k γ φ ≤ 2 ^ (K - 1) *
      (Ures p B ν K k γ φ +
        (p : ℝ) ^ (K * ν) * mixedK p B ν ν c ν 1 K k γ φ) := by
  by_cases hM : massSq γ = 0
  · simp [U, Ures, mixedK, normalizedResidueSum, residueMassSq_zero, hM,
      padicAverage, show 2 * K ≠ 0 by omega]
  have hMpos : 0 < massSq γ := lt_of_le_of_ne (massSq_nonneg γ) (Ne.symm hM)
  let diagonal : (Fin k → ZMod (p ^ B)) → ℝ := fun α =>
    ∑ ξ : ZMod (p ^ ν), residueWeight p ν γ ξ *
      ‖normalizedResidueSum p B ν k γ φ α ξ‖ ^ (2 * K)
  let offDiagonal : (Fin k → ZMod (p ^ B)) → ℝ := fun α =>
    ∑ q : ZMod (p ^ ν) × ZMod (p ^ ν), if q.1 = q.2 then 0 else
      residueWeight p ν γ q.1 * residueWeight p ν γ q.2 *
        ‖normalizedResidueSum p B ν k γ φ α q.1‖ ^ 2 *
        ‖normalizedResidueSum p B ν k γ φ α q.2‖ ^ (2 * K - 2)
  have hpointwise : ∀ α, ‖normalizedResidueSum p B 0 k γ φ α 0‖ ^ (2 * K) ≤
      2 ^ (K - 1) * (diagonal α +
        (Fintype.card (ZMod (p ^ ν)) : ℝ) ^ K * offDiagonal α) := by
    intro α
    rw [normalizedResidueSum_zero_eq_sum p B ν k γ φ α hMpos]
    exact norm_sqrtWeighted_sum_pow_le_diagonal_offDiagonal
      (fun ξ : ZMod (p ^ ν) => residueWeight p ν γ ξ)
      (fun ξ => normalizedResidueSum p B ν k γ φ α ξ)
      (fun ξ => residueWeight_nonneg p ν γ ξ)
      (sum_residueWeight p ν γ hM) K hK
  have hdiagonal : padicAverage p B k diagonal = Ures p B ν K k γ φ := by
    rw [Ures, if_neg hM]
    dsimp [diagonal]
    rw [padicAverage_sum]
    simp_rw [padicAverage_smul]
    unfold residueWeight
    simp_rw [div_eq_mul_inv]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ξ _
    ring
  have hoffDiagonal : padicAverage p B k offDiagonal =
      mixedK p B ν ν c ν 1 K k γ φ := by
    rw [mixedK, if_neg hM]
    dsimp [offDiagonal]
    simp_rw [Fintype.sum_prod_type]
    rw [padicAverage_sum]
    simp_rw [padicAverage_sum]
    simp only [triangular, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.one_mul]
    unfold residueWeight
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ξ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro η _
    by_cases hξη : ξ = η
    · subst η
      simp [padicAverage]
    · simp only [hξη, if_false]
      have hcast : ¬(((ξ.val : ℕ) : ZMod (p ^ ν)) =
          ((η.val : ℕ) : ZMod (p ^ ν))) := by
        simpa using hξη
      rw [if_neg hcast]
      rw [show (fun α =>
          residueMassSq p ν γ ξ / massSq γ *
              (residueMassSq p ν γ η / massSq γ) *
                ‖normalizedResidueSum p B ν k γ φ α ξ‖ ^ 2 *
                ‖normalizedResidueSum p B ν k γ φ α η‖ ^ (2 * K - 2)) =
          (fun α => ((massSq γ)⁻¹ ^ 2 *
              (residueMassSq p ν γ ξ * residueMassSq p ν γ η)) *
                (‖normalizedResidueSum p B ν k γ φ α ξ‖ ^ 2 *
                ‖normalizedResidueSum p B ν k γ φ α η‖ ^ (2 * K - 2))) by
            funext α
            ring]
      rw [padicAverage_smul]
      ring
  unfold U
  calc
    padicAverage p B k (fun α =>
        ‖normalizedResidueSum p B 0 k γ φ α 0‖ ^ (2 * K)) ≤
      padicAverage p B k (fun α => 2 ^ (K - 1) *
        (diagonal α + (Fintype.card (ZMod (p ^ ν)) : ℝ) ^ K *
          offDiagonal α)) :=
      padicAverage_mono p B k _ _ hpointwise
    _ = 2 ^ (K - 1) * (padicAverage p B k diagonal +
        (Fintype.card (ZMod (p ^ ν)) : ℝ) ^ K *
          padicAverage p B k offDiagonal) := by
      rw [padicAverage_smul, padicAverage_add, padicAverage_smul]
    _ = 2 ^ (K - 1) *
        (Ures p B ν K k γ φ +
          (p : ℝ) ^ (K * ν) * mixedK p B ν ν c ν 1 K k γ φ) := by
      rw [hdiagonal, hoffDiagonal]
      congr 2
      simp [ZMod.card, ← pow_mul, Nat.mul_comm]

theorem exists_iteration_hierarchy (p k K : ℕ) [Fact p.Prime]
    (Λ : ℝ) (hk : 2 ≤ k) (hkp : k < p)
    (hK : K = Submission.VMVT.criticalIndex k)
    (hΛ : lambda (p := p) (k := k) K k = Λ) (hΛpos : 0 < Λ) :
    ∃ (ε τ δ μ : ℝ) (N : ℕ),
      IterationHierarchy p k K N Λ ε τ δ μ := by
  have hkpos : 0 < k := by omega
  have hΛK : Λ ≤ K := by
    rw [← hΛ]
    exact lambda_le K k hkpos hkp
  let N := Nat.ceil (16 * (K : ℝ) * k / Λ)
  let P : ℝ := (k : ℝ) ^ (2 * N + 2)
  have hP : 0 < P := by positivity
  let μBound : ℝ := min 1 (1 / (4 * P))
  have hμBound : 0 < μBound := lt_min (by norm_num) (by positivity)
  let μ := μBound / 2
  have hμpos : 0 < μ := by positivity
  have hμone : μ < 1 := by
    have := min_le_left 1 (1 / (4 * P))
    dsimp [μ, μBound]
    linarith
  have hterminal : 4 * P * μ < 1 := by
    have hcap := min_le_right 1 (1 / (4 * P))
    have hμcap : μ < 1 / (4 * P) := by
      dsimp [μ, μBound]
      linarith
    calc
      4 * P * μ < 4 * P * (1 / (4 * P)) :=
        mul_lt_mul_of_pos_left hμcap (by positivity)
      _ = 1 := by field_simp
  let δBound : ℝ := min μ (min (1 / 2) (1 / (k : ℝ) ^ 2))
  have hδBound : 0 < δBound := lt_min hμpos
    (lt_min (by norm_num) (by positivity))
  let δ := δBound / 2
  have hδpos : 0 < δ := by positivity
  have hδμ : δ < μ := by
    have := min_le_left μ (min (1 / 2) (1 / (k : ℝ) ^ 2))
    dsimp [δ, δBound]
    linarith
  have hδhalf : δ < 1 / 2 := by
    have houter := min_le_right μ (min (1 / 2) (1 / (k : ℝ) ^ 2))
    have hinner := min_le_left (1 / 2 : ℝ) (1 / (k : ℝ) ^ 2)
    dsimp [δ, δBound]
    linarith
  have hδsmall : (k : ℝ) ^ 2 * δ < 1 := by
    have houter := min_le_right μ (min (1 / 2) (1 / (k : ℝ) ^ 2))
    have hinner := min_le_right (1 / 2 : ℝ) (1 / (k : ℝ) ^ 2)
    have hδinv : δ < 1 / (k : ℝ) ^ 2 := by
      dsimp [δ, δBound]
      linarith
    calc
      (k : ℝ) ^ 2 * δ < (k : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) :=
        mul_lt_mul_of_pos_left hδinv (by positivity)
      _ = 1 := by field_simp
  let spacingBound : ℝ := δ * (1 - δ) * μ / (2 * k)
  have hspacingBound : 0 < spacingBound := by
    dsimp [spacingBound]
    have : 0 < 1 - δ := by linarith
    positivity
  let εBound : ℝ := min (Λ / 2)
    (min (δ ^ 2 * μ * Λ / (8 * k))
      (δ * μ * Λ ^ 2 / (16 * (k : ℝ) ^ 3)))
  have hεBound : 0 < εBound := lt_min (by positivity)
    (lt_min (by positivity) (by positivity))
  obtain ⟨n, hτpos, hτbound, hlower⟩ :=
    exists_small_tau_lambdaStar_gt_lambda_sub K k
      (min δ spacingBound) (εBound / 4) hkpos hkp
      (lt_min hδpos hspacingBound) (by positivity)
  let τ : ℝ := 1 / (n + 1 : ℝ)
  let ε := εBound / 2
  have hεpos : 0 < ε := by positivity
  have h2εΛ : 2 * ε < Λ := by
    have hcap := min_le_left (Λ / 2)
      (min (δ ^ 2 * μ * Λ / (8 * k))
        (δ * μ * Λ ^ 2 / (16 * (k : ℝ) ^ 3)))
    dsimp [ε, εBound]
    linarith
  have hτδ : τ < δ := hτbound.trans_le (min_le_left _ _)
  have hspacing : 2 * (k : ℝ) * τ < δ * (1 - δ) * μ := by
    have hτspace : τ < spacingBound :=
      hτbound.trans_le (min_le_right _ _)
    dsimp [spacingBound] at hτspace
    have hkreal : (0 : ℝ) < k := by exact_mod_cast hkpos
    calc
      2 * (k : ℝ) * τ < 2 * (k : ℝ) *
          (δ * (1 - δ) * μ / (2 * k)) :=
        mul_lt_mul_of_pos_left hτspace (by positivity)
      _ = δ * (1 - δ) * μ := by field_simp
  have hextraction : 8 * (k : ℝ) * ε < δ ^ 2 * μ * Λ := by
    have houter := min_le_right (Λ / 2)
      (min (δ ^ 2 * μ * Λ / (8 * k))
        (δ * μ * Λ ^ 2 / (16 * (k : ℝ) ^ 3)))
    have hinner := min_le_left (δ ^ 2 * μ * Λ / (8 * k))
      (δ * μ * Λ ^ 2 / (16 * (k : ℝ) ^ 3))
    have hcap : εBound ≤ δ ^ 2 * μ * Λ / (8 * k) := houter.trans hinner
    dsimp [ε]
    have hkreal : (0 : ℝ) < k := by exact_mod_cast hkpos
    calc
      8 * (k : ℝ) * (εBound / 2) ≤
          8 * (k : ℝ) * ((δ ^ 2 * μ * Λ / (8 * k)) / 2) :=
        by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hcap (by norm_num)
      _ < δ ^ 2 * μ * Λ := by field_simp; nlinarith [hδpos, hμpos, hΛpos]
  have hdecay : 16 * (k : ℝ) ^ 3 * ε < δ * μ * Λ ^ 2 := by
    have houter := min_le_right (Λ / 2)
      (min (δ ^ 2 * μ * Λ / (8 * k))
        (δ * μ * Λ ^ 2 / (16 * (k : ℝ) ^ 3)))
    have hinner := min_le_right (δ ^ 2 * μ * Λ / (8 * k))
      (δ * μ * Λ ^ 2 / (16 * (k : ℝ) ^ 3))
    have hcap : εBound ≤ δ * μ * Λ ^ 2 / (16 * (k : ℝ) ^ 3) :=
      houter.trans hinner
    dsimp [ε]
    calc
      16 * (k : ℝ) ^ 3 * (εBound / 2) ≤
          16 * (k : ℝ) ^ 3 *
            ((δ * μ * Λ ^ 2 / (16 * (k : ℝ) ^ 3)) / 2) :=
        by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hcap (by norm_num)
      _ < δ * μ * Λ ^ 2 := by field_simp; nlinarith [hδpos, hμpos, hΛpos]
  have hlambdaStar : Λ - ε / 2 ≤
      lambdaStar (p := p) (k := k) K k τ := by
    rw [← hΛ]
    dsimp [ε, τ]
    linarith
  refine ⟨ε, τ, δ, μ, N, ?_⟩
  exact
    { degree_ge_two := hk
      degree_lt_prime := hkp
      criticalIndex_eq := hK
      lambda_eq := hΛ
      lambda_pos := hΛpos
      lambda_le_critical := hΛK
      epsilon_pos := hεpos
      two_epsilon_lt_lambda := h2εΛ
      tau_pos := hτpos
      tau_lt_delta := hτδ
      delta_lt_mu := hδμ
      mu_lt_one := hμone
      delta_lt_half := hδhalf
      delta_small := hδsmall
      lambdaStar_lower := hlambdaStar
      iterationCount_eq := rfl
      extraction_small := hextraction
      decay_small := hdecay
      spacing_small := hspacing
      terminal_small := hterminal }


structure LargeWitness (p k K N : ℕ) [Fact p.Prime]
    (Λ ε τ δ μ : ℝ) (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (threshold : ℕ) where
  B : ℕ
  spacingDepth : ℕ
  H : ℕ
  θ : ℕ
  ν : ℕ
  coeff : Coeff
  system : Fin k → Polynomial ℤ
  threshold_le : threshold ≤ B
  height_eq : H = Nat.ceil (B / (k : ℝ))
  theta_eq : θ = Nat.ceil (μ * H)
  nu_eq : ν = Nat.ceil (4 * ε * H / Λ)
  admissible : BaseAdmissible p spacingDepth k coeff system
  spacing : Nat.ceil (τ * B) ≤ spacingDepth
  restrictedMean_pos : 0 < Ures p B H K k coeff system
  concentration_lower :
    ((p : ℝ) ^ H) ^ (Λ - ε) * Ures p B H K k coeff system ≤
      U p B K k coeff system
  nu_le_theta : ν ≤ θ
  extraction_scale : (k : ℝ) * ν < δ ^ 2 * θ
  decay_scale : 2 * (k : ℝ) ^ 3 * ν < δ * μ * H * Λ
  theta_terminal : (θ : ℝ) ≤ (1 - δ) * H
  theta_le_depth : k ^ 2 * θ ≤ B
  terminal_scale : 2 * k ^ (2 * N + 2) * θ < H
  conditioning_absorption :
    (2 : ℝ) ^ (K - 1) * ((p : ℝ) ^ (-2 * ε)) ^ H ≤ 1 / 2
  uniformRestricted : ∀ (h c' : ℕ) (γ' : Coeff)
      (φ' : Fin k → Polynomial ℤ),
    RestrictedAdmissible p c' k B h H K ε τ δ γ' φ' →
      Ures p B h K k γ' φ' ≤
        ((p : ℝ) ^ (H - h)) ^ (Λ + ε) * Ures p B H K k γ' φ'

set_option maxHeartbeats 800000 in
lemma exists_iteration_scale_threshold
    (p k K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ) :
    ∃ T : ℕ, ∀ B : ℕ, T ≤ B →
      let H := Nat.ceil (B / (k : ℝ))
      let θ := Nat.ceil (μ * H)
      let ν := Nat.ceil (4 * ε * H / Λ)
      ν ≤ θ ∧
      (k : ℝ) * ν < δ ^ 2 * θ ∧
      2 * (k : ℝ) ^ 3 * ν < δ * μ * H * Λ ∧
      (θ : ℝ) ≤ (1 - δ) * H ∧
      k ^ 2 * θ ≤ B ∧
      2 * k ^ (2 * N + 2) * θ < H := by
  have hkpos : 0 < k := by have := hierarchy.degree_ge_two; omega
  have hkreal : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hΛpos := hierarchy.lambda_pos
  have hεpos := hierarchy.epsilon_pos
  have hτpos := hierarchy.tau_pos
  have hδpos : 0 < δ := hτpos.trans hierarchy.tau_lt_delta
  have hμpos : 0 < μ := hδpos.trans hierarchy.delta_lt_mu
  let q : ℝ := 4 * ε / Λ
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hqextract : (k : ℝ) * q < δ ^ 2 * μ / 2 := by
    rw [show (k : ℝ) * q = (4 * k * ε) / Λ by dsimp [q]; ring]
    apply (div_lt_iff₀ hΛpos).2
    nlinarith [hierarchy.extraction_small]
  have hδsq : δ ^ 2 < 1 := by nlinarith [sq_nonneg δ, hierarchy.delta_lt_half]
  have hqμ : q < μ := by
    have hkge : (2 : ℝ) ≤ k := by exact_mod_cast hierarchy.degree_ge_two
    nlinarith
  have hqdecay : 2 * (k : ℝ) ^ 3 * q < δ * μ * Λ / 2 := by
    rw [show 2 * (k : ℝ) ^ 3 * q = (8 * (k : ℝ) ^ 3 * ε) / Λ by
      dsimp [q]; ring]
    apply (div_lt_iff₀ hΛpos).2
    nlinarith [hierarchy.decay_small]
  let P : ℝ := (k : ℝ) ^ (2 * N + 2)
  have hPpos : 0 < P := by positivity
  have hPone : 1 ≤ P := one_le_pow₀ hkone
  have hμquarter : μ < 1 / 4 := by
    nlinarith [hierarchy.terminal_small, mul_le_mul_of_nonneg_right hPone hμpos.le]
  have hδμone : δ + μ < 1 := by
    nlinarith [hierarchy.delta_lt_mu]
  have hkpow : (k : ℝ) ^ 2 ≤ P := by
    dsimp [P]
    exact pow_le_pow_right₀ hkone (by omega : 2 ≤ 2 * N + 2)
  have hkmu : (k : ℝ) ^ 2 * μ < 1 := by
    have := mul_le_mul_of_nonneg_right hkpow hμpos.le
    nlinarith [hierarchy.terminal_small]
  let d₁ := μ - q
  let d₂ := δ ^ 2 * μ - (k : ℝ) * q
  let d₃ := δ * μ * Λ - 2 * (k : ℝ) ^ 3 * q
  let d₄ := 1 - δ - μ
  let d₅ := (k : ℝ) - (k : ℝ) ^ 2 * μ
  let d₆ := 1 - 2 * P * μ
  have hd₁ : 0 < d₁ := by dsimp [d₁]; linarith
  have hd₂ : 0 < d₂ := by
    dsimp [d₂]
    exact sub_pos.mpr (hqextract.trans (half_lt_self (by positivity)))
  have hd₃ : 0 < d₃ := by
    dsimp [d₃]
    exact sub_pos.mpr (hqdecay.trans (half_lt_self (by positivity)))
  have hd₄ : 0 < d₄ := by dsimp [d₄]; linarith
  have hd₅ : 0 < d₅ := by dsimp [d₅]; nlinarith
  have hd₆ : 0 < d₆ := by
    dsimp [d₆]
    nlinarith [hierarchy.terminal_small]
  let C : ℝ := 1 / d₁ + (k : ℝ) / d₂ +
    (2 * (k : ℝ) ^ 3) / d₃ + 1 / d₄ +
    ((k : ℝ) ^ 2 + k) / d₅ + (2 * P) / d₆ + 1
  obtain ⟨M, hM⟩ := exists_nat_gt C
  have hr₁ : 0 ≤ 1 / d₁ := div_nonneg (by norm_num) hd₁.le
  have hr₂ : 0 ≤ (k : ℝ) / d₂ := div_nonneg hkreal.le hd₂.le
  have hr₃ : 0 ≤ (2 * (k : ℝ) ^ 3) / d₃ := div_nonneg (by positivity) hd₃.le
  have hr₄ : 0 ≤ 1 / d₄ := div_nonneg (by norm_num) hd₄.le
  have hr₅ : 0 ≤ ((k : ℝ) ^ 2 + k) / d₅ := div_nonneg (by positivity) hd₅.le
  have hr₆ : 0 ≤ (2 * P) / d₆ := div_nonneg (by positivity) hd₆.le
  have hCnonneg : 0 ≤ C := by dsimp [C]; linarith
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := hCnonneg.trans_lt hM
    exact_mod_cast this
  have hterm₁ : 1 < d₁ * M := by
    have hratio : 1 / d₁ < (M : ℝ) :=
      (show 1 / d₁ ≤ C by dsimp [C]; linarith).trans_lt hM
    simpa [mul_comm] using (div_lt_iff₀ hd₁).mp hratio
  have hterm₂ : (k : ℝ) < d₂ * M := by
    have hratio : (k : ℝ) / d₂ < (M : ℝ) :=
      (show (k : ℝ) / d₂ ≤ C by dsimp [C]; linarith).trans_lt hM
    simpa [mul_comm] using (div_lt_iff₀ hd₂).mp hratio
  have hterm₃ : 2 * (k : ℝ) ^ 3 < d₃ * M := by
    have hratio : (2 * (k : ℝ) ^ 3) / d₃ < (M : ℝ) :=
      (show (2 * (k : ℝ) ^ 3) / d₃ ≤ C by dsimp [C]; linarith).trans_lt hM
    simpa [mul_comm] using (div_lt_iff₀ hd₃).mp hratio
  have hterm₄ : 1 < d₄ * M := by
    have hratio : 1 / d₄ < (M : ℝ) :=
      (show 1 / d₄ ≤ C by dsimp [C]; linarith).trans_lt hM
    simpa [mul_comm] using (div_lt_iff₀ hd₄).mp hratio
  have hterm₅ : (k : ℝ) ^ 2 + k < d₅ * M := by
    have hratio : ((k : ℝ) ^ 2 + k) / d₅ < (M : ℝ) :=
      (show ((k : ℝ) ^ 2 + k) / d₅ ≤ C by dsimp [C]; linarith).trans_lt hM
    simpa [mul_comm] using (div_lt_iff₀ hd₅).mp hratio
  have hterm₆ : 2 * P < d₆ * M := by
    have hratio : (2 * P) / d₆ < (M : ℝ) :=
      (show (2 * P) / d₆ ≤ C by dsimp [C]; linarith).trans_lt hM
    simpa [mul_comm] using (div_lt_iff₀ hd₆).mp hratio
  refine ⟨k * M, ?_⟩
  intro B hB
  let H := Nat.ceil (B / (k : ℝ))
  let θ := Nat.ceil (μ * H)
  let ν := Nat.ceil (4 * ε * H / Λ)
  have hMHreal : (M : ℝ) ≤ H := by
    have hBM : ((k * M : ℕ) : ℝ) ≤ B := by exact_mod_cast hB
    have hMdiv : (M : ℝ) ≤ (B : ℝ) / k := by
      apply (le_div_iff₀ hkreal).2
      simpa [Nat.cast_mul, mul_comm] using hBM
    exact hMdiv.trans (Nat.le_ceil _)
  have hHpos : 0 < H := by
    have : (0 : ℝ) < H := (by exact_mod_cast hMpos : (0 : ℝ) < M).trans_le hMHreal
    exact_mod_cast this
  have hθlow : μ * H ≤ (θ : ℝ) := Nat.le_ceil _
  have hθup : (θ : ℝ) < μ * H + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hμpos.le (by positivity))
  have hνlow : q * H ≤ (ν : ℝ) := by
    dsimp [ν]
    rw [show q * (H : ℝ) = 4 * ε * H / Λ by dsimp [q]; ring]
    exact Nat.le_ceil _
  have hνup : (ν : ℝ) < q * H + 1 := by
    dsimp [ν]
    rw [show q * (H : ℝ) = 4 * ε * H / Λ by dsimp [q]; ring]
    exact Nat.ceil_lt_add_one (show 0 ≤ 4 * ε * (H : ℝ) / Λ by positivity)
  have hBMreal : ((k * M : ℕ) : ℝ) ≤ B := by exact_mod_cast hB
  have hHupper : (H : ℝ) < (B : ℝ) / k + 1 := by
    dsimp [H]
    exact Nat.ceil_lt_add_one (by positivity)
  have hBLower : (k : ℝ) * H - k < B := by
    have := mul_lt_mul_of_pos_left hHupper hkreal
    field_simp at this
    linarith
  have hd₁H : 1 < d₁ * H := hterm₁.trans_le
    (mul_le_mul_of_nonneg_left hMHreal hd₁.le)
  have hd₂H : (k : ℝ) < d₂ * H := hterm₂.trans_le
    (mul_le_mul_of_nonneg_left hMHreal hd₂.le)
  have hd₃H : 2 * (k : ℝ) ^ 3 < d₃ * H := hterm₃.trans_le
    (mul_le_mul_of_nonneg_left hMHreal hd₃.le)
  have hd₄H : 1 < d₄ * H := hterm₄.trans_le
    (mul_le_mul_of_nonneg_left hMHreal hd₄.le)
  have hd₅H : (k : ℝ) ^ 2 + k < d₅ * H := hterm₅.trans_le
    (mul_le_mul_of_nonneg_left hMHreal hd₅.le)
  have hd₆H : 2 * P < d₆ * H := hterm₆.trans_le
    (mul_le_mul_of_nonneg_left hMHreal hd₆.le)
  change ν ≤ θ ∧
    (k : ℝ) * ν < δ ^ 2 * θ ∧
    2 * (k : ℝ) ^ 3 * ν < δ * μ * H * Λ ∧
    (θ : ℝ) ≤ (1 - δ) * H ∧
    k ^ 2 * θ ≤ B ∧
    2 * k ^ (2 * N + 2) * θ < H
  constructor
  · exact_mod_cast (show (ν : ℝ) < θ by dsimp [d₁] at hd₁H; nlinarith).le
  constructor
  · dsimp [d₂] at hd₂H
    nlinarith
  constructor
  · let A : ℝ := 2 * (k : ℝ) ^ 3
    calc
      A * ν < A * (q * H + 1) :=
        mul_lt_mul_of_pos_left hνup (by dsimp [A]; positivity)
      _ = A * q * H + A := by ring
      _ < A * q * H + d₃ * H := by
        simpa [A] using add_lt_add_left hd₃H (A * q * H)
      _ = δ * μ * H * Λ := by dsimp [A, d₃]; ring
  constructor
  · refine (hθup.trans ?_).le
    calc
      μ * H + 1 < μ * H + d₄ * H := by
        simpa [add_comm] using add_lt_add_right hd₄H (μ * H)
      _ = (1 - δ) * H := by dsimp [d₄]; ring
  constructor
  · have hreal : ((k ^ 2 * θ : ℕ) : ℝ) < B := by
      push_cast
      calc
        (k : ℝ) ^ 2 * θ < (k : ℝ) ^ 2 * (μ * H + 1) :=
          mul_lt_mul_of_pos_left hθup (by positivity)
        _ = (k : ℝ) ^ 2 * μ * H + (k : ℝ) ^ 2 := by ring
        _ < (k : ℝ) * H - k := by
          dsimp [d₅] at hd₅H
          linarith
        _ < B := hBLower
    exact_mod_cast hreal.le
  · have hreal : ((2 * k ^ (2 * N + 2) * θ : ℕ) : ℝ) < H := by
      push_cast
      calc
        2 * (k : ℝ) ^ (2 * N + 2) * θ <
            2 * P * (μ * H + 1) := by
          dsimp [P]
          exact mul_lt_mul_of_pos_left hθup (by positivity)
        _ = 2 * P * μ * H + 2 * P := by ring
        _ < 2 * P * μ * H + d₆ * H := by
          simpa [add_comm] using add_lt_add_right hd₆H (2 * P * μ * H)
        _ = H := by dsimp [d₆]; ring
    exact_mod_cast hreal

theorem exists_large_witness
    (p k K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (threshold : ℕ) :
    Nonempty (LargeWitness p k K N Λ ε τ δ μ hierarchy threshold) := by
  obtain ⟨B₀, huniform⟩ := uniform_restricted_estimate_one
    p k K ε τ δ hierarchy.degree_lt_prime hierarchy.epsilon_pos
      hierarchy.tau_pos hierarchy.tau_lt_delta
      (hierarchy.delta_lt_mu.trans hierarchy.mu_lt_one)
  obtain ⟨Tscale, hscale⟩ := exists_iteration_scale_threshold
    p k K N Λ ε τ δ μ hierarchy
  let absorptionBase : ℝ := (p : ℝ) ^ (-2 * ε)
  let diagonalFactor : ℝ := 2 ^ (K - 1)
  have hpone : (1 : ℝ) < p := by
    have hk := hierarchy.degree_ge_two
    have hkp := hierarchy.degree_lt_prime
    exact_mod_cast (show 1 < p by omega)
  have hqpos : 0 < absorptionBase := Real.rpow_pos_of_pos (by positivity) _
  have hqone : absorptionBase < 1 := by
    exact Real.rpow_lt_one_of_one_lt_of_neg hpone
      (by linarith [hierarchy.epsilon_pos])
  have hDpos : 0 < diagonalFactor := by dsimp [diagonalFactor]; positivity
  obtain ⟨TabsorbH, hTabsorbH⟩ := exists_pow_lt_of_lt_one
    (show 0 < (1 / 2 : ℝ) / diagonalFactor by positivity) hqone
  let Tabsorb := k * TabsorbH
  let T := max 1 (max threshold (max B₀ (max Tscale Tabsorb)))
  obtain ⟨B, datum, hBT, hratio⟩ := exists_large_concentrationDatum
    K k τ (ε / 2) (by have := hierarchy.degree_ge_two; omega : 0 < k)
      hierarchy.degree_lt_prime (div_pos hierarchy.epsilon_pos (by norm_num)) T
  let H := Nat.ceil (B / (k : ℝ))
  let θ := Nat.ceil (μ * H)
  let ν := Nat.ceil (4 * ε * H / Λ)
  have hBpos : 0 < B := (Nat.le_max_left 1 _).trans hBT
  have hthreshold : threshold ≤ B :=
    (by simp [T] : threshold ≤ T).trans hBT
  have hB₀ : B₀ ≤ B :=
    (by simp [T] : B₀ ≤ T).trans hBT
  have hTscale : Tscale ≤ B :=
    (by simp [T] : Tscale ≤ T).trans hBT
  have hTabsorb : Tabsorb ≤ B :=
    (by simp [T] : Tabsorb ≤ T).trans hBT
  obtain ⟨hνθ, hextract, hdecay, hθterminal, hθdepth, hterminal⟩ :=
    hscale B hTscale
  have hHpos : 0 < H := by
    dsimp [H]
    apply Nat.ceil_pos.mpr
    exact div_pos (by exact_mod_cast hBpos) (by
      exact_mod_cast (show 0 < k by have := hierarchy.degree_ge_two; omega))
  have hlower : Λ - ε <
      rawConcentrationRatio p B H K k datum.coeff datum.system := by
    have hstar := hierarchy.lambdaStar_lower
    change Λ - ε < rawConcentrationRatio p B H K k datum.coeff datum.system
    change lambdaStar (p := p) (k := k) K k τ - ε / 2 <
      rawConcentrationRatio p B H K k datum.coeff datum.system at hratio
    linarith
  have hq : 0 ≤ Λ - ε := by
    linarith [hierarchy.epsilon_pos, hierarchy.two_epsilon_lt_lambda]
  have hconcentration : ((p : ℝ) ^ H) ^ (Λ - ε) *
      Ures p B H K k datum.coeff datum.system ≤
        U p B K k datum.coeff datum.system :=
    (rpow_mul_Ures_lt_U_of_lt_rawConcentrationRatio p B H K k
      datum.coeff datum.system (Λ - ε) hHpos datum.restrictedMean_pos hq hlower).le
  have hTabsorbH_le : TabsorbH ≤ H := by
    have hkreal : (0 : ℝ) < k := by
      exact_mod_cast (Nat.zero_lt_two.trans_le hierarchy.degree_ge_two)
    have hreal : (TabsorbH : ℝ) ≤ B / (k : ℝ) := by
      rw [le_div_iff₀ hkreal]
      exact_mod_cast (by simpa [Tabsorb, Nat.mul_comm] using hTabsorb)
    have hceil : B / (k : ℝ) ≤ (H : ℝ) := by
      exact Nat.le_ceil _
    exact_mod_cast hreal.trans hceil
  have habsorb : diagonalFactor * absorptionBase ^ H ≤ 1 / 2 := by
    calc
      diagonalFactor * absorptionBase ^ H ≤
          diagonalFactor * absorptionBase ^ TabsorbH :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hqpos.le hqone.le hTabsorbH_le) hDpos.le
      _ ≤ diagonalFactor * ((1 / 2 : ℝ) / diagonalFactor) :=
        (mul_lt_mul_of_pos_left hTabsorbH hDpos).le
      _ = 1 / 2 := by field_simp
  refine ⟨{
    B := B
    spacingDepth := datum.spacingDepth
    H := H
    θ := θ
    ν := ν
    coeff := datum.coeff
    system := datum.system
    threshold_le := hthreshold
    height_eq := rfl
    theta_eq := rfl
    nu_eq := rfl
    admissible := datum.admissible
    spacing := datum.spacing
    restrictedMean_pos := datum.restrictedMean_pos
    concentration_lower := hconcentration
    nu_le_theta := hνθ
    extraction_scale := hextract
    decay_scale := hdecay
    theta_terminal := hθterminal
    theta_le_depth := hθdepth
    terminal_scale := hterminal
    conditioning_absorption := by
      simpa [diagonalFactor, absorptionBase] using habsorb
    uniformRestricted := ?_ }⟩
  intro h c' γ' φ' A
  have hbound := huniform B c' h H γ' φ' hB₀ A
  rw [hierarchy.lambda_eq] at hbound
  exact hbound

theorem initial_conditioning
    (p k K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (threshold : ℕ)
      (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold),
      U p witness.B K k witness.coeff witness.system ≤
        C * (p : ℝ) ^ (K * witness.ν) *
          mixedK p witness.B witness.ν witness.ν witness.spacingDepth
            witness.ν 1 K k witness.coeff witness.system := by
  let diagonalFactor : ℝ := 2 ^ (K - 1)
  refine ⟨2 * diagonalFactor, by dsimp [diagonalFactor]; positivity, ?_⟩
  intro threshold witness
  have hK : 2 ≤ K := by
    rw [hierarchy.criticalIndex_eq]
    have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast hierarchy.degree_ge_two
    have hreal : (2 : ℝ) ≤ Submission.VMVT.criticalIndex k := by
      rw [Submission.VMVT.criticalIndex_cast]
      nlinarith
    exact_mod_cast hreal
  have hδpos : 0 < δ := hierarchy.tau_pos.trans hierarchy.tau_lt_delta
  have hδone : δ < 1 := hierarchy.delta_lt_half.trans (by norm_num)
  have hνH : witness.ν ≤ witness.H := by
    have hθH : (witness.θ : ℝ) ≤ witness.H := by
      nlinarith [witness.theta_terminal, hδpos,
        show (0 : ℝ) ≤ witness.H by positivity]
    exact witness.nu_le_theta.trans (by exact_mod_cast hθH)
  let restricted : RestrictedAdmissible p witness.spacingDepth k witness.B
      witness.ν witness.H K ε τ δ witness.coeff witness.system :=
    { toBaseAdmissible := witness.admissible
      epsilon_pos := hierarchy.epsilon_pos
      tau_pos := hierarchy.tau_pos
      tau_lt_delta := hierarchy.tau_lt_delta
      delta_lt_one := hδone
      height_eq := witness.height_eq
      depth_large := witness.spacing
      restricted_depth := by
        exact (by exact_mod_cast witness.nu_le_theta :
          (witness.ν : ℝ) ≤ witness.θ).trans witness.theta_terminal
      terminalMean_pos := witness.restrictedMean_pos }
  have hrestricted := witness.uniformRestricted witness.ν witness.spacingDepth
    witness.coeff witness.system restricted
  have hνlower : 4 * ε * witness.H / Λ ≤ (witness.ν : ℝ) := by
    rw [witness.nu_eq]
    exact Nat.le_ceil _
  have hνΛ : 4 * ε * witness.H ≤ Λ * witness.ν := by
    simpa [mul_comm] using (div_le_iff₀ hierarchy.lambda_pos).mp hνlower
  have hexponent : ((witness.H - witness.ν : ℕ) : ℝ) * (Λ + ε) ≤
      witness.H * (Λ - 3 * ε) := by
    rw [Nat.cast_sub hνH]
    nlinarith [hνΛ, hierarchy.epsilon_pos,
      show (0 : ℝ) ≤ witness.ν by positivity]
  have hpPos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hpnonneg : (0 : ℝ) ≤ p := hpPos.le
  have hpone : (1 : ℝ) ≤ p := by
    exact_mod_cast (Fact.out : Nat.Prime p).one_le
  have hpbase : 0 ≤ (p : ℝ) ^ (witness.H - witness.ν) := by positivity
  have hscale :
      ((p : ℝ) ^ (witness.H - witness.ν)) ^ (Λ + ε) ≤
        ((p : ℝ) ^ (-2 * ε)) ^ witness.H *
          ((p : ℝ) ^ witness.H) ^ (Λ - ε) := by
    have hleft : ((p : ℝ) ^ (witness.H - witness.ν)) ^ (Λ + ε) =
        (p : ℝ) ^ (((witness.H - witness.ν : ℕ) : ℝ) * (Λ + ε)) := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_mul hpnonneg _ _).symm
    have hdecay : ((p : ℝ) ^ (-2 * ε)) ^ witness.H =
        (p : ℝ) ^ ((-2 * ε) * witness.H) := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_mul hpnonneg _ _).symm
    have hheight : ((p : ℝ) ^ witness.H) ^ (Λ - ε) =
        (p : ℝ) ^ (witness.H * (Λ - ε)) := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_mul hpnonneg _ _).symm
    rw [hleft, hdecay, hheight, ← Real.rpow_add hpPos]
    apply Real.rpow_le_rpow_of_exponent_le hpone
    convert hexponent using 1
    ring
  have hrestricted' : Ures p witness.B witness.ν K k witness.coeff witness.system ≤
      (((p : ℝ) ^ (-2 * ε)) ^ witness.H *
        ((p : ℝ) ^ witness.H) ^ (Λ - ε)) *
          Ures p witness.B witness.H K k witness.coeff witness.system :=
    hrestricted.trans (mul_le_mul_of_nonneg_right hscale
      (Ures_nonneg p witness.B witness.H K k witness.coeff witness.system))
  have hdiagonal : diagonalFactor *
      Ures p witness.B witness.ν K k witness.coeff witness.system ≤
        (1 / 2) * U p witness.B K k witness.coeff witness.system := by
    calc
      diagonalFactor * Ures p witness.B witness.ν K k witness.coeff witness.system ≤
          diagonalFactor *
            ((((p : ℝ) ^ (-2 * ε)) ^ witness.H *
              ((p : ℝ) ^ witness.H) ^ (Λ - ε)) *
                Ures p witness.B witness.H K k witness.coeff witness.system) :=
        mul_le_mul_of_nonneg_left hrestricted' (by dsimp [diagonalFactor]; positivity)
      _ = (diagonalFactor * ((p : ℝ) ^ (-2 * ε)) ^ witness.H) *
          (((p : ℝ) ^ witness.H) ^ (Λ - ε) *
            Ures p witness.B witness.H K k witness.coeff witness.system) := by ring
      _ ≤ (1 / 2) * (((p : ℝ) ^ witness.H) ^ (Λ - ε) *
            Ures p witness.B witness.H K k witness.coeff witness.system) :=
        mul_le_mul_of_nonneg_right witness.conditioning_absorption
          (mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Ures_nonneg p witness.B witness.H K k witness.coeff witness.system))
      _ ≤ (1 / 2) * U p witness.B K k witness.coeff witness.system :=
        mul_le_mul_of_nonneg_left witness.concentration_lower (by norm_num)
  have hdecomposition := initial_moment_decomposition p witness.B
    witness.spacingDepth witness.ν K k hK witness.coeff witness.system
  have hsplit : U p witness.B K k witness.coeff witness.system ≤
      diagonalFactor * Ures p witness.B witness.ν K k witness.coeff witness.system +
        diagonalFactor * (p : ℝ) ^ (K * witness.ν) *
          mixedK p witness.B witness.ν witness.ν witness.spacingDepth
            witness.ν 1 K k witness.coeff witness.system := by
    calc
      _ ≤ diagonalFactor *
          (Ures p witness.B witness.ν K k witness.coeff witness.system +
            (p : ℝ) ^ (K * witness.ν) *
              mixedK p witness.B witness.ν witness.ν witness.spacingDepth
                witness.ν 1 K k witness.coeff witness.system) := by
        simpa [diagonalFactor] using hdecomposition
      _ = _ := by ring
  have hhalf : U p witness.B K k witness.coeff witness.system ≤
      (1 / 2) * U p witness.B K k witness.coeff witness.system +
        diagonalFactor * (p : ℝ) ^ (K * witness.ν) *
          mixedK p witness.B witness.ν witness.ν witness.spacingDepth
            witness.ν 1 K k witness.coeff witness.system :=
    hsplit.trans (add_le_add hdiagonal le_rfl)
  dsimp [diagonalFactor]
  nlinarith

theorem conditioning_to_theta
    (p k K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (threshold : ℕ)
      (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold),
      U p witness.B K k witness.coeff witness.system ≤
        C * (p : ℝ) ^ (K * witness.θ) *
          mixedK p witness.B witness.θ witness.θ witness.spacingDepth
            witness.ν 1 K k witness.coeff witness.system := by
  obtain ⟨C, hC, hinitial⟩ :=
    initial_conditioning p k K N Λ ε τ δ μ hierarchy
  refine ⟨C, hC, ?_⟩
  intro threshold witness
  have hK : 1 ≤ K := by
    rw [hierarchy.criticalIndex_eq]
    have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast hierarchy.degree_ge_two
    have hreal : (1 : ℝ) ≤ Submission.VMVT.criticalIndex k := by
      rw [Submission.VMVT.criticalIndex_cast]
      nlinarith
    exact_mod_cast hreal
  have hrefine := mixedK_refine_same p witness.B witness.ν witness.θ
    witness.spacingDepth witness.ν K k le_rfl witness.nu_le_theta hK
      witness.coeff witness.system
  have hfactor : 0 ≤ C * (p : ℝ) ^ (K * witness.ν) :=
    mul_nonneg hC (by positivity)
  calc
    U p witness.B K k witness.coeff witness.system ≤
        C * (p : ℝ) ^ (K * witness.ν) *
          mixedK p witness.B witness.ν witness.ν witness.spacingDepth
            witness.ν 1 K k witness.coeff witness.system :=
      hinitial threshold witness
    _ ≤ C * (p : ℝ) ^ (K * witness.ν) *
        (((p : ℝ) ^ (witness.θ - witness.ν)) ^ K *
          mixedK p witness.B witness.θ witness.θ witness.spacingDepth
            witness.ν 1 K k witness.coeff witness.system) :=
      mul_le_mul_of_nonneg_left hrefine hfactor
    _ = C * (p : ℝ) ^ (K * witness.θ) *
        mixedK p witness.B witness.θ witness.θ witness.spacingDepth
          witness.ν 1 K k witness.coeff witness.system := by
      rw [← pow_mul]
      have hpow : (p : ℝ) ^ (K * witness.ν) *
          (p : ℝ) ^ ((witness.θ - witness.ν) * K) =
          (p : ℝ) ^ (K * witness.θ) := by
        rw [← pow_add]
        congr 1
        have hνθ := witness.nu_le_theta
        rw [Nat.mul_comm (witness.θ - witness.ν) K, ← Nat.mul_add]
        congr 1
        omega
      rw [show C * (p : ℝ) ^ (K * witness.ν) *
          ((p : ℝ) ^ ((witness.θ - witness.ν) * K) *
            mixedK p witness.B witness.θ witness.θ witness.spacingDepth
              witness.ν 1 K k witness.coeff witness.system) =
          C * ((p : ℝ) ^ (K * witness.ν) *
            (p : ℝ) ^ ((witness.θ - witness.ν) * K)) *
              mixedK p witness.B witness.θ witness.θ witness.spacingDepth
                witness.ν 1 K k witness.coeff witness.system by ring]
      rw [hpow]

end Submission.VMVT.Padic
