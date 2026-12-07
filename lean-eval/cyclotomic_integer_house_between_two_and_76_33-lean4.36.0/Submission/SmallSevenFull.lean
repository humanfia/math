import Submission.PhaseGeometry
import Submission.ConductorGap
import Submission.SquarefreeLinear
import Submission.TwoPowerReality
import Submission.SevenRootGraph
import Submission.SmallFiveInjective

namespace Submission.SmallSevenFull

open NumberField
open scoped ZMod

set_option maxHeartbeats 1000000

lemma twenty_nine_fiftieths_lt_cos_two_pi_div_seven :
    (29 : ℝ) / 50 < Real.cos (2 * Real.pi / 7) := by
  have hx_ne : (2 * Real.pi / 7 : ℝ) ≠ 0 := by positivity
  have hcos := Real.one_sub_sq_div_two_lt_cos hx_ne
  have hpi_upper := Real.pi_lt_d2
  have hsq : Real.pi ^ 2 < ((63 : ℝ) / 20) ^ 2 := by
    norm_num at hpi_upper
    have hprod :
        0 < ((63 : ℝ) / 20 - Real.pi) *
          ((63 : ℝ) / 20 + Real.pi) := by
      exact mul_pos (sub_pos.mpr hpi_upper) (by positivity)
    nlinarith
  have haux :
      (29 : ℝ) / 50 < 1 - (2 * Real.pi / 7) ^ 2 / 2 := by
    nlinarith
  exact haux.trans hcos

theorem exists_pow_add_conj_re_ge_twenty_nine_twenty_fifths_avoiding
    {ω z : ℂ} (hω : IsPrimitiveRoot ω 7) (e : ZMod 7) :
    ∃ k : ℕ, (k : ZMod 7) ≠ e ∧
      (29 : ℝ) / 25 * ‖z‖ ≤
        (ω ^ k * z + star (ω ^ k * z)).re := by
  letI : NeZero 7 := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let η : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
  have hη : IsPrimitiveRoot η 7 :=
    Complex.isPrimitiveRoot_exp 7 (by norm_num)
  have hepow : (ω ^ e.val) ^ 7 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  obtain ⟨a, -, ha⟩ := hη.eq_pow_of_pow_eq_one hepow
  obtain ⟨j, hjne, hj⟩ :=
    PhaseGeometry.exists_phase_near_zero_avoiding
      7 (by norm_num) (Complex.arg z) (a : ZMod 7)
  let ξ : ℂ :=
    Complex.exp
      (2 * Real.pi * Complex.I * ((j : ℂ) / ((7 : ℕ) : ℂ)))
  have hξpow : ξ ^ 7 = 1 := by
    dsimp [ξ]
    rw [← Complex.exp_nat_mul]
    apply (Complex.exp_eq_one_iff).2
    refine ⟨j, ?_⟩
    have hseven_ne : (7 : ℂ) ≠ 0 := by norm_num
    field_simp [hseven_ne]
    ring
  have hξne : ξ ≠ ω ^ e.val := by
    intro hξ
    apply hjne
    apply PhaseGeometry.intCast_eq_of_exp_int_div_eq_pow 7 j a
    change ξ = η ^ a
    exact hξ.trans ha.symm
  obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one hξpow
  refine ⟨k, ?_, ?_⟩
  · intro hke
    apply hξne
    rw [← hk]
    exact PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hω k e.val
      (by simpa using hke)
  · rw [hk]
    dsimp only [ξ]
    rw [PhaseGeometry.root_mul_add_conj_re (p := 7) (by norm_num) j z]
    have hangle :
        |Complex.arg z + 2 * Real.pi * (j : ℝ) / 7| ≤
          2 * Real.pi / 7 := hj
    have hcos_abs : Real.cos (2 * Real.pi / 7) ≤
        Real.cos |Complex.arg z + 2 * Real.pi * (j : ℝ) / 7| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by nlinarith [Real.pi_pos]) hangle
    have hcos : Real.cos (2 * Real.pi / 7) ≤
        Real.cos (Complex.arg z + 2 * Real.pi * (j : ℝ) / 7) := by
      simpa only [Real.cos_abs] using hcos_abs
    nlinarith [twenty_nine_fiftieths_lt_cos_two_pi_div_seven,
      norm_nonneg z]

theorem exists_fourier_pair_re_ge_twenty_nine_twenty_fifths_avoiding
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (hr : r ≠ 0) (z : ℂ) (e : ZMod 7) :
    ∃ k : ZMod 7, k ≠ e ∧ (29 : ℝ) / 25 * ‖z‖ ≤
      (AddChar.zmodChar 7 hω.pow_eq_one (-(r * k)) * z +
        star (AddChar.zmodChar 7 hω.pow_eq_one (-(r * k)) * z)).re := by
  have hcop : r.val.Coprime 7 := by
    apply Nat.Coprime.symm
    apply (show Nat.Prime 7 by norm_num).coprime_iff_not_dvd.mpr
    intro hdiv
    have hr_val : r.val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt r)
    exact hr ((ZMod.val_eq_zero r).mp hr_val)
  let ρ : ℂ := ω ^ r.val
  have hρ : IsPrimitiveRoot ρ 7 := hω.pow_of_coprime r.val hcop
  obtain ⟨j, hjne, hj⟩ :=
    exists_pow_add_conj_re_ge_twenty_nine_twenty_fifths_avoiding
      (z := z) hρ (-e)
  refine ⟨-(j : ZMod 7), ?_, ?_⟩
  · intro hje
    apply hjne
    simpa using congrArg Neg.neg hje
  · have hchar : AddChar.zmodChar 7 hω.pow_eq_one
        (-(r * (-(j : ZMod 7)))) = ρ ^ j := by
      rw [AddChar.zmodChar_apply]
      dsimp [ρ]
      rw [← pow_mul]
      apply PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hω
      simp
    simpa only [hchar] using hj

theorem isOfFinOrder_of_constant_plus_weight_pair
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m) {β e d dneg : K}
    (hβ_upper : house β < (76 : ℝ) / 33)
    (he_int : IsIntegral ℤ e) (he_ne : e ≠ 0)
    (he_lower : e ∈ Cassels.lowerCyclotomicField (K := K) 7 m)
    (he_real : e ∈ NumberField.maximalRealSubfield K)
    (hd_lower : d ∈ Cassels.lowerCyclotomicField (K := K) 7 m)
    (hdneg_lower : dneg ∈ Cassels.lowerCyclotomicField (K := K) 7 m)
    (hd_root : IsOfFinOrder d)
    (hstar : ∀ φ : K →+* ℂ, φ dneg = star (φ d))
    (r : ZMod 7) (hr : r ≠ 0)
    (hformula :
      let weight : ZMod 7 → K :=
        Cassels.squarefreeWeight (K := K) 7 m
      β = e + weight r * d + weight (-r) * dneg) :
    IsOfFinOrder e := by
  let weight : ZMod 7 → K :=
    Cassels.squarefreeWeight (K := K) 7 m
  change β = e + weight r * d + weight (-r) * dneg at hformula
  have hnorm_d (φ : K →+* ℂ) : ‖φ d‖ = 1 := by
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hd_root
    apply Complex.norm_eq_one_of_pow_eq_one _ hk.ne'
    rw [← map_pow, hpow, map_one]
  have hembedding (φ : K →+* ℂ) :
      ‖φ e‖ < (943 : ℝ) / 825 := by
    let ω : ℂ := Cassels.phaseRoot 7 m φ
    let χ : AddChar (ZMod 7) ℂ :=
      AddChar.zmodChar 7
        (Cassels.phaseRoot_isPrimitive 7 m φ).pow_eq_one
    let R : ZMod 7 := -(r * Cassels.excludedPhase 7 m)
    have hR : R ≠ 0 := by
      dsimp only [R]
      exact neg_ne_zero.mpr
        (mul_ne_zero hr (Cassels.excludedPhase_ne_zero 7 m hpm))
    have hweight (s : ZMod 7) :
        φ (weight s) =
          χ (s * Cassels.excludedPhase 7 m) := by
      simp only [weight, Cassels.squarefreeWeight,
        Cassels.algebraicPhaseChar, AddChar.zmodChar_apply, map_pow,
        χ, Cassels.phaseRoot, Cassels.algebraicPhaseRoot]
    have hweight_neg_map (s : ZMod 7) :
        φ (weight (-s)) = star (φ (weight s)) := by
      have hweight_neg : weight (-s) = (weight s)⁻¹ := by
        simp only [weight, Cassels.squarefreeWeight,
          Cassels.algebraicPhaseChar]
        rw [show -s * Cassels.excludedPhase 7 m =
          -(s * Cassels.excludedPhase 7 m) by ring,
          AddChar.map_neg_eq_inv]
      rw [hweight_neg, map_inv₀]
      simpa only [map_inv₀, weight] using
        (TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder φ
          (Cassels.squarefreeWeight_isOfFinOrder
            (K := K) 7 m s)).symm
    have he_real_map : φ e = (((φ e).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using
          Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield he_real φ
    by_cases he_nonneg : 0 ≤ (φ e).re
    · obtain ⟨q, hq, hpair⟩ :=
        exists_fourier_pair_re_ge_twenty_nine_twenty_fifths_avoiding
          (Cassels.phaseRoot_isPrimitive 7 m φ) R hR (φ d) 0
      have hq0 : q ≠ 0 := by simpa using hq
      obtain ⟨g, hfix, hdilate⟩ :=
        SquarefreeLinear.exists_fixing_aut_weight_dilate
          (K := K) 7 m hpm q hq0
      have hpair' :
          (29 : ℝ) / 25 ≤
            (φ (weight (q * r)) * φ d +
              φ (weight (q * (-r))) * φ dneg).re := by
        rw [hnorm_d] at hpair
        norm_num only [mul_one] at hpair
        rw [hstar φ]
        have hwr :
            φ (weight (q * r)) = χ (-(R * q)) := by
          rw [hweight]
          congr 1
          dsimp only [R]
          ring
        have hwnr :
            φ (weight (q * (-r))) = star (χ (-(R * q))) := by
          rw [show q * (-r) = -(q * r) by ring,
            hweight_neg_map, hwr]
        rw [hwr, hwnr]
        rw [star_mul] at hpair
        simpa only [mul_comm] using hpair
      have hmap :
          φ (g β) =
            φ e + φ (weight (q * r)) * φ d +
              φ (weight (q * (-r))) * φ dneg := by
        calc
          φ (g β) =
              φ (g (e + weight r * d + weight (-r) * dneg)) := by
                rw [hformula]
          _ = _ := by
            simp only [map_add, map_mul]
            rw [hfix e he_lower, hfix d hd_lower,
              hfix dneg hdneg_lower, hdilate r, hdilate (-r)]
      let P : ℂ :=
        φ (weight (q * r)) * φ d +
          φ (weight (q * (-r))) * φ dneg
      have hpairP : (29 : ℝ) / 25 ≤ P.re := by
        simpa only [P] using hpair'
      have hmapP : φ (g β) = φ e + P := by
        rw [hmap]
        dsimp only [P]
        ring
      have hmap_re : (φ (g β)).re = (φ e).re + P.re := by
        rw [hmapP, Complex.add_re]
      have hnorm :=
        Helpers.embedding_norm_lt_of_house_lt hβ_upper
          (φ.comp g.toRingHom)
      have hre_lt : (φ (g β)).re < (76 : ℝ) / 33 :=
        (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)).trans_lt hnorm
      rw [he_real_map, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg he_nonneg]
      nlinarith
    · push Not at he_nonneg
      obtain ⟨q, hq, hpair⟩ :=
        exists_fourier_pair_re_ge_twenty_nine_twenty_fifths_avoiding
          (Cassels.phaseRoot_isPrimitive 7 m φ) R hR (-φ d) 0
      have hq0 : q ≠ 0 := by simpa using hq
      obtain ⟨g, hfix, hdilate⟩ :=
        SquarefreeLinear.exists_fixing_aut_weight_dilate
          (K := K) 7 m hpm q hq0
      have hneg_norm : ‖-φ d‖ = 1 := by rw [norm_neg, hnorm_d]
      rw [hneg_norm] at hpair
      norm_num only [mul_one] at hpair
      have hpair' :
          (φ (weight (q * r)) * φ d +
              φ (weight (q * (-r))) * φ dneg).re ≤
            -(29 : ℝ) / 25 := by
        rw [hstar φ]
        have hpair_neg :
            (χ (-(R * q)) * (-φ d) +
                star (χ (-(R * q)) * (-φ d))).re =
              -(χ (-(R * q)) * φ d +
                star (χ (-(R * q)) * φ d)).re := by
          have hcomplex :
              χ (-(R * q)) * (-φ d) +
                  star (χ (-(R * q)) * (-φ d)) =
                -(χ (-(R * q)) * φ d +
                  star (χ (-(R * q)) * φ d)) := by
            rw [mul_neg, star_neg]
            ring
          rw [hcomplex, Complex.neg_re]
        rw [hpair_neg] at hpair
        have hwr :
            φ (weight (q * r)) = χ (-(R * q)) := by
          rw [hweight]
          congr 1
          dsimp only [R]
          ring
        have hwnr :
            φ (weight (q * (-r))) = star (χ (-(R * q))) := by
          rw [show q * (-r) = -(q * r) by ring,
            hweight_neg_map, hwr]
        rw [hwr, hwnr]
        rw [star_mul] at hpair
        have hpair' :
            (29 : ℝ) / 25 ≤
              -(χ (-(R * q)) * φ d +
                star (χ (-(R * q))) * star (φ d)).re := by
          simpa only [mul_comm] using hpair
        nlinarith
      have hmap :
          φ (g β) =
            φ e + φ (weight (q * r)) * φ d +
              φ (weight (q * (-r))) * φ dneg := by
        calc
          φ (g β) =
              φ (g (e + weight r * d + weight (-r) * dneg)) := by
                rw [hformula]
          _ = _ := by
            simp only [map_add, map_mul]
            rw [hfix e he_lower, hfix d hd_lower,
              hfix dneg hdneg_lower, hdilate r, hdilate (-r)]
      let P : ℂ :=
        φ (weight (q * r)) * φ d +
          φ (weight (q * (-r))) * φ dneg
      have hpairP : P.re ≤ -(29 : ℝ) / 25 := by
        simpa only [P] using hpair'
      have hmapP : φ (g β) = φ e + P := by
        rw [hmap]
        dsimp only [P]
        ring
      have hmap_re : (φ (g β)).re = (φ e).re + P.re := by
        rw [hmapP, Complex.add_re]
      have hnorm :=
        Helpers.embedding_norm_lt_of_house_lt hβ_upper
          (φ.comp g.toRingHom)
      have hneg_re_lt : -(φ (g β)).re < (76 : ℝ) / 33 :=
        (le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)).trans_lt hnorm
      rw [he_real_map, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg he_nonneg]
      nlinarith
  have he_house_sq : house e ^ 2 < (3 : ℝ) / 2 := by
    obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty :
        (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun σ : K →+* ℂ => ‖σ e‖₊)
    have hhouse : house e = ‖φ e‖ := by
      rw [NumberField.house_eq_sup', hφ]
      rfl
    rw [hhouse]
    have hbound := hembedding φ
    nlinarith [sq_nonneg (‖φ e‖ - (943 : ℝ) / 825)]
  exact Cassels.isOfFinOrder_of_house_sq_lt_three_halves
    (7 * m) he_int he_ne he_house_sq

theorem unequal_coefficient_pair_card_le_thirty_eight
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (coeff : ZMod 7 → K) (moment : ZMod 7 → ZMod 7 → ℝ)
    (hnonneg : ∀ r s, 0 ≤ moment r s)
    (hone : ∀ r s, coeff r ≠ coeff s → 1 ≤ moment r s)
    (hroot : ∀ r s, coeff r ≠ coeff s →
      moment r s < (3 : ℝ) / 2 →
        IsOfFinOrder (coeff r - coeff s))
    (htotal :
      (∑ r : ZMod 7, ∑ s : ZMod 7, moment r s) < 45) :
    (Finset.univ.filter fun z : ZMod 7 × ZMod 7 =>
      coeff z.1 ≠ coeff z.2).card ≤ 38 := by
  classical
  let G : SimpleGraph (ZMod 7) :=
    { Adj := fun r s => IsOfFinOrder (coeff r - coeff s)
      symm := ⟨by
        intro r s hrs
        have hneg := (Cassels.finOrder_neg_one (K := K)).mul hrs
        rw [show coeff s - coeff r =
          (-1 : K) * (coeff r - coeff s) by ring]
        exact hneg⟩
      loopless := ⟨by
        intro r hrr
        exact RootGeometry.ne_zero_of_isOfFinOrder
          hrr (sub_self (coeff r))⟩ }
  have hcliqueFree : G.CliqueFree 4 := by
    intro S hS
    obtain ⟨x₀, x₁, x₂, x₃, h₀₁, h₀₂, h₀₃, h₁₂, h₁₃, h₂₃, rfl⟩ :=
      Finset.card_eq_four.mp hS.card_eq
    apply RootGeometry.no_four_pairwise_root_differences
      (coeff x₀) (coeff x₁) (coeff x₂) (coeff x₃)
    · exact hS.isClique (by simp) (by simp) h₀₁.symm
    · exact hS.isClique (by simp) (by simp) h₀₂.symm
    · exact hS.isClique (by simp) (by simp) h₀₃.symm
    · exact hS.isClique (by simp) (by simp) h₁₂
    · exact hS.isClique (by simp) (by simp) h₁₃
    · exact hS.isClique (by simp) (by simp) h₂₃
  have hedge : G.edgeFinset.card ≤ 16 := by
    have h := SimpleGraph.CliqueFree.card_edgeFinset_le
      (G := G) (r := 3) (by simpa using hcliqueFree)
    norm_num [ZMod.card] at h
    exact h
  let A : Finset (ZMod 7 × ZMod 7) :=
    Finset.univ.filter fun z => G.Adj z.1 z.2
  let O : Finset (ZMod 7 × ZMod 7) :=
    Finset.univ.filter fun z => coeff z.1 ≠ coeff z.2
  let B : Finset (ZMod 7 × ZMod 7) := O \ A
  have hAcard : A.card = 2 * G.edgeFinset.card := by
    symm
    simpa only [A] using G.two_mul_card_edgeFinset
  have hAcard_le : A.card ≤ 32 := by omega
  have hAO : A ⊆ O := by
    intro z hz
    have hzadj : G.Adj z.1 z.2 := (Finset.mem_filter.mp hz).2
    have hzne : coeff z.1 ≠ coeff z.2 := by
      intro heq
      exact RootGeometry.ne_zero_of_isOfFinOrder hzadj
        (by rw [heq, sub_self])
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzne⟩
  have hBcard : B.card = O.card - A.card := by
    dsimp only [B]
    exact Finset.card_sdiff_of_subset hAO
  have hA_lower :
      (A.card : ℝ) ≤ ∑ z ∈ A, moment z.1 z.2 := by
    calc
      (A.card : ℝ) = ∑ _z ∈ A, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ A, moment z.1 z.2 := by
        apply Finset.sum_le_sum
        intro z hz
        exact hone z.1 z.2
          ((Finset.mem_filter.mp (hAO hz)).2)
  have hB_lower :
      ((3 : ℝ) / 2) * B.card ≤ ∑ z ∈ B, moment z.1 z.2 := by
    calc
      ((3 : ℝ) / 2) * B.card =
          ∑ _z ∈ B, ((3 : ℝ) / 2) := by
        simp [mul_comm]
      _ ≤ ∑ z ∈ B, moment z.1 z.2 := by
        apply Finset.sum_le_sum
        intro z hz
        have hzO : z ∈ O := (Finset.mem_sdiff.mp hz).1
        have hzne : coeff z.1 ≠ coeff z.2 :=
          (Finset.mem_filter.mp hzO).2
        have hznot : ¬G.Adj z.1 z.2 := by
          intro hzadj
          exact (Finset.mem_sdiff.mp hz).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzadj⟩)
        exact le_of_not_gt fun hlt =>
          hznot (hroot z.1 z.2 hzne hlt)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    exact (Finset.mem_sdiff.mp hzB).2 hzA
  have hsum_le :
      (∑ z ∈ A, moment z.1 z.2) +
          ∑ z ∈ B, moment z.1 z.2 ≤
        ∑ r : ZMod 7, ∑ s : ZMod 7, moment r s := by
    calc
      (∑ z ∈ A, moment z.1 z.2) +
          ∑ z ∈ B, moment z.1 z.2 =
          ∑ z ∈ A ∪ B, moment z.1 z.2 :=
            (Finset.sum_union hAB).symm
      _ ≤ ∑ z ∈
          (Finset.univ : Finset (ZMod 7 × ZMod 7)),
            moment z.1 z.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _)
        intro z _ _
        exact hnonneg z.1 z.2
      _ = ∑ r : ZMod 7, ∑ s : ZMod 7, moment r s := by
        rw [Fintype.sum_prod_type]
  have hBcast : (B.card : ℝ) = O.card - A.card := by
    rw [hBcard, Nat.cast_sub (show A.card ≤ O.card from
      Finset.card_le_card hAO)]
  change O.card ≤ 38
  by_contra hO
  let Q : SimpleGraph (ZMod 7) :=
    { Adj := fun r s => coeff r ≠ coeff s
      symm := ⟨fun r s hrs hsr => hrs hsr.symm⟩
      loopless := ⟨fun r hrr => hrr rfl⟩ }
  have hOcard : O.card = 2 * Q.edgeFinset.card := by
    symm
    simpa only [O, Q] using Q.two_mul_card_edgeFinset
  have hO_lower : 40 ≤ O.card := by omega
  have hOcast : (40 : ℝ) ≤ O.card := Nat.cast_le.mpr hO_lower
  have hA_gt : 30 < A.card := by
    have hA_gt_real : (30 : ℝ) < A.card := by
      nlinarith [hA_lower, hB_lower, hsum_le, htotal]
    exact_mod_cast hA_gt_real
  have hedge_eq : G.edgeFinset.card = 16 := by omega
  have hmax : G.IsTuranMaximal 3 := by
    rw [SimpleGraph.IsTuranMaximal, SimpleGraph.IsExtremal]
    refine ⟨by simpa using hcliqueFree, ?_⟩
    intro H _ hH
    have hHedge := SimpleGraph.CliqueFree.card_edgeFinset_le
      (G := H) (r := 3) (by simpa using hH)
    norm_num [ZMod.card, Nat.choose, SimpleGraph.turanNumber_three] at hHedge
    omega
  obtain ⟨e : G ≃g SimpleGraph.turanGraph 7 3⟩ := by
    simpa only [ZMod.card] using hmax.nonempty_iso_turanGraph
  let v : Fin 7 → ZMod 7 := fun i => e.symm i
  have hrootAdj {i j : Fin 7} (hij : i.val % 3 ≠ j.val % 3) :
      IsOfFinOrder (coeff (v i) - coeff (v j)) := by
    change G.Adj (v i) (v j)
    exact e.symm.map_rel_iff.mpr hij
  have hneAdj {i j : Fin 7} (hij : i.val % 3 ≠ j.val % 3) :
      coeff (v i) ≠ coeff (v j) := by
    intro heq
    exact RootGeometry.ne_zero_of_isOfFinOrder (hrootAdj hij)
      (by rw [heq, sub_self])
  have hK23 (x₀ x₁ y₀ y₁ y₂ : Fin 7)
      (h₀₀ : IsOfFinOrder (coeff (v y₀) - coeff (v x₀)))
      (h₁₀ : IsOfFinOrder (coeff (v y₁) - coeff (v x₀)))
      (h₂₀ : IsOfFinOrder (coeff (v y₂) - coeff (v x₀)))
      (h₀₁ : IsOfFinOrder (coeff (v y₀) - coeff (v x₁)))
      (h₁₁ : IsOfFinOrder (coeff (v y₁) - coeff (v x₁)))
      (h₂₁ : IsOfFinOrder (coeff (v y₂) - coeff (v x₁))) :
      coeff (v x₀) = coeff (v x₁) ∨
        coeff (v y₀) = coeff (v y₁) ∨
        coeff (v y₀) = coeff (v y₂) ∨
        coeff (v y₁) = coeff (v y₂) := by
    by_cases hx : coeff (v x₀) = coeff (v x₁)
    · exact Or.inl hx
    by_cases hy₀₁ : coeff (v y₀) = coeff (v y₁)
    · exact Or.inr (Or.inl hy₀₁)
    by_cases hy₀₂ : coeff (v y₀) = coeff (v y₂)
    · exact Or.inr (Or.inr (Or.inl hy₀₂))
    by_cases hy₁₂ : coeff (v y₁) = coeff (v y₂)
    · exact Or.inr (Or.inr (Or.inr hy₁₂))
    exact (SmallFiveInjective.no_two_points_with_three_common_root_distances
      (coeff (v x₀)) (coeff (v x₁))
      (coeff (v y₀)) (coeff (v y₁)) (coeff (v y₂))
      hx hy₀₁ hy₀₂ hy₁₂ h₀₀ h₁₀ h₂₀ h₀₁ h₁₁ h₂₁).elim
  have hB :
      coeff (v 1) = coeff (v 4) ∨
        coeff (v 0) = coeff (v 3) ∨
        coeff (v 0) = coeff (v 6) ∨
        coeff (v 3) = coeff (v 6) :=
    hK23 1 4 0 3 6
      (hrootAdj (by norm_num)) (hrootAdj (by norm_num))
      (hrootAdj (by norm_num)) (hrootAdj (by norm_num))
      (hrootAdj (by norm_num)) (hrootAdj (by norm_num))
  have hC :
      coeff (v 2) = coeff (v 5) ∨
        coeff (v 0) = coeff (v 3) ∨
        coeff (v 0) = coeff (v 6) ∨
        coeff (v 3) = coeff (v 6) :=
    hK23 2 5 0 3 6
      (hrootAdj (by norm_num)) (hrootAdj (by norm_num))
      (hrootAdj (by norm_num)) (hrootAdj (by norm_num))
      (hrootAdj (by norm_num)) (hrootAdj (by norm_num))
  have hsecond₀₃ (h₀₃ : coeff (v 0) = coeff (v 3)) :
      coeff (v 0) = coeff (v 6) ∨
        coeff (v 1) = coeff (v 4) := by
    rcases hK23 0 6 1 4 2
        (hrootAdj (by norm_num)) (hrootAdj (by norm_num))
        (hrootAdj (by norm_num)) (hrootAdj (by norm_num))
        (hrootAdj (by norm_num)) (hrootAdj (by norm_num)) with
      h₀₆ | h₁₄ | h₁₂ | h₄₂
    · exact Or.inl h₀₆
    · exact Or.inr h₁₄
    · exact (hneAdj (i := 1) (j := 2) (by norm_num) h₁₂).elim
    · exact (hneAdj (i := 4) (j := 2) (by norm_num) h₄₂).elim
  have hsecond₀₆ (h₀₆ : coeff (v 0) = coeff (v 6)) :
      coeff (v 0) = coeff (v 3) ∨
        coeff (v 1) = coeff (v 4) := by
    rcases hK23 0 3 1 4 2
        (hrootAdj (by norm_num)) (hrootAdj (by norm_num))
        (hrootAdj (by norm_num)) (hrootAdj (by norm_num))
        (hrootAdj (by norm_num)) (hrootAdj (by norm_num)) with
      h₀₃ | h₁₄ | h₁₂ | h₄₂
    · exact Or.inl h₀₃
    · exact Or.inr h₁₄
    · exact (hneAdj (i := 1) (j := 2) (by norm_num) h₁₂).elim
    · exact (hneAdj (i := 4) (j := 2) (by norm_num) h₄₂).elim
  have hsecond₃₆ (h₃₆ : coeff (v 3) = coeff (v 6)) :
      coeff (v 3) = coeff (v 0) ∨
        coeff (v 1) = coeff (v 4) := by
    rcases hK23 3 0 1 4 2
        (hrootAdj (by norm_num)) (hrootAdj (by norm_num))
        (hrootAdj (by norm_num)) (hrootAdj (by norm_num))
        (hrootAdj (by norm_num)) (hrootAdj (by norm_num)) with
      h₃₀ | h₁₄ | h₁₂ | h₄₂
    · exact Or.inl h₃₀
    · exact Or.inr h₁₄
    · exact (hneAdj (i := 1) (j := 2) (by norm_num) h₁₂).elim
    · exact (hneAdj (i := 4) (j := 2) (by norm_num) h₄₂).elim
  have contra_of_two_pairs (a b c d : Fin 7)
      (hab : coeff (v a) = coeff (v b))
      (hcd : coeff (v c) = coeff (v d))
      (hab_ne : v a ≠ v b) (hcd_ne : v c ≠ v d)
      (hPcard :
        ({(v a, v b), (v b, v a), (v c, v d), (v d, v c)} :
          Finset (ZMod 7 × ZMod 7)).card = 4) :
      False := by
    let E : Finset (ZMod 7 × ZMod 7) :=
      Finset.univ.filter fun z => coeff z.1 = coeff z.2
    let Δ : Finset (ZMod 7 × ZMod 7) :=
      Finset.univ.image fun z : ZMod 7 => (z, z)
    let P : Finset (ZMod 7 × ZMod 7) :=
      {(v a, v b), (v b, v a), (v c, v d), (v d, v c)}
    have hΔcard : Δ.card = 7 := by
      dsimp only [Δ]
      rw [Finset.card_image_iff.mpr]
      · simp [ZMod.card]
      · intro x _ y _ hxy
        exact congrArg Prod.fst hxy
    have hPcard' : P.card = 4 := by simpa only [P] using hPcard
    have hΔP : Disjoint Δ P := by
      rw [Finset.disjoint_left]
      intro z hzΔ hzP
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hzΔ
      simp only [P, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hzP
      rcases hzP with h | h | h | h
      · exact hab_ne (h.1.symm.trans h.2)
      · exact hab_ne (h.2.symm.trans h.1)
      · exact hcd_ne (h.1.symm.trans h.2)
      · exact hcd_ne (h.2.symm.trans h.1)
    have hsub : Δ ∪ P ⊆ E := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzΔ | hzP
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hzΔ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hzP
        rcases hzP with rfl | rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcd⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcd.symm⟩
    have hEcard : 11 ≤ E.card := by
      calc
        11 = (Δ ∪ P).card := by
          rw [Finset.card_union_of_disjoint hΔP, hΔcard, hPcard']
        _ ≤ E.card := Finset.card_le_card hsub
    have hpartition : O.card + E.card = 49 := by
      have hpart :=
        Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (ZMod 7 × ZMod 7)))
          (p := fun z => coeff z.1 ≠ coeff z.2)
      simpa only [O, E, not_ne_iff, Finset.card_univ,
        Fintype.card_prod, ZMod.card] using hpart
    omega
  rcases hB with h₁₄ | h₀₃ | h₀₆ | h₃₆
  · rcases hC with h₂₅ | h₀₃ | h₀₆ | h₃₆
    · exact contra_of_two_pairs 1 4 2 5 h₁₄ h₂₅
        (by simp [v]) (by simp [v]) (by simp [v])
    · rcases hsecond₀₃ h₀₃ with h₀₆ | h₁₄'
      · exact contra_of_two_pairs 0 3 0 6 h₀₃ h₀₆
          (by simp [v]) (by simp [v]) (by simp [v])
      · exact contra_of_two_pairs 0 3 1 4 h₀₃ h₁₄'
          (by simp [v]) (by simp [v]) (by simp [v])
    · rcases hsecond₀₆ h₀₆ with h₀₃ | h₁₄'
      · exact contra_of_two_pairs 0 6 0 3 h₀₆ h₀₃
          (by simp [v]) (by simp [v]) (by simp [v])
      · exact contra_of_two_pairs 0 6 1 4 h₀₆ h₁₄'
          (by simp [v]) (by simp [v]) (by simp [v])
    · rcases hsecond₃₆ h₃₆ with h₃₀ | h₁₄'
      · exact contra_of_two_pairs 3 6 3 0 h₃₆ h₃₀
          (by simp [v]) (by simp [v]) (by simp [v])
      · exact contra_of_two_pairs 3 6 1 4 h₃₆ h₁₄'
          (by simp [v]) (by simp [v]) (by simp [v])
  · rcases hsecond₀₃ h₀₃ with h₀₆ | h₁₄
    · exact contra_of_two_pairs 0 3 0 6 h₀₃ h₀₆
        (by simp [v]) (by simp [v]) (by simp [v])
    · exact contra_of_two_pairs 0 3 1 4 h₀₃ h₁₄
        (by simp [v]) (by simp [v]) (by simp [v])
  · rcases hsecond₀₆ h₀₆ with h₀₃ | h₁₄
    · exact contra_of_two_pairs 0 6 0 3 h₀₆ h₀₃
        (by simp [v]) (by simp [v]) (by simp [v])
    · exact contra_of_two_pairs 0 6 1 4 h₀₆ h₁₄
        (by simp [v]) (by simp [v]) (by simp [v])
  · rcases hsecond₃₆ h₃₆ with h₃₀ | h₁₄
    · exact contra_of_two_pairs 3 6 3 0 h₃₆ h₃₀
        (by simp [v]) (by simp [v]) (by simp [v])
    · exact contra_of_two_pairs 3 6 1 4 h₃₆ h₁₄
        (by simp [v]) (by simp [v]) (by simp [v])

theorem seven_unequal_coefficient_pair_card_le_thirty_eight
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 7,
        IsCyclotomicExtension.zeta (7 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 7 r f).eval₂
            (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) = β)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4) :
    (Finset.univ.filter fun z : ZMod 7 × ZMod 7 =>
      Cassels.squarefreeCoeff (K := K) 7 m f z.1 ≠
        Cassels.squarefreeCoeff (K := K) 7 m f z.2).card ≤ 38 := by
  classical
  letI : IsGalois ℚ K :=
    IsCyclotomicExtension.isGalois {7 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 7 → K :=
    Cassels.squarefreeCoeff (K := K) 7 m f
  let moment : ZMod 7 → ZMod 7 → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g (coeff r - coeff s))‖ ^ 2
  have hnonneg (r s : ZMod 7) : 0 ≤ moment r s := by
    dsimp only [moment]
    positivity
  have hone (r s : ZMod 7) (hrs : coeff r ≠ coeff s) :
      1 ≤ moment r s := by
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f s))
      (sub_ne_zero.mpr hrs) ι
  have hroot (r s : ZMod 7) (hrs : coeff r ≠ coeff s)
      (hlt : moment r s < (3 : ℝ) / 2) :
      IsOfFinOrder (coeff r - coeff s) := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (7 * m)
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f s))
      (sub_ne_zero.mpr hrs) ι
    simpa only [moment, coeff, G] using hlt
  have htotal :
      12 * ((Fintype.card G : ℝ)⁻¹ *
          ∑ g : G, ‖ι (g β)‖ ^ 2) =
        ∑ r : ZMod 7, ∑ s : ZMod 7, moment r s := by
    have h :=
      Cassels.squarefree_absolute_moment_pairwise
        7 m hpm f hβ ι
    norm_num at h
    simpa only [moment, coeff, G, map_sub] using h
  have htotal_lt :
      (∑ r : ZMod 7, ∑ s : ZMod 7, moment r s) < 45 := by
    rw [← htotal]
    change (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4 at hM
    nlinarith
  simpa only [coeff] using
    unequal_coefficient_pair_card_le_thirty_eight
      coeff moment hnonneg hone hroot htotal_lt

end Submission.SmallSevenFull
