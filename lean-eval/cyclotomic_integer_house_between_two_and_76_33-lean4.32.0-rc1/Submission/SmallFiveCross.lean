import Submission.SmallFiveStable

namespace Submission.SmallFiveCross

open NumberField
open scoped ZMod

set_option maxHeartbeats 800000

private lemma zmod_five_neg_one : (-1 : ZMod 5) = 4 := by decide

private lemma zmod_five_neg_two : (-2 : ZMod 5) = 3 := by decide

private lemma zmod_five_one_ne_zero : (1 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_two_eq_one_add_one :
    (2 : ZMod 5) = 1 + 1 := by decide

private lemma zmod_five_four_eq_two_add_two :
    (4 : ZMod 5) = 2 + 2 := by decide

private lemma zmod_five_two_mul_two :
    (2 : ZMod 5) * 2 = 4 := by decide

lemma pairwise_moment_sum_of_two_cross_pairs
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (ι : K →+* ℂ) (coeff : ZMod 5 → K)
    (h₁ : coeff 2 = coeff 1) (h₂ : coeff 3 = coeff 4) :
    let G := K ≃ₐ[ℚ] K
    let moment : K → ℝ := fun x =>
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖ι (g x)‖ ^ 2
    ∑ r : ZMod 5, ∑ s : ZMod 5, moment (coeff r - coeff s) =
      4 * moment (coeff 1 - coeff 0) +
        4 * moment (coeff 4 - coeff 0) +
        8 * moment (coeff 1 - coeff 4) := by
  dsimp only
  let e : Fin 5 ≃ ZMod 5 := (ZMod.finEquiv 5).toEquiv
  have he (r : Fin 5) : e r = (r.val : ZMod 5) := by
    rw [← ZMod.natCast_zmod_val (e r)]
    rfl
  have hconvert :
      (∑ r : ZMod 5, ∑ s : ZMod 5,
          (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (coeff r - coeff s))‖ ^ 2) =
        ∑ r : Fin 5, ∑ s : Fin 5,
          (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K,
              ‖ι (g (coeff (r.val : ZMod 5) -
                coeff (s.val : ZMod 5)))‖ ^ 2 := by
    symm
    apply Fintype.sum_equiv e
    intro r
    apply Fintype.sum_equiv e
    intro s
    rw [he r, he s]
  rw [hconvert]
  norm_num [Fin.sum_univ_succ, h₁, h₂]
  have hsymm (x y : K) :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x) - ι (g y)‖ ^ 2 =
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g y) - ι (g x)‖ ^ 2 := by
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [show ι (g x) - ι (g y) = -(ι (g y) - ι (g x)) by ring,
      norm_neg]
  rw [hsymm (coeff 0) (coeff 1), hsymm (coeff 0) (coeff 4),
    hsymm (coeff 4) (coeff 1)]
  ring

lemma exists_squarefreeWeight_cross_skew
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) (φ : K →+* ℂ) :
    let weight : ZMod 5 → K :=
      Cassels.squarefreeWeight (K := K) 5 m
    ∃ q : ZMod 5, q ≠ 0 ∧
      let S := φ (weight q + weight (2 * q))
      S + star S = -1 ∧
        9 < Complex.normSq (S - star S) := by
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  let y : ℂ := φ (weight 1)
  have hse :
      (1 : ZMod 5) * Cassels.excludedPhase 5 m ≠ 0 :=
    mul_ne_zero zmod_five_one_ne_zero
      (Cassels.excludedPhase_ne_zero 5 m hpm)
  have hcop :
      ((1 : ZMod 5) * Cassels.excludedPhase 5 m).val.Coprime 5 := by
    apply Nat.Coprime.symm
    apply (show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr
    intro hdiv
    have hval :
        ((1 : ZMod 5) * Cassels.excludedPhase 5 m).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt _)
    exact hse ((ZMod.val_eq_zero _).mp hval)
  have hweight_primitive : IsPrimitiveRoot (weight 1) 5 := by
    dsimp only [weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [AddChar.zmodChar_apply]
    exact
      (Cassels.algebraicPhaseRoot_isPrimitive (K := K) 5 m).pow_of_coprime
        _ hcop
  have hy : IsPrimitiveRoot y 5 :=
    hweight_primitive.map_of_injective φ.injective
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hysum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  have hweight_add (r s : ZMod 5) :
      weight (r + s) = weight r * weight s := by
    dsimp only [weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [show (r + s) * Cassels.excludedPhase 5 m =
      r * Cassels.excludedPhase 5 m +
        s * Cassels.excludedPhase 5 m by ring,
      AddChar.map_add_eq_mul]
  have hweight_two : weight 2 = weight 1 ^ 2 := by
    rw [zmod_five_two_eq_one_add_one, hweight_add]
    ring
  have hweight_four : weight 4 = weight 1 ^ 4 := by
    rw [zmod_five_four_eq_two_add_two, hweight_add, hweight_two]
    ring
  have hstar_y : star y = y ^ 4 := by
    have hstar_inv :=
      TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder
        (RingHom.id ℂ) (hy.isOfFinOrder (by norm_num))
    have hy_ne : y ≠ 0 := hy.ne_zero (by norm_num)
    have hy_inv : y⁻¹ = y ^ 4 := by
      apply mul_right_cancel₀ hy_ne
      rw [inv_mul_cancel₀ hy_ne]
      calc
        1 = y ^ 5 := hy5.symm
        _ = y ^ 4 * y := by ring
    simpa only [RingHom.id_apply, hy_inv] using hstar_inv
  obtain ⟨S, hS, hSlarge⟩ :=
    SmallFiveStep.exists_primitive_five_skew_normSq_gt_nine hy
  rcases hS with rfl | rfl
  · refine ⟨1, zmod_five_one_ne_zero, ?_⟩
    have hmap :
        φ (weight (1 : ZMod 5) + weight (2 * (1 : ZMod 5))) =
          y + y ^ 2 := by
      simp only [mul_one, map_add, y]
      rw [hweight_two, map_pow]
    have hstar :
        star (y + y ^ 2) = y ^ 4 + y ^ 3 := by
      rw [star_add, star_pow, hstar_y]
      rw [show (y ^ 4) ^ 2 = y ^ 3 by
        calc
          (y ^ 4) ^ 2 = y ^ 5 * y ^ 3 := by ring
          _ = y ^ 3 := by rw [hy5, one_mul]]
    constructor
    · rw [hmap, hstar]
      linear_combination hysum
    · rwa [hmap]
  · refine ⟨2, zmod_five_two_ne_zero, ?_⟩
    have hmap :
        φ (weight (2 : ZMod 5) + weight (2 * (2 : ZMod 5))) =
          y ^ 2 + y ^ 4 := by
      rw [zmod_five_two_mul_two, map_add,
        hweight_two, hweight_four, map_pow, map_pow]
    have hstar :
        star (y ^ 2 + y ^ 4) = y ^ 3 + y := by
      rw [star_add, star_pow, star_pow, hstar_y]
      rw [show (y ^ 4) ^ 2 = y ^ 3 by
        calc
          (y ^ 4) ^ 2 = y ^ 5 * y ^ 3 := by ring
          _ = y ^ 3 := by rw [hy5, one_mul]]
      rw [show (y ^ 4) ^ 4 = y by
        calc
          (y ^ 4) ^ 4 = (y ^ 5) ^ 3 * y := by ring
          _ = y := by rw [hy5, one_pow, one_mul]]
    constructor
    · rw [hmap, hstar]
      linear_combination hysum
    · rwa [hmap]

lemma no_cross_five_phase_at_embedding
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m)
    {β d e : K}
    (hβ_upper : house β < (76 : ℝ) / 33)
    (hd_lower : d ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (he_lower : e ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hformula :
      let weight : ZMod 5 → K :=
        Cassels.squarefreeWeight (K := K) 5 m
      β = (weight 1 + weight 2) * d +
        (weight (-1) + weight (-2)) * e)
    (φ : K →+* ℂ)
    (hstar : φ e = star (φ d))
    (hd_normSq : 1 ≤ Complex.normSq (φ d))
    (hde_normSq : 1 ≤ Complex.normSq (φ d - star (φ d))) :
    False := by
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  change β = (weight 1 + weight 2) * d +
    (weight (-1) + weight (-2)) * e at hformula
  have hweight_neg (r : ZMod 5) : weight (-r) = (weight r)⁻¹ := by
    dsimp only [weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [show -r * Cassels.excludedPhase 5 m =
      -(r * Cassels.excludedPhase 5 m) by ring,
      AddChar.map_neg_eq_inv]
  have hweight_neg_map (r : ZMod 5) :
      φ (weight (-r)) = star (φ (weight r)) := by
    rw [hweight_neg, map_inv₀]
    simpa only [map_inv₀, weight] using
      (TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder φ
        (Cassels.squarefreeWeight_isOfFinOrder (K := K) 5 m r)).symm
  obtain ⟨q, hq, hSsum, hSskew⟩ :=
    exists_squarefreeWeight_cross_skew m hpm φ
  let S : ℂ := φ (weight q + weight (2 * q))
  have hphase_neg :
      φ (weight (-q) + weight (-(2 * q))) = star S := by
    dsimp only [S]
    rw [map_add, hweight_neg_map, hweight_neg_map, map_add, star_add]
  obtain ⟨g, hfix, hweight⟩ :=
    SquarefreeLinear.exists_fixing_aut_weight_dilate
      (K := K) 5 m hpm q hq
  obtain ⟨gneg, hfixneg, hweightneg⟩ :=
    SquarefreeLinear.exists_fixing_aut_weight_dilate
      (K := K) 5 m hpm (-q) (neg_ne_zero.mpr hq)
  have hmap :
      φ (g β) = S * φ d + star S * star (φ d) := by
    calc
      φ (g β) =
          φ (g ((weight 1 + weight 2) * d +
            (weight (-1) + weight (-2)) * e)) := by rw [hformula]
      _ = S * φ d + star S * star (φ d) := by
        simp only [map_add, map_mul]
        rw [hfix d hd_lower, hfix e he_lower, hweight 1, hweight 2,
          hweight (-1), hweight (-2), hstar]
        rw [show q * (1 : ZMod 5) = q by ring,
          show q * (2 : ZMod 5) = 2 * q by ring,
          show q * (-1 : ZMod 5) = -q by ring,
          show q * (-2 : ZMod 5) = -(2 * q) by ring]
        simp only [← map_add]
        change S * φ d +
          φ (weight (-q) + weight (-(2 * q))) * star (φ d) =
            S * φ d + star S * star (φ d)
        rw [hphase_neg]
  have hmapneg :
      φ (gneg β) = star S * φ d + S * star (φ d) := by
    calc
      φ (gneg β) =
          φ (gneg ((weight 1 + weight 2) * d +
            (weight (-1) + weight (-2)) * e)) := by rw [hformula]
      _ = star S * φ d + S * star (φ d) := by
        simp only [map_add, map_mul]
        rw [hfixneg d hd_lower, hfixneg e he_lower,
          hweightneg 1, hweightneg 2, hweightneg (-1),
          hweightneg (-2), hstar]
        rw [show (-q) * (1 : ZMod 5) = -q by ring,
          show (-q) * (2 : ZMod 5) = -(2 * q) by ring,
          show (-q) * (-1 : ZMod 5) = q by ring,
          show (-q) * (-2 : ZMod 5) = 2 * q by ring]
        simp only [← map_add]
        change φ (weight (-q) + weight (-(2 * q))) * φ d +
            S * star (φ d) =
          star S * φ d + S * star (φ d)
        rw [hphase_neg]
  have hnorm :=
    Helpers.embedding_norm_lt_of_house_lt hβ_upper (φ.comp g.toRingHom)
  have hnormneg :=
    Helpers.embedding_norm_lt_of_house_lt hβ_upper (φ.comp gneg.toRingHom)
  apply SmallFiveStep.fifth_cross_phase_contradiction
    hd_normSq hde_normSq hSsum hSskew
  · rwa [← hmap]
  · rwa [← hmapneg]

lemma no_two_cross_coefficient_pairs
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) (hm : LowerBudget.SmallConductorShape m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 5,
        IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 5 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (39 : ℝ) / 10)
    (h₂₁ : Cassels.squarefreeCoeff (K := K) 5 m f 2 =
      Cassels.squarefreeCoeff (K := K) 5 m f 1)
    (h₃₄ : Cassels.squarefreeCoeff (K := K) 5 m f 3 =
      Cassels.squarefreeCoeff (K := K) 5 m f 4)
    (h₁₀ : Cassels.squarefreeCoeff (K := K) 5 m f 1 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₄₀ : Cassels.squarefreeCoeff (K := K) 5 m f 4 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₁₄ : Cassels.squarefreeCoeff (K := K) 5 m f 1 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 4) :
    False := by
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {5 * m} ℚ K
  let coeff : ZMod 5 → K :=
    Cassels.squarefreeCoeff (K := K) 5 m f
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  let moment : K → ℝ := fun x =>
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2
  let d : K := coeff 1 - coeff 0
  let e : K := coeff 4 - coeff 0
  let δ : K := d - e
  have hd_int : IsIntegral ℤ d := by
    dsimp only [d, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 1).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0)
  have he_int : IsIntegral ℤ e := by
    dsimp only [e, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 4).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0)
  have hδ_int : IsIntegral ℤ δ := hd_int.sub he_int
  have hd_lower :
      d ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [d, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 1)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 0)
  have he_lower :
      e ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [e, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 4)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 0)
  have hδ_lower :
      δ ∈ Cassels.lowerCyclotomicField (K := K) 5 m :=
    sub_mem hd_lower he_lower
  have hd_ne : d ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₁₀)
  have he_ne : e ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₄₀)
  have hδ_ne : δ ≠ 0 := by
    intro hzero
    apply h₁₄
    dsimp only [δ, d, e, coeff] at hzero
    linear_combination hzero
  have hstar_coeff (φ : K →+* ℂ) :
      φ e = star (φ d) := by
    have hstar :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        5 m hpm f hβ hβ_real φ 1 0
    dsimp only [d, e, coeff]
    simpa only [zmod_five_neg_one, neg_zero] using hstar.symm
  have hweighted : ∑ r : ZMod 5, weight r * coeff r = β := by
    calc
      ∑ r : ZMod 5, weight r * coeff r =
          ∑ r : ZMod 5,
            IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r.val *
              Cassels.residueBlock 5 m f r := by
                apply Finset.sum_congr rfl
                intro r _
                exact Cassels.squarefreeWeight_mul_coeff 5 m f r
      _ = ∑ r ∈ Finset.range 5,
          IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
            (CyclotomicRepresentation.residuePart 5 r f).eval₂
              (algebraMap ℤ K)
              (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) := by
                rw [Cassels.sum_range_eq_sum_zmod]
                rfl
      _ = β := hβ
  have hfull :
      β = ∑ r : ZMod 5, weight r * (coeff r - coeff 0) := by
    calc
      β = ∑ r : ZMod 5, weight r * coeff r := hweighted.symm
      _ = ∑ r : ZMod 5, weight r * (coeff r - coeff 0) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul,
          Cassels.sum_squarefreeWeight_eq_zero (K := K) 5 m hpm,
          zero_mul, sub_zero]
  let ez : Fin 5 ≃ ZMod 5 := (ZMod.finEquiv 5).toEquiv
  have hez (r : Fin 5) : ez r = (r.val : ZMod 5) := by
    rw [← ZMod.natCast_zmod_val (ez r)]
    rfl
  have hconvert :
      (∑ r : ZMod 5, weight r * (coeff r - coeff 0)) =
        ∑ r : Fin 5,
          weight (r.val : ZMod 5) *
            (coeff (r.val : ZMod 5) - coeff 0) := by
    symm
    apply Fintype.sum_equiv ez
    intro r
    rw [hez r]
  have hformula :
      β = (weight 1 + weight 2) * d +
        (weight (-1) + weight (-2)) * e := by
    rw [hfull, hconvert, zmod_five_neg_one, zmod_five_neg_two]
    norm_num [Fin.sum_univ_succ, h₂₁, h₃₄, d, e, coeff]
    ring
  have hpair :
      (∑ r : ZMod 5, ∑ s : ZMod 5, moment (coeff r - coeff s)) =
        4 * moment d + 4 * moment e + 8 * moment δ := by
    have h := pairwise_moment_sum_of_two_cross_pairs ι coeff
      (by simpa only [coeff] using h₂₁)
      (by simpa only [coeff] using h₃₄)
    dsimp only at h
    have hδ : coeff 1 - coeff 4 = δ := by
      dsimp only [δ, d, e]
      ring
    simpa only [moment, d, e, hδ, coeff] using h
  have he_moment : moment e = moment d := by
    have h :=
      Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
        5 m hpm f hβ hβ_real ι 1 0
    simpa only [zmod_five_neg_one, neg_zero, moment, d, e, coeff] using h
  have htotal :=
    Cassels.squarefree_absolute_moment_pairwise 5 m hpm f hβ ι
  have hmoment_budget : moment d + moment δ < (39 : ℝ) / 10 := by
    change 2 * ((5 : ℝ) - 1) *
        ((Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2) =
      ∑ r : ZMod 5, ∑ s : ZMod 5,
        moment (coeff r - coeff s) at htotal
    rw [hpair, he_moment] at htotal
    nlinarith
  obtain ⟨a, ha⟩ :=
    LowerBudget.integralMoment_of_mem_lower 5 m hm
      hd_int hd_lower ι
  obtain ⟨t, ht⟩ :=
    LowerBudget.integralMoment_of_mem_lower 5 m hm
      hδ_int hδ_lower ι
  change moment d = (a : ℝ) at ha
  change moment δ = (t : ℝ) at ht
  have ha_one_real : (1 : ℝ) ≤ moment d := by
    dsimp only [moment]
    exact OrbitMoments.one_le_absolute_second_moment hd_int hd_ne ι
  have ht_one_real : (1 : ℝ) ≤ moment δ := by
    dsimp only [moment]
    exact OrbitMoments.one_le_absolute_second_moment hδ_int hδ_ne ι
  have ha_one : (1 : ℤ) ≤ a := by
    rw [ha] at ha_one_real
    exact_mod_cast ha_one_real
  have ht_one : (1 : ℤ) ≤ t := by
    rw [ht] at ht_one_real
    exact_mod_cast ht_one_real
  have hat_lt : a + t < (4 : ℤ) := by
    exact_mod_cast (show (a : ℝ) + (t : ℝ) < 4 by
      rw [← ha, ← ht]
      linarith)
  have hcases : a = 1 ∨ t = 1 := by omega
  have hd_root (ha_one : a = 1) : IsOfFinOrder d := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hd_int hd_ne ι
    rw [← show moment d =
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g d)‖ ^ 2 from rfl,
      ha, ha_one]
    norm_num
  have hδ_root (ht_one : t = 1) : IsOfFinOrder δ := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hδ_int hδ_ne ι
    rw [← show moment δ =
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g δ)‖ ^ 2 from rfl,
      ht, ht_one]
    norm_num
  have hnormSq_of_one_le {z : ℂ} (hz : 1 ≤ ‖z‖) :
      1 ≤ Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  rcases hcases with ha_one | ht_one
  · have hδ_oi_ne : (⟨δ, hδ_int⟩ : 𝓞 K) ≠ 0 := by
      intro hzero
      apply hδ_ne
      exact congrArg (fun x : 𝓞 K => (x : K)) hzero
    obtain ⟨φ, hφ⟩ :=
      NumberField.exists_conjugate_one_le_norm (K := K) hδ_oi_ne
    have hd_norm : ‖φ d‖ = 1 :=
      RootGeometry.embedding_norm_eq_one_of_isOfFinOrder φ (hd_root ha_one)
    have hd_normSq : Complex.normSq (φ d) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hd_norm]
      norm_num
    have hskew :
        φ d - star (φ d) = φ δ := by
      rw [← hstar_coeff φ, ← map_sub]
    apply no_cross_five_phase_at_embedding
      m hpm hβ_upper hd_lower he_lower hformula φ
        (hstar_coeff φ) hd_normSq.ge
    rw [hskew]
    exact hnormSq_of_one_le hφ
  · have hd_oi_ne : (⟨d, hd_int⟩ : 𝓞 K) ≠ 0 := by
      intro hzero
      apply hd_ne
      exact congrArg (fun x : 𝓞 K => (x : K)) hzero
    obtain ⟨φ, hφ⟩ :=
      NumberField.exists_conjugate_one_le_norm (K := K) hd_oi_ne
    have hδ_norm : ‖φ δ‖ = 1 :=
      RootGeometry.embedding_norm_eq_one_of_isOfFinOrder φ (hδ_root ht_one)
    have hδ_normSq : Complex.normSq (φ δ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hδ_norm]
      norm_num
    have hskew :
        φ d - star (φ d) = φ δ := by
      rw [← hstar_coeff φ, ← map_sub]
    apply no_cross_five_phase_at_embedding
      m hpm hβ_upper hd_lower he_lower hformula φ
        (hstar_coeff φ) (hnormSq_of_one_le hφ)
    rw [hskew, hδ_normSq]

end Submission.SmallFiveCross
