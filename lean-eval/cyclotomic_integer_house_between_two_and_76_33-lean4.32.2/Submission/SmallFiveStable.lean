import Submission.SmallFiveStep
import Submission.SquarefreeLinear

namespace Submission.SmallFiveStable

open NumberField
open scoped ZMod

set_option maxHeartbeats 800000

private lemma zmod_five_neg_one : (-1 : ZMod 5) = 4 := by decide

private lemma zmod_five_neg_two : (-2 : ZMod 5) = 3 := by decide

private lemma zmod_five_one_ne_zero : (1 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide

lemma pairwise_moment_sum_of_two_stable_pairs
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (ι : K →+* ℂ) (coeff : ZMod 5 → K)
    (h₁ : coeff 4 = coeff 1) (h₂ : coeff 3 = coeff 2) :
    let G := K ≃ₐ[ℚ] K
    let moment : K → ℝ := fun x =>
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖ι (g x)‖ ^ 2
    ∑ r : ZMod 5, ∑ s : ZMod 5, moment (coeff r - coeff s) =
      4 * moment (coeff 1 - coeff 0) +
        4 * moment (coeff 2 - coeff 0) +
        8 * moment (coeff 1 - coeff 2) := by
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
  rw [hsymm (coeff 0) (coeff 1), hsymm (coeff 0) (coeff 2),
    hsymm (coeff 2) (coeff 1)]
  ring

lemma stable_pair_integer_cases
    (a b t : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hbudget : a + b + 2 * t ≤ 7) :
    (t = 1 ∧ (a = 1 ∨ b = 1)) ∨
      (t = 1 ∧ 2 ≤ a ∧ 2 ≤ b ∧ (a = 2 ∨ b = 2)) ∨
      (t = 2 ∧
        ((a = 1 ∧ (b = 1 ∨ b = 2)) ∨
          (b = 1 ∧ (a = 1 ∨ a = 2)))) := by
  omega

lemma exists_five_phase_pair_re_le_neg_three_halves
    {ω : ℂ} (hω : IsPrimitiveRoot ω 5)
    (r : ZMod 5) (hr : r ≠ 0) :
    ∃ q : ZMod 5, q ≠ 0 ∧
      (PhaseFour.pair hω r 1 q).re ≤ -(3 : ℝ) / 2 := by
  let χ : AddChar (ZMod 5) ℂ :=
    AddChar.zmodChar 5 hω.pow_eq_one
  let y : ℂ := χ (-r)
  have hnegr : -r ≠ 0 := neg_ne_zero.mpr hr
  have hcop : (-r).val.Coprime 5 := by
    apply Nat.Coprime.symm
    apply (show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr
    intro hdiv
    have hval : (-r).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt _)
    exact hnegr ((ZMod.val_eq_zero _).mp hval)
  have hy : IsPrimitiveRoot y 5 := by
    dsimp only [y, χ]
    rw [AddChar.zmodChar_apply]
    exact hω.pow_of_coprime (-r).val hcop
  have hstar_y : star y = y ^ 4 := by
    have hstar_inv :=
      TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder
        (RingHom.id ℂ) (hy.isOfFinOrder (by norm_num))
    have hy_ne : y ≠ 0 := hy.ne_zero (by norm_num)
    have hy_inv : y⁻¹ = y ^ 4 := by
      apply (mul_right_cancel₀ hy_ne)
      rw [inv_mul_cancel₀ hy_ne]
      calc
        1 = y ^ 5 := hy.pow_eq_one.symm
        _ = y ^ 4 * y := by ring
    simpa only [RingHom.id_apply, hy_inv] using hstar_inv
  have hχstar : star (χ (-r)) = χ r := by
    change (starRingEnd ℂ)
        (AddChar.zmodChar 5 hω.pow_eq_one (-r)) =
      AddChar.zmodChar 5 hω.pow_eq_one r
    rw [PeriodEnergy.star_zmodChar hω]
    congr 1
    ring
  obtain ⟨S, hS, hSle⟩ :=
    SmallFiveStep.exists_primitive_five_trace_le_neg_three_halves hy
  rcases hS with rfl | rfl
  · refine ⟨1, by decide, ?_⟩
    have hpair :
        PhaseFour.pair hω r 1 1 = y + y ^ 4 := by
      calc
        PhaseFour.pair hω r 1 1 =
            χ (-r) + star (χ (-r)) := by
              simp only [PhaseFour.pair, PhaseFour.phase, mul_one, star_one,
                χ]
              congr 1
              simpa only [neg_neg] using hχstar.symm
        _ = y + y ^ 4 := by rw [hstar_y]
    rwa [hpair]
  · refine ⟨2, by decide, ?_⟩
    have hpair :
        PhaseFour.pair hω r 1 2 = y ^ 2 + y ^ 3 := by
      have hχleft :
          χ (-(r * 2)) = χ (-r) ^ 2 := by
        rw [show -(r * 2) = -r + -r by ring,
          AddChar.map_add_eq_mul]
        ring
      have hχright :
          χ (-(-r * 2)) = star (χ (-r) ^ 2) := by
        rw [star_pow, hχstar]
        rw [pow_two, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      calc
        PhaseFour.pair hω r 1 2 =
            χ (-r) ^ 2 + star (χ (-r) ^ 2) := by
              simp only [PhaseFour.pair, PhaseFour.phase, mul_one, star_one,
                χ]
              rw [hχleft, hχright]
        _ = y ^ 2 + y ^ 3 := by
          dsimp only [y]
          rw [star_pow, hstar_y]
          rw [show (y ^ 4) ^ 2 = y ^ 3 by
            calc
              (y ^ 4) ^ 2 = y ^ 5 * y ^ 3 := by ring
              _ = y ^ 3 := by rw [hy.pow_eq_one, one_mul]]
    rwa [hpair]

lemma exists_squarefreeWeight_pair_re_le_neg_eight_fifths
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) (φ : K →+* ℂ)
    (s : ZMod 5) (hs : s ≠ 0) :
    ∃ q : ZMod 5, q ≠ 0 ∧
      (φ (Cassels.squarefreeWeight (K := K) 5 m (q * s) +
        Cassels.squarefreeWeight (K := K) 5 m (q * (-s)))).re ≤
          -(8 : ℝ) / 5 := by
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  let y : ℂ := φ (weight s)
  have hse : s * Cassels.excludedPhase 5 m ≠ 0 :=
    mul_ne_zero hs (Cassels.excludedPhase_ne_zero 5 m hpm)
  have hcop :
      (s * Cassels.excludedPhase 5 m).val.Coprime 5 := by
    apply Nat.Coprime.symm
    apply (show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr
    intro hdiv
    have hval : (s * Cassels.excludedPhase 5 m).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt _)
    exact hse ((ZMod.val_eq_zero _).mp hval)
  have hweight_primitive : IsPrimitiveRoot (weight s) 5 := by
    dsimp only [weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [AddChar.zmodChar_apply]
    exact
      (Cassels.algebraicPhaseRoot_isPrimitive (K := K) 5 m).pow_of_coprime
        _ hcop
  have hy : IsPrimitiveRoot y 5 :=
    hweight_primitive.map_of_injective φ.injective
  have hweight_neg (r : ZMod 5) : weight (-r) = (weight r)⁻¹ := by
    dsimp only [weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [show -r * Cassels.excludedPhase 5 m =
      -(r * Cassels.excludedPhase 5 m) by ring,
      AddChar.map_neg_eq_inv]
  have hweight_two :
      weight (2 * s) = (weight s) ^ 2 := by
    rw [show (2 : ZMod 5) * s = s + s by ring]
    dsimp only [weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [show (s + s) * Cassels.excludedPhase 5 m =
      s * Cassels.excludedPhase 5 m +
        s * Cassels.excludedPhase 5 m by ring,
      AddChar.map_add_eq_mul]
    ring
  have hstar_y : star y = y ^ 4 := by
    have hstar_inv :=
      TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder
        (RingHom.id ℂ) (hy.isOfFinOrder (by norm_num))
    have hy_ne : y ≠ 0 := hy.ne_zero (by norm_num)
    have hy_inv : y⁻¹ = y ^ 4 := by
      apply (mul_right_cancel₀ hy_ne)
      rw [inv_mul_cancel₀ hy_ne]
      calc
        1 = y ^ 5 := hy.pow_eq_one.symm
        _ = y ^ 4 * y := by ring
    simpa only [RingHom.id_apply, hy_inv] using hstar_inv
  obtain ⟨S, hS, hSle⟩ :=
    SmallFiveStep.exists_primitive_five_trace_le_neg_eight_fifths hy
  rcases hS with rfl | rfl
  · refine ⟨1, by norm_num, ?_⟩
    have hneg_map :
        φ (weight (-s)) = star y := by
      rw [hweight_neg, map_inv₀]
      have hstar_inv :=
        TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder
          (RingHom.id ℂ) (hy.isOfFinOrder (by norm_num))
      simpa only [RingHom.id_apply] using hstar_inv.symm
    have hpair :
        φ (weight ((1 : ZMod 5) * s) +
          weight ((1 : ZMod 5) * (-s))) = y + y ^ 4 := by
      simp only [one_mul, map_add, y]
      rw [hneg_map, hstar_y]
    rwa [hpair]
  · refine ⟨(2 : ZMod 5),
      (ZMod.natCast_eq_zero_iff 2 5).not.mpr (by norm_num), ?_⟩
    have hneg_two :
        weight ((2 : ZMod 5) * (-s)) = (weight (2 * s))⁻¹ := by
      rw [show (2 : ZMod 5) * (-s) = -(2 * s) by ring,
        hweight_neg]
    have hneg_map :
        φ (weight ((2 : ZMod 5) * (-s))) = star (y ^ 2) := by
      rw [hneg_two, map_inv₀, hweight_two, map_pow]
      have hy2_order : IsOfFinOrder (y ^ 2) :=
        (hy.isOfFinOrder (by norm_num)).pow
      have hstar_inv :=
        TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder
          (RingHom.id ℂ) hy2_order
      simpa only [RingHom.id_apply] using hstar_inv.symm
    have hpair :
        φ (weight ((2 : ZMod 5) * s) +
          weight ((2 : ZMod 5) * (-s))) = y ^ 2 + y ^ 3 := by
      rw [map_add, hweight_two, map_pow, hneg_map, star_pow, hstar_y]
      rw [show (y ^ 4) ^ 2 = y ^ 3 by
        calc
          (y ^ 4) ^ 2 = y ^ 5 * y ^ 3 := by ring
          _ = y ^ 3 := by rw [hy.pow_eq_one, one_mul]]
    rwa [hpair]

lemma exists_squarefreeWeight_pair_re_le_neg_three_halves
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) (φ : K →+* ℂ)
    (s : ZMod 5) (hs : s ≠ 0) :
    ∃ q : ZMod 5, q ≠ 0 ∧
      (φ (Cassels.squarefreeWeight (K := K) 5 m (q * s) +
        Cassels.squarefreeWeight (K := K) 5 m (q * (-s)))).re ≤
          -(3 : ℝ) / 2 := by
  obtain ⟨q, hq, hqbound⟩ :=
    exists_squarefreeWeight_pair_re_le_neg_eight_fifths
      m hpm φ s hs
  exact ⟨q, hq, by linarith⟩

lemma no_stable_five_phase_exception
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) (hm : LowerBudget.SmallConductorShape m)
    {β x δ : K}
    (hβ_upper : house β < (76 : ℝ) / 33)
    (hx_int : IsIntegral ℤ x)
    (hx_lower : x ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hx_real : x ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hx_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 = 2)
    (s : ZMod 5) (hs : s ≠ 0)
    (hδ : δ = 1 ∨ δ = -1)
    (hformula :
      β = -x +
        (Cassels.squarefreeWeight (K := K) 5 m s +
          Cassels.squarefreeWeight (K := K) 5 m (-s)) * δ) :
    False := by
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  rcases hδ with rfl | rfl
  · have hxneg_moment :
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (-x))‖ ^ 2 = 2 := by
      simpa only [map_neg, norm_neg] using hx_moment
    have hxneg_budget : TwoPower.HasRootListBudget (-x) 2 := by
      have hbudget := LowerBudget.rootListBudget_of_mem_lower
        5 m hm hx_int.neg (neg_mem hx_lower) ι
          (show
            (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
                ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (-x))‖ ^ 2 < 4 by
            rw [hxneg_moment]
            norm_num)
      simpa only [hxneg_moment] using hbudget
    apply SmallOddSquarefree.no_real_rootListBudget_two_of_all_embeddings_gt_neg_five_sixths
      (5 * m) hx_int.neg (neg_mem hx_real) ι hxneg_budget hxneg_moment
    intro φ
    obtain ⟨q, hq, hphase⟩ :=
      exists_squarefreeWeight_pair_re_le_neg_three_halves
        m hpm φ s hs
    obtain ⟨g, hfix, hweight⟩ :=
      SquarefreeLinear.exists_fixing_aut_weight_dilate
        (K := K) 5 m hpm q hq
    have hmap :
        φ (g β) =
          -φ x +
            φ (weight (q * s) + weight (q * (-s))) := by
      calc
        φ (g β) =
            φ (g (-x + (weight s + weight (-s)) * 1)) := by
              rw [hformula]
        _ = -φ x +
            φ (weight (q * s) + weight (q * (-s))) := by
              dsimp only [weight]
              simp only [map_add, map_neg, mul_one]
              rw [hfix x hx_lower, hweight s, hweight (-s)]
    have hnorm := Helpers.embedding_norm_lt_of_house_lt hβ_upper
      (φ.comp g.toRingHom)
    have habs :
        |(φ (g β)).re| < (76 : ℝ) / 33 :=
      (Complex.abs_re_le_norm (φ (g β))).trans_lt hnorm
    have hre := (abs_lt.mp habs).1
    have hmap_re := congrArg Complex.re hmap
    dsimp only [weight] at hphase hmap_re
    simp only [Complex.add_re, Complex.neg_re] at hmap_re
    simp only [map_neg, Complex.neg_re]
    linarith
  · have hx_budget : TwoPower.HasRootListBudget x 2 := by
      have hbudget := LowerBudget.rootListBudget_of_mem_lower
        5 m hm hx_int hx_lower ι
          (show
            (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
                ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 < 4 by
            rw [hx_moment]
            norm_num)
      simpa only [hx_moment] using hbudget
    apply SmallOddSquarefree.no_real_rootListBudget_two_of_all_embeddings_gt_neg_five_sixths
      (5 * m) hx_int hx_real ι hx_budget hx_moment
    intro φ
    obtain ⟨q, hq, hphase⟩ :=
      exists_squarefreeWeight_pair_re_le_neg_three_halves
        m hpm φ s hs
    obtain ⟨g, hfix, hweight⟩ :=
      SquarefreeLinear.exists_fixing_aut_weight_dilate
        (K := K) 5 m hpm q hq
    have hmap :
        φ (g β) =
          -φ x -
            φ (weight (q * s) + weight (q * (-s))) := by
      calc
        φ (g β) =
            φ (g (-x + (weight s + weight (-s)) * (-1))) := by
              rw [hformula]
        _ = -φ x -
            φ (weight (q * s) + weight (q * (-s))) := by
              dsimp only [weight]
              simp only [map_add, map_neg, map_mul, map_one]
              rw [hfix x hx_lower, hweight s, hweight (-s)]
              ring
    have hnorm := Helpers.embedding_norm_lt_of_house_lt hβ_upper
      (φ.comp g.toRingHom)
    have habs :
        |(φ (g β)).re| < (76 : ℝ) / 33 :=
      (Complex.abs_re_le_norm (φ (g β))).trans_lt hnorm
    have hre := (abs_lt.mp habs).2
    have hmap_re := congrArg Complex.re hmap
    dsimp only [weight] at hphase hmap_re
    simp only [Complex.sub_re, Complex.neg_re] at hmap_re
    linarith

lemma no_stable_five_phase_multiplier_exception
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) (hm : LowerBudget.SmallConductorShape m)
    {β x δ : K}
    (hβ_upper : house β < (76 : ℝ) / 33)
    (hx_int : IsIntegral ℤ x)
    (hx_lower : x ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hx_real : x ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hx_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 = 2)
    (s : ZMod 5) (hs : s ≠ 0)
    (hδ : δ = 1 ∨ δ = -1)
    (hformula :
      β = -δ +
        (Cassels.squarefreeWeight (K := K) 5 m s +
          Cassels.squarefreeWeight (K := K) 5 m (-s)) * x) :
    False := by
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  rcases hδ with rfl | rfl
  · have hxneg_moment :
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (-x))‖ ^ 2 = 2 := by
      simpa only [map_neg, norm_neg] using hx_moment
    have hxneg_budget : TwoPower.HasRootListBudget (-x) 2 := by
      have hbudget := LowerBudget.rootListBudget_of_mem_lower
        5 m hm hx_int.neg (neg_mem hx_lower) ι
          (show
            (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
                ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (-x))‖ ^ 2 < 4 by
            rw [hxneg_moment]
            norm_num)
      simpa only [hxneg_moment] using hbudget
    apply SmallOddSquarefree.no_real_rootListBudget_two_of_all_embeddings_gt_neg_five_sixths
      (5 * m) hx_int.neg (neg_mem hx_real) ι hxneg_budget hxneg_moment
    intro φ
    obtain ⟨q, hq, hphase⟩ :=
      exists_squarefreeWeight_pair_re_le_neg_eight_fifths
        m hpm φ s hs
    obtain ⟨g, hfix, hweight⟩ :=
      SquarefreeLinear.exists_fixing_aut_weight_dilate
        (K := K) 5 m hpm q hq
    have hmap :
        φ (g β) =
          -1 +
            φ (weight (q * s) + weight (q * (-s))) * φ x := by
      calc
        φ (g β) =
            φ (g (-(1 : K) + (weight s + weight (-s)) * x)) := by
              rw [hformula]
        _ = -1 +
            φ (weight (q * s) + weight (q * (-s))) * φ x := by
              dsimp only [weight]
              simp only [map_add, map_neg, map_one, map_mul]
              rw [hfix x hx_lower, hweight s, hweight (-s)]
    have hnorm := Helpers.embedding_norm_lt_of_house_lt hβ_upper
      (φ.comp g.toRingHom)
    have habs :
        |(φ (g β)).re| < (76 : ℝ) / 33 :=
      (Complex.abs_re_le_norm (φ (g β))).trans_lt hnorm
    have hre := (abs_lt.mp habs).1
    have hmap_re := congrArg Complex.re hmap
    dsimp only [weight] at hphase hmap_re
    simp only [Complex.add_re, Complex.neg_re, Complex.one_re,
      Complex.mul_re] at hmap_re
    have hxim :
        (φ x).im = 0 :=
      Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hx_real φ
    simp only [hxim, mul_zero, sub_zero] at hmap_re
    simp only [map_neg, Complex.neg_re]
    by_contra hxbound
    push Not at hxbound
    have hxnonneg : 0 ≤ (φ x).re := by linarith
    have hprod :=
      mul_le_mul_of_nonneg_right hphase hxnonneg
    nlinarith
  · have hx_budget : TwoPower.HasRootListBudget x 2 := by
      have hbudget := LowerBudget.rootListBudget_of_mem_lower
        5 m hm hx_int hx_lower ι
          (show
            (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
                ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 < 4 by
            rw [hx_moment]
            norm_num)
      simpa only [hx_moment] using hbudget
    apply SmallOddSquarefree.no_real_rootListBudget_two_of_all_embeddings_gt_neg_five_sixths
      (5 * m) hx_int hx_real ι hx_budget hx_moment
    intro φ
    obtain ⟨q, hq, hphase⟩ :=
      exists_squarefreeWeight_pair_re_le_neg_eight_fifths
        m hpm φ s hs
    obtain ⟨g, hfix, hweight⟩ :=
      SquarefreeLinear.exists_fixing_aut_weight_dilate
        (K := K) 5 m hpm q hq
    have hmap :
        φ (g β) =
          1 +
            φ (weight (q * s) + weight (q * (-s))) * φ x := by
      calc
        φ (g β) =
            φ (g (-(-1 : K) + (weight s + weight (-s)) * x)) := by
              rw [hformula]
        _ = 1 +
            φ (weight (q * s) + weight (q * (-s))) * φ x := by
              dsimp only [weight]
              simp only [map_add, map_one, neg_neg, map_mul]
              rw [hfix x hx_lower, hweight s, hweight (-s)]
    have hnorm := Helpers.embedding_norm_lt_of_house_lt hβ_upper
      (φ.comp g.toRingHom)
    have habs :
        |(φ (g β)).re| < (76 : ℝ) / 33 :=
      (Complex.abs_re_le_norm (φ (g β))).trans_lt hnorm
    have hre := (abs_lt.mp habs).2
    have hmap_re := congrArg Complex.re hmap
    dsimp only [weight] at hphase hmap_re
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re] at hmap_re
    have hxim :
        (φ x).im = 0 :=
      Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hx_real φ
    simp only [hxim, mul_zero, sub_zero] at hmap_re
    by_contra hxbound
    push Not at hxbound
    have hxnonpos : (φ x).re ≤ 0 := by linarith
    have hprod :=
      mul_le_mul_of_nonpos_right hphase hxnonpos
    nlinarith

lemma five_conclusion_of_stable_three_roots
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) {β x y : K}
    (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (s : ZMod 5)
    (hformula :
      β = -x +
        (Cassels.squarefreeWeight (K := K) 5 m s +
          Cassels.squarefreeWeight (K := K) 5 m (-s)) * y) :
    β ∈ Cassels.lowerCyclotomicField (K := K) 5 m ∨
      house β ≤ 2 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  apply SmallOddSquarefree.five_conclusion_of_root_list_budget
    m hpm hβ_int hβ_real hβ_bounds
      (M := 3)
  · refine ⟨[-x,
      Cassels.squarefreeWeight (K := K) 5 m s * y,
    Cassels.squarefreeWeight (K := K) 5 m (-s) * y], ?_, ?_, ?_⟩
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · simpa only [neg_one_mul] using Cassels.finOrder_neg_one.mul hx
      · exact
          (Cassels.squarefreeWeight_isOfFinOrder (K := K) 5 m s).mul hy
      · exact
          (Cassels.squarefreeWeight_isOfFinOrder (K := K) 5 m (-s)).mul hy
    · simp only [List.sum_cons, List.sum_nil, add_zero]
      rw [hformula]
      ring
    · norm_num
  · norm_num

lemma five_squarefreeWeight_pair_sum
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) :
    let weight : ZMod 5 → K :=
      Cassels.squarefreeWeight (K := K) 5 m
    (weight 1 + weight (-1)) + (weight 2 + weight (-2)) = -1 := by
  dsimp only
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  have htotal : ∑ r : ZMod 5, weight r = 0 := by
    simpa only [weight] using
      Cassels.sum_squarefreeWeight_eq_zero (K := K) 5 m hpm
  let e : Fin 5 ≃ ZMod 5 := (ZMod.finEquiv 5).toEquiv
  have he (r : Fin 5) : e r = (r.val : ZMod 5) := by
    rw [← ZMod.natCast_zmod_val (e r)]
    rfl
  have hconvert :
      (∑ r : ZMod 5, weight r) =
        ∑ r : Fin 5, weight (r.val : ZMod 5) := by
    symm
    apply Fintype.sum_equiv e
    intro r
    rw [he r]
  have hzero : weight 0 = 1 := by
    simp [weight, Cassels.squarefreeWeight]
  rw [hconvert] at htotal
  norm_num [Fin.sum_univ_succ, hzero] at htotal
  change (weight 1 + weight (-1)) + (weight 2 + weight (-2)) = -1
  rw [zmod_five_neg_one, zmod_five_neg_two]
  linear_combination htotal

lemma five_conclusion_of_stable_pair_integer_cases
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) (hm : LowerBudget.SmallConductorShape m)
    {β d₁ d₂ : K}
    (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hd₁_int : IsIntegral ℤ d₁) (hd₂_int : IsIntegral ℤ d₂)
    (hd₁_lower : d₁ ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hd₂_lower : d₂ ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hd₁_real : d₁ ∈ NumberField.maximalRealSubfield K)
    (hd₂_real : d₂ ∈ NumberField.maximalRealSubfield K)
    (hd₁_ne : d₁ ≠ 0) (hd₂_ne : d₂ ≠ 0) (hd₁₂_ne : d₁ ≠ d₂)
    (a b t : ℤ)
    (ha_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g d₁)‖ ^ 2 = a)
    (hb_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g d₂)‖ ^ 2 = b)
    (ht_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (d₁ - d₂))‖ ^ 2 = t)
    (hcases :
      (t = 1 ∧ (a = 1 ∨ b = 1)) ∨
        (t = 1 ∧ 2 ≤ a ∧ 2 ≤ b ∧ (a = 2 ∨ b = 2)) ∨
        (t = 2 ∧
          ((a = 1 ∧ (b = 1 ∨ b = 2)) ∨
            (b = 1 ∧ (a = 1 ∨ a = 2)))))
    (hformula :
      let weight : ZMod 5 → K :=
        Cassels.squarefreeWeight (K := K) 5 m
      β = (weight 1 + weight (-1)) * d₁ +
        (weight 2 + weight (-2)) * d₂) :
    β ∈ Cassels.lowerCyclotomicField (K := K) 5 m ∨
      house β ≤ 2 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {5 * m} ℚ K
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  change β = (weight 1 + weight (-1)) * d₁ +
    (weight 2 + weight (-2)) * d₂ at hformula
  have hweight_sum :
      (weight 1 + weight (-1)) + (weight 2 + weight (-2)) = -1 := by
    simpa only [weight] using five_squarefreeWeight_pair_sum m hpm
  have hformula₁ :
      β = -d₁ + (weight 2 + weight (-2)) * (d₂ - d₁) := by
    rw [hformula]
    linear_combination d₁ * hweight_sum
  have hformula₂ :
      β = -d₂ + (weight 1 + weight (-1)) * (d₁ - d₂) := by
    rw [hformula]
    linear_combination d₂ * hweight_sum
  have hδ_int : IsIntegral ℤ (d₂ - d₁) := hd₂_int.sub hd₁_int
  have hε_int : IsIntegral ℤ (d₁ - d₂) := hd₁_int.sub hd₂_int
  have hδ_lower :
      d₂ - d₁ ∈ Cassels.lowerCyclotomicField (K := K) 5 m :=
    sub_mem hd₂_lower hd₁_lower
  have hε_lower :
      d₁ - d₂ ∈ Cassels.lowerCyclotomicField (K := K) 5 m :=
    sub_mem hd₁_lower hd₂_lower
  have hδ_real : d₂ - d₁ ∈ NumberField.maximalRealSubfield K :=
    sub_mem hd₂_real hd₁_real
  have hε_real : d₁ - d₂ ∈ NumberField.maximalRealSubfield K :=
    sub_mem hd₁_real hd₂_real
  have hδ_ne : d₂ - d₁ ≠ 0 := sub_ne_zero.mpr hd₁₂_ne.symm
  have hε_ne : d₁ - d₂ ≠ 0 := sub_ne_zero.mpr hd₁₂_ne
  have hδ_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (d₂ - d₁))‖ ^ 2 = t := by
    rw [show d₂ - d₁ = -(d₁ - d₂) by ring]
    simpa only [map_neg, norm_neg] using ht_moment
  have hd₁_root (ha : a = 1) : IsOfFinOrder d₁ := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hd₁_int hd₁_ne ι
    rw [ha_moment, ha]
    norm_num
  have hd₂_root (hb : b = 1) : IsOfFinOrder d₂ := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hd₂_int hd₂_ne ι
    rw [hb_moment, hb]
    norm_num
  have hδ_root (ht : t = 1) : IsOfFinOrder (d₂ - d₁) := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hδ_int hδ_ne ι
    rw [hδ_moment, ht]
    norm_num
  have hε_root (ht : t = 1) : IsOfFinOrder (d₁ - d₂) := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hε_int hε_ne ι
    rw [ht_moment, ht]
    norm_num
  have hboth_one_false (ha : a = 1) (hb : b = 1) (ht : t = 2) :
      False := by
    rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
        hd₁_real (hd₁_root ha) ι with hd₁ | hd₁
    · rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
          hd₂_real (hd₂_root hb) ι with hd₂ | hd₂
      · exact hd₁₂_ne (hd₁.trans hd₂.symm)
      · have hcast :=
          Cassels.absolute_moment_intCast (K := K) (2 : ℤ) ι
        rw [ht, hd₁, hd₂] at ht_moment
        norm_num at ht_moment hcast
        linarith
    · rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
          hd₂_real (hd₂_root hb) ι with hd₂ | hd₂
      · have hcast :=
          Cassels.absolute_moment_intCast (K := K) (-2 : ℤ) ι
        rw [ht, hd₁, hd₂] at ht_moment
        norm_num at ht_moment hcast
        linarith
      · exact hd₁₂_ne (hd₁.trans hd₂.symm)
  rcases hcases with ⟨ht, ha | hb⟩ |
      ⟨ht, -, -, ha | hb⟩ |
      ⟨ht, (⟨ha, hb | hb⟩ | ⟨hb, ha | ha⟩)⟩
  · exact five_conclusion_of_stable_three_roots
      m hpm hβ_int hβ_real hβ_bounds
        (hd₁_root ha) (hδ_root ht) 2 hformula₁
  · exact five_conclusion_of_stable_three_roots
      m hpm hβ_int hβ_real hβ_bounds
        (hd₂_root hb) (hε_root ht) 1 hformula₂
  · exact (no_stable_five_phase_exception
      m hpm hm hβ_bounds.2 hd₁_int hd₁_lower hd₁_real ι
        (by rw [ha_moment, ha]; norm_num)
        2 zmod_five_two_ne_zero
        (Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
          hδ_real (hδ_root ht) ι)
        hformula₁).elim
  · exact (no_stable_five_phase_exception
      m hpm hm hβ_bounds.2 hd₂_int hd₂_lower hd₂_real ι
        (by rw [hb_moment, hb]; norm_num)
        1 zmod_five_one_ne_zero
        (Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
          hε_real (hε_root ht) ι)
        hformula₂).elim
  · exact (hboth_one_false ha hb ht).elim
  · exact (no_stable_five_phase_multiplier_exception
      m hpm hm hβ_bounds.2 hδ_int hδ_lower hδ_real ι
        (by rw [hδ_moment, ht]; norm_num)
        2 zmod_five_two_ne_zero
        (Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
          hd₁_real (hd₁_root ha) ι)
        hformula₁).elim
  · exact (hboth_one_false ha hb ht).elim
  · exact (no_stable_five_phase_multiplier_exception
      m hpm hm hβ_bounds.2 hε_int hε_lower hε_real ι
        (by rw [ht_moment, ht]; norm_num)
        1 zmod_five_one_ne_zero
        (Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
          hd₂_real (hd₂_root hb) ι)
        hformula₂).elim

lemma five_conclusion_of_two_stable_coefficient_pairs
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
    (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (39 : ℝ) / 10)
    (h₁ : Cassels.squarefreeCoeff (K := K) 5 m f 4 =
      Cassels.squarefreeCoeff (K := K) 5 m f 1)
    (h₂ : Cassels.squarefreeCoeff (K := K) 5 m f 3 =
      Cassels.squarefreeCoeff (K := K) 5 m f 2)
    (h₁₀ : Cassels.squarefreeCoeff (K := K) 5 m f 1 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₂₀ : Cassels.squarefreeCoeff (K := K) 5 m f 2 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₁₂ : Cassels.squarefreeCoeff (K := K) 5 m f 1 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 2) :
    β ∈ Cassels.lowerCyclotomicField (K := K) 5 m ∨
      house β ≤ 2 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {5 * m} ℚ K
  let coeff : ZMod 5 → K :=
    Cassels.squarefreeCoeff (K := K) 5 m f
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  let moment : K → ℝ := fun x =>
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2
  let d₁ : K := coeff 1 - coeff 0
  let d₂ : K := coeff 2 - coeff 0
  let ε : K := coeff 1 - coeff 2
  have hd₁_int : IsIntegral ℤ d₁ := by
    dsimp only [d₁, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 1).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0)
  have hd₂_int : IsIntegral ℤ d₂ := by
    dsimp only [d₂, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 2).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0)
  have hε_int : IsIntegral ℤ ε := by
    dsimp only [ε, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 1).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 2)
  have hd₁_lower :
      d₁ ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [d₁, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 1)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 0)
  have hd₂_lower :
      d₂ ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [d₂, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 2)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 0)
  have hε_lower :
      ε ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [ε, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 1)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 2)
  have hd₁_ne : d₁ ≠ 0 := sub_ne_zero.mpr (by simpa only [coeff] using h₁₀)
  have hd₂_ne : d₂ ≠ 0 := sub_ne_zero.mpr (by simpa only [coeff] using h₂₀)
  have hε_ne : ε ≠ 0 := sub_ne_zero.mpr (by simpa only [coeff] using h₁₂)
  have hd₁₂_ne : d₁ ≠ d₂ := by
    intro heq
    apply hε_ne
    dsimp only [ε, d₁, d₂]
    linear_combination heq
  have hd₁_real : d₁ ∈ NumberField.maximalRealSubfield K := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro φ
    have hstar :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        5 m hpm f hβ hβ_real φ 1 0
    dsimp only [d₁, coeff]
    simpa only [zmod_five_neg_one, neg_zero, h₁] using hstar
  have hd₂_real : d₂ ∈ NumberField.maximalRealSubfield K := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro φ
    have hstar :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        5 m hpm f hβ hβ_real φ 2 0
    dsimp only [d₂, coeff]
    simpa only [zmod_five_neg_two, neg_zero, h₂] using hstar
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
  let e : Fin 5 ≃ ZMod 5 := (ZMod.finEquiv 5).toEquiv
  have he (r : Fin 5) : e r = (r.val : ZMod 5) := by
    rw [← ZMod.natCast_zmod_val (e r)]
    rfl
  have hconvert :
      (∑ r : ZMod 5, weight r * (coeff r - coeff 0)) =
        ∑ r : Fin 5,
          weight (r.val : ZMod 5) *
            (coeff (r.val : ZMod 5) - coeff 0) := by
    symm
    apply Fintype.sum_equiv e
    intro r
    rw [he r]
  have hformula :
      β = (weight 1 + weight (-1)) * d₁ +
        (weight 2 + weight (-2)) * d₂ := by
    rw [hfull, hconvert, zmod_five_neg_one, zmod_five_neg_two]
    norm_num [Fin.sum_univ_succ, h₁, h₂, d₁, d₂, coeff]
    ring
  have hpair :
      (∑ r : ZMod 5, ∑ s : ZMod 5, moment (coeff r - coeff s)) =
        4 * moment d₁ + 4 * moment d₂ + 8 * moment ε := by
    have h := pairwise_moment_sum_of_two_stable_pairs ι coeff
      (by simpa only [coeff] using h₁) (by simpa only [coeff] using h₂)
    dsimp only at h
    simpa only [moment, d₁, d₂, ε, coeff] using h
  have htotal :=
    Cassels.squarefree_absolute_moment_pairwise 5 m hpm f hβ ι
  have hmoment_budget :
      moment d₁ + moment d₂ + 2 * moment ε < (39 : ℝ) / 5 := by
    change 2 * ((5 : ℝ) - 1) *
        ((Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2) =
      ∑ r : ZMod 5, ∑ s : ZMod 5,
        moment (coeff r - coeff s) at htotal
    rw [hpair] at htotal
    nlinarith
  obtain ⟨a, ha⟩ :=
    LowerBudget.integralMoment_of_mem_lower 5 m hm
      hd₁_int hd₁_lower ι
  obtain ⟨b, hb⟩ :=
    LowerBudget.integralMoment_of_mem_lower 5 m hm
      hd₂_int hd₂_lower ι
  obtain ⟨t, ht⟩ :=
    LowerBudget.integralMoment_of_mem_lower 5 m hm
      hε_int hε_lower ι
  change moment d₁ = (a : ℝ) at ha
  change moment d₂ = (b : ℝ) at hb
  change moment ε = (t : ℝ) at ht
  have ha_one_real : (1 : ℝ) ≤ moment d₁ := by
    dsimp only [moment]
    exact OrbitMoments.one_le_absolute_second_moment hd₁_int hd₁_ne ι
  have hb_one_real : (1 : ℝ) ≤ moment d₂ := by
    dsimp only [moment]
    exact OrbitMoments.one_le_absolute_second_moment hd₂_int hd₂_ne ι
  have ht_one_real : (1 : ℝ) ≤ moment ε := by
    dsimp only [moment]
    exact OrbitMoments.one_le_absolute_second_moment hε_int hε_ne ι
  have ha_one : (1 : ℤ) ≤ a := by
    rw [ha] at ha_one_real
    exact_mod_cast ha_one_real
  have hb_one : (1 : ℤ) ≤ b := by
    rw [hb] at hb_one_real
    exact_mod_cast hb_one_real
  have ht_one : (1 : ℤ) ≤ t := by
    rw [ht] at ht_one_real
    exact_mod_cast ht_one_real
  have habudget_real :
      (a : ℝ) + (b : ℝ) + 2 * (t : ℝ) < (39 : ℝ) / 5 := by
    rw [← ha, ← hb, ← ht]
    exact hmoment_budget
  have habudget_lt : a + b + 2 * t < (8 : ℤ) := by
    exact_mod_cast (show
      (a : ℝ) + (b : ℝ) + 2 * (t : ℝ) < 8 by linarith)
  have habudget : a + b + 2 * t ≤ (7 : ℤ) := by omega
  have hcases :=
    stable_pair_integer_cases a b t ha_one hb_one ht_one habudget
  have ht_core :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (d₁ - d₂))‖ ^ 2 = t := by
    have heq : d₁ - d₂ = ε := by
      dsimp only [d₁, d₂, ε]
      ring
    rw [heq]
    simpa only [moment] using ht
  exact five_conclusion_of_stable_pair_integer_cases
    m hpm hm hβ_int hβ_real hβ_bounds ι
      hd₁_int hd₂_int hd₁_lower hd₂_lower hd₁_real hd₂_real
      hd₁_ne hd₂_ne hd₁₂_ne a b t
      (by simpa only [moment] using ha)
      (by simpa only [moment] using hb)
      ht_core hcases hformula

end Submission.SmallFiveStable
