import Submission.FiveRootReality

namespace Submission.FiveRootReality

open NumberField
open scoped ZMod

lemma phase_mul_table (r : ZMod 5) :
    (-1 : ZMod 5) * r = 4 * r ∧
    (-1 : ZMod 5) * (2 * r) = 3 * r ∧
    (2 : ZMod 5) * (2 * r) = 4 * r ∧
    (-2 : ZMod 5) * r = 3 * r ∧
    (-2 : ZMod 5) * (2 * r) = r ∧
    (-1 : ZMod 5) * (3 * r) = 2 * r ∧
    (2 : ZMod 5) * (3 * r) = r ∧
    (-2 : ZMod 5) * (3 * r) = 4 * r := by
  decide +revert

theorem no_full_phase_real_sum_three_roots_zero_first
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m)
    (r s : ZMod 5) (hr : r ≠ 0) (hs : s ≠ 0)
    (hrs : r ≠ s) (hrns : r ≠ -s)
    (d₀ d₁ d₂ : K)
    (hd₀ : IsOfFinOrder d₀) (hd₁ : IsOfFinOrder d₁)
    (hd₀lower : d₀ ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hd₁lower : d₁ ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hd₂lower : d₂ ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    {u v w : K} (hu : IsOfFinOrder u) (hv : IsOfFinOrder v)
    (hw : IsOfFinOrder w)
    (huform : u =
      Cassels.squarefreeWeight (K := K) 5 m 0 * d₀)
    (hvform : v =
      Cassels.squarefreeWeight (K := K) 5 m r * d₁)
    (hwform : w =
      Cassels.squarefreeWeight (K := K) 5 m s * d₂)
    (hreal : u + v + w ∈ NumberField.maximalRealSubfield K)
    (hhouse : house (u + v + w) < (76 : ℝ) / 33) : False := by
  classical
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  change u = weight 0 * d₀ at huform
  change v = weight r * d₁ at hvform
  change w = weight s * d₂ at hwform
  have hweight_zero : weight 0 = 1 := by
    dsimp only [weight]
    simp [Cassels.squarefreeWeight]
  have hweight_neg (t : ZMod 5) : weight (-t) = (weight t)⁻¹ := by
    dsimp only [weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [show -t * Cassels.excludedPhase 5 m =
      -(t * Cassels.excludedPhase 5 m) by ring,
      AddChar.map_neg_eq_inv]
  have hweight_add (a b : ZMod 5) :
      weight (a + b) = weight a * weight b := by
    dsimp only [weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [show (a + b) * Cassels.excludedPhase 5 m =
      a * Cassels.excludedPhase 5 m +
        b * Cassels.excludedPhase 5 m by ring,
      AddChar.map_add_eq_mul]
  have hd₀_ne : d₀ ≠ 0 := RootGeometry.ne_zero_of_isOfFinOrder hd₀
  have hd₁_ne : d₁ ≠ 0 := RootGeometry.ne_zero_of_isOfFinOrder hd₁
  have hwinv (t : ZMod 5) (d : K) :
      (weight t * d)⁻¹ = weight (-t) * d⁻¹ := by
    rw [mul_inv, ← hweight_neg]
  let coeff : ZMod 5 → K := fun t =>
    (if t = 0 then d₀ else 0) +
    (if t = r then d₁ else 0) +
    (if t = s then d₂ else 0) +
    (if t = -0 then -d₀⁻¹ else 0) +
    (if t = -r then -d₁⁻¹ else 0) +
    (if t = -s then -d₂⁻¹ else 0)
  have hterm (P : Prop) [Decidable P] {x : K}
      (hx : x ∈ Cassels.lowerCyclotomicField (K := K) 5 m) :
      (if P then x else 0) ∈
        Cassels.lowerCyclotomicField (K := K) 5 m := by
    by_cases hP : P
    · simpa only [if_pos hP] using hx
    · simpa only [if_neg hP] using
        (zero_mem (Cassels.lowerCyclotomicField (K := K) 5 m))
  have hcoeff_lower (t : ZMod 5) :
      coeff t ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [coeff]
    exact add_mem
      (add_mem
        (add_mem
          (add_mem
            (add_mem
              (hterm (t = 0) hd₀lower)
              (hterm (t = r) hd₁lower))
            (hterm (t = s) hd₂lower))
          (hterm (t = -0) (neg_mem (inv_mem hd₀lower))))
        (hterm (t = -r) (neg_mem (inv_mem hd₁lower))))
      (hterm (t = -s) (neg_mem (inv_mem hd₂lower)))
  let ι : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  have hfixed := Helpers.embedding_fixed_by_conj_of_mem_maximalRealSubfield
    hreal ι
  have hinvsum : u + v + w = u⁻¹ + v⁻¹ + w⁻¹ := by
    apply ι.injective
    simp only [map_add]
    calc
      ι u + ι v + ι w = star (ι u + ι v + ι w) := by
        simpa only [map_add] using hfixed.symm
      _ = star (ι u) + star (ι v) + star (ι w) := by
        simp only [star_add]
      _ = ι u⁻¹ + ι v⁻¹ + ι w⁻¹ := by
        rw [TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder ι hu,
          TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder ι hv,
          TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder ι hw]
  have hweighted :
      ∑ t : ZMod 5, weight t * coeff t = 0 := by
    simp only [coeff, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_neg]
    rw [← hwinv 0 d₀, ← hwinv r d₁, ← hwinv s d₂]
    rw [← huform, ← hvform, ← hwform]
    linear_combination hinvsum
  have hconstant :=
    SquarefreeLinear.coefficients_constant_of_weighted_sum_eq_zero
      5 m hpm coeff hcoeff_lower (by
        simpa only [weight] using hweighted)
  have hrneg : r ≠ -r := by
    intro h
    exact hr ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      (p := 5) (by norm_num) r).mp h.symm)
  have hsneg : s ≠ -s := by
    intro h
    exact hs ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      (p := 5) (by norm_num) s).mp h.symm)
  have hnrs : -r ≠ s := by
    intro h
    apply hrns
    simpa using congrArg Neg.neg h
  have hnrns : -r ≠ -s := by
    intro h
    exact hrs (neg_injective h)
  have hcoeff_zero : coeff 0 = d₀ - d₀⁻¹ := by
    simp [coeff, hr, hs, Ne.symm hr, Ne.symm hs, sub_eq_add_neg]
  have hcoeff_r : coeff r = d₁ := by
    simp [coeff, hr, hrs, hrns, hrneg]
  have hcoeff_s : coeff s = d₂ := by
    simp [coeff, hs, Ne.symm hrs, Ne.symm hnrs, hsneg]
  have hcoeff_neg_r : coeff (-r) = -d₁⁻¹ := by
    simp [coeff, hr, hnrs, hnrns, Ne.symm hrneg]
  have hd₁_rel : d₁ = d₀ - d₀⁻¹ := by
    rw [← hcoeff_r, ← hcoeff_zero]
    exact hconstant r 0
  have hd₂_eq : d₂ = d₁ := by
    rw [← hcoeff_s, ← hcoeff_r]
    exact hconstant s r
  have hinv_rel : -d₁⁻¹ = d₁ := by
    rw [← hcoeff_neg_r, ← hcoeff_r]
    exact hconstant (-r) r
  have hd₁_sq : d₁ ^ 2 = -1 := by
    calc
      d₁ ^ 2 = (-d₁⁻¹) * d₁ := by rw [hinv_rel]; ring
      _ = -1 := by simp only [neg_mul, inv_mul_cancel₀ hd₁_ne]
  have hd₀d₁ : d₀ * d₁ = d₀ ^ 2 - 1 := by
    rw [hd₁_rel, mul_sub, mul_inv_cancel₀ hd₀_ne]
    ring
  have hT_sq : (d₀ + d₀⁻¹) ^ 2 = 3 := by
    calc
      (d₀ + d₀⁻¹) ^ 2 =
          (d₀ - d₀⁻¹) ^ 2 + 4 * (d₀ * d₀⁻¹) := by ring
      _ = d₁ ^ 2 + 4 := by
        rw [← hd₁_rel, mul_inv_cancel₀ hd₀_ne]
        ring
      _ = 3 := by rw [hd₁_sq]; ring
  let y : K := weight r
  have hre : r * Cassels.excludedPhase 5 m ≠ 0 :=
    mul_ne_zero hr (Cassels.excludedPhase_ne_zero 5 m hpm)
  have hcop :
      (r * Cassels.excludedPhase 5 m).val.Coprime 5 := by
    apply Nat.Coprime.symm
    apply (show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr
    intro hdiv
    have hval : (r * Cassels.excludedPhase 5 m).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt _)
    exact hre ((ZMod.val_eq_zero _).mp hval)
  have hy : IsPrimitiveRoot y 5 := by
    dsimp [y, weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [AddChar.zmodChar_apply]
    exact (Cassels.algebraicPhaseRoot_isPrimitive (K := K) 5 m).pow_of_coprime
      _ hcop
  have hwr₂ : weight (2 * r) = y ^ 2 := by
    rw [show (2 : ZMod 5) * r = r + r by ring, hweight_add]
    dsimp only [y]
    ring
  have hwr₃ : weight (3 * r) = y ^ 3 := by
    rw [show (3 : ZMod 5) * r = (r + r) + r by ring,
      hweight_add, hweight_add]
    dsimp only [y]
    ring
  have hwr₄ : weight (4 * r) = y ^ 4 := by
    rw [show (4 : ZMod 5) * r = ((r + r) + r) + r by ring,
      hweight_add, hweight_add, hweight_add]
    dsimp only [y]
    ring
  let A : ZMod 5 → K := fun q =>
    d₀ + d₁ * (weight (q * r) + weight (q * s))
  have himage (q : ZMod 5) (hq : q ≠ 0) :
      ∃ g : K ≃ₐ[ℚ] K, g (u + v + w) = A q := by
    obtain ⟨g, hfix, hmap⟩ :=
      SquarefreeLinear.exists_fixing_aut_weight_dilate
        (K := K) 5 m hpm q hq
    refine ⟨g, ?_⟩
    rw [map_add, map_add, huform, hvform, hwform,
      map_mul, map_mul, map_mul, hmap, hmap, hmap,
      hfix d₀ hd₀lower, hfix d₁ hd₁lower, hfix d₂ hd₂lower,
      hd₂_eq]
    change weight (q * 0) * d₀ + weight (q * r) * d₁ +
      weight (q * s) * d₁ = A q
    rw [mul_zero, hweight_zero]
    dsimp only [A]
    ring
  have hAnorm (q : ZMod 5) (hq : q ≠ 0) :
      ‖ι (A q)‖ < (76 : ℝ) / 33 := by
    obtain ⟨g, hg⟩ := himage q hq
    rw [← hg]
    exact Helpers.embedding_norm_lt_of_house_lt hhouse
      (ι.comp g.toRingHom)
  have hAim (q : ZMod 5) (hq : q ≠ 0) : (ι (A q)).im = 0 := by
    obtain ⟨g, hg⟩ := himage q hq
    rw [← hg]
    exact Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
      hreal (ι.comp g.toRingHom)
  have hratio := distinct_nonopposite_ratio r s hr hs hrs hrns
  obtain ⟨hneg₁, hneg₂, htwo₂, hnegTwo₁, hnegTwo₂,
    hneg₃, htwo₃, hnegTwo₃⟩ := phase_mul_table r
  rcases hratio with hs₂ | hs₃
  · have hA₁ : A 1 = d₀ + d₁ * (y + y ^ 2) := by
      dsimp only [A]
      rw [hs₂]
      simp only [one_mul]
      rw [hwr₂]
    have hB₁ : A (-1) = d₀ + d₁ * (y ^ 4 + y ^ 3) := by
      dsimp only [A]
      rw [hs₂, hneg₁, hneg₂, hwr₄, hwr₃]
    have hA₂ : A 2 = d₀ + d₁ * (y ^ 2 + y ^ 4) := by
      dsimp only [A]
      rw [hs₂, hwr₂, htwo₂, hwr₄]
    have hB₂ : A (-2) = d₀ + d₁ * (y ^ 3 + y) := by
      dsimp only [A]
      rw [hs₂, hnegTwo₁, hnegTwo₂, hwr₃]
    exact phase_two_contradiction ι A d₀ d₁ y hd₁_sq hd₀d₁ hd₁_rel
      hT_sq hy hA₁ hB₁ hA₂ hB₂ hAim hAnorm
  · have hA₁ : A 1 = d₀ + d₁ * (y + y ^ 3) := by
      dsimp only [A]
      rw [hs₃]
      simp only [one_mul]
      rw [hwr₃]
    have hB₁ : A (-1) = d₀ + d₁ * (y ^ 4 + y ^ 2) := by
      dsimp only [A]
      rw [hs₃, hneg₁, hneg₃, hwr₄, hwr₂]
    have hA₂ : A 2 = d₀ + d₁ * (y ^ 2 + y) := by
      dsimp only [A]
      rw [hs₃, hwr₂, htwo₃]
    have hB₂ : A (-2) = d₀ + d₁ * (y ^ 3 + y ^ 4) := by
      dsimp only [A]
      rw [hs₃, hnegTwo₁, hnegTwo₃, hwr₃, hwr₄]
    exact phase_three_contradiction ι A d₀ d₁ y hd₁_sq hd₀d₁ hd₁_rel
      hT_sq hy hA₁ hB₁ hA₂ hB₂ hAim hAnorm

end Submission.FiveRootReality
