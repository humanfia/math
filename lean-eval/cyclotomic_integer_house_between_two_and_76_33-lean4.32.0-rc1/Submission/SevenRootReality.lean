import Submission.SquarefreeRoots

namespace Submission.SevenRootReality

open NumberField
open scoped ZMod

lemma exists_missing_signed_residue
    (r₁ r₂ r₃ : ZMod 7) :
    ∃ q : ZMod 7,
      q ≠ r₁ ∧ q ≠ r₂ ∧ q ≠ r₃ ∧
      q ≠ -r₁ ∧ q ≠ -r₂ ∧ q ≠ -r₃ := by
  decide +revert

def SignedSingleton {p : ℕ} (r s t : ZMod p) : Prop :=
  r ≠ 0 ∧ r ≠ s ∧ r ≠ -s ∧ r ≠ t ∧ r ≠ -t

instance {p : ℕ} (r s t : ZMod p) : Decidable (SignedSingleton r s t) := by
  unfold SignedSingleton
  infer_instance

lemma phase_triple_cases
    (r₁ r₂ r₃ : ZMod 7) :
    (r₁ = 0 ∧ (r₂ = r₃ ∨ r₂ = -r₃)) ∨
    (r₂ = 0 ∧ (r₁ = r₃ ∨ r₁ = -r₃)) ∨
    (r₃ = 0 ∧ (r₁ = r₂ ∨ r₁ = -r₂)) ∨
    ((r₂ = r₁ ∨ r₂ = -r₁) ∧ (r₃ = r₁ ∨ r₃ = -r₁)) ∨
    SignedSingleton r₁ r₂ r₃ ∨
    SignedSingleton r₂ r₁ r₃ ∨
    SignedSingleton r₃ r₁ r₂ := by
  decide +revert

theorem real_sum_three_roots_of_explicit_phases
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hp_two : p ≠ 2) (hpm : Nat.Coprime p m)
    (r₁ r₂ r₃ : ZMod p) (d₁ d₂ d₃ : K)
    (hd₁ : IsOfFinOrder d₁) (hd₂ : IsOfFinOrder d₂)
    (hd₃ : IsOfFinOrder d₃)
    (hd₁lower : d₁ ∈ Cassels.lowerCyclotomicField (K := K) p m)
    (hd₂lower : d₂ ∈ Cassels.lowerCyclotomicField (K := K) p m)
    (hd₃lower : d₃ ∈ Cassels.lowerCyclotomicField (K := K) p m)
    (hmissing :
      ∃ q : ZMod p,
        q ≠ r₁ ∧ q ≠ r₂ ∧ q ≠ r₃ ∧
        q ≠ -r₁ ∧ q ≠ -r₂ ∧ q ≠ -r₃)
    (hcases :
      (r₁ = 0 ∧ (r₂ = r₃ ∨ r₂ = -r₃)) ∨
      (r₂ = 0 ∧ (r₁ = r₃ ∨ r₁ = -r₃)) ∨
      (r₃ = 0 ∧ (r₁ = r₂ ∨ r₁ = -r₂)) ∨
      ((r₂ = r₁ ∨ r₂ = -r₁) ∧ (r₃ = r₁ ∨ r₃ = -r₁)) ∨
      SignedSingleton r₁ r₂ r₃ ∨
      SignedSingleton r₂ r₁ r₃ ∨
      SignedSingleton r₃ r₁ r₂)
    {u v w : K} (hu : IsOfFinOrder u) (hv : IsOfFinOrder v)
    (hw : IsOfFinOrder w)
    (huform : u =
      Cassels.squarefreeWeight (K := K) p m r₁ * d₁)
    (hvform : v =
      Cassels.squarefreeWeight (K := K) p m r₂ * d₂)
    (hwform : w =
      Cassels.squarefreeWeight (K := K) p m r₃ * d₃)
    (hreal : u + v + w ∈ NumberField.maximalRealSubfield K) :
    u + v + w ∈ Cassels.lowerCyclotomicField (K := K) p m ∨
      Cassels.IsSumOfTwoRootsOfUnity (u + v + w) ∨
      u = 1 ∨ u = -1 ∨ v = 1 ∨ v = -1 ∨ w = 1 ∨ w = -1 := by
  classical
  let weight : ZMod p → K :=
    Cassels.squarefreeWeight (K := K) p m
  change u = weight r₁ * d₁ at huform
  change v = weight r₂ * d₂ at hvform
  change w = weight r₃ * d₃ at hwform
  have hweight_zero : weight 0 = 1 := by
    dsimp only [weight]
    simp [Cassels.squarefreeWeight]
  have hweight_neg (r : ZMod p) : weight (-r) = (weight r)⁻¹ := by
    dsimp only [weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [show -r * Cassels.excludedPhase p m =
      -(r * Cassels.excludedPhase p m) by ring,
      AddChar.map_neg_eq_inv]
  have hd₁_ne : d₁ ≠ 0 := RootGeometry.ne_zero_of_isOfFinOrder hd₁
  have hd₂_ne : d₂ ≠ 0 := RootGeometry.ne_zero_of_isOfFinOrder hd₂
  have hd₃_ne : d₃ ≠ 0 := RootGeometry.ne_zero_of_isOfFinOrder hd₃
  have hwinv (r : ZMod p) (d : K) :
      (weight r * d)⁻¹ = weight (-r) * d⁻¹ := by
    rw [mul_inv, ← hweight_neg]
  let coeff : ZMod p → K := fun r =>
    (if r = r₁ then d₁ else 0) +
    (if r = r₂ then d₂ else 0) +
    (if r = r₃ then d₃ else 0) +
    (if r = -r₁ then -d₁⁻¹ else 0) +
    (if r = -r₂ then -d₂⁻¹ else 0) +
    (if r = -r₃ then -d₃⁻¹ else 0)
  have hterm (P : Prop) [Decidable P] {x : K}
      (hx : x ∈ Cassels.lowerCyclotomicField (K := K) p m) :
      (if P then x else 0) ∈
        Cassels.lowerCyclotomicField (K := K) p m := by
    by_cases hP : P
    · simpa only [if_pos hP] using hx
    · simpa only [if_neg hP] using
        (zero_mem (Cassels.lowerCyclotomicField (K := K) p m))
  have hcoeff_lower (r : ZMod p) :
      coeff r ∈ Cassels.lowerCyclotomicField (K := K) p m := by
    dsimp only [coeff]
    exact add_mem
      (add_mem
        (add_mem
          (add_mem
            (add_mem
              (hterm (r = r₁) hd₁lower)
              (hterm (r = r₂) hd₂lower))
            (hterm (r = r₃) hd₃lower))
          (hterm (r = -r₁) (neg_mem (inv_mem hd₁lower))))
        (hterm (r = -r₂) (neg_mem (inv_mem hd₂lower))))
      (hterm (r = -r₃) (neg_mem (inv_mem hd₃lower)))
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
      ∑ r : ZMod p, weight r * coeff r = 0 := by
    simp only [coeff, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_neg]
    rw [← hwinv r₁ d₁, ← hwinv r₂ d₂, ← hwinv r₃ d₃]
    rw [← huform, ← hvform, ← hwform]
    linear_combination hinvsum
  have hconstant :=
    SquarefreeLinear.coefficients_constant_of_weighted_sum_eq_zero
      p m hpm coeff hcoeff_lower (by simpa only [weight] using hweighted)
  obtain ⟨q, hqr₁, hqr₂, hqr₃, hqnr₁, hqnr₂, hqnr₃⟩ :=
    hmissing
  have hcoeff_q : coeff q = 0 := by
    simp [coeff, hqr₁, hqr₂, hqr₃, hqnr₁, hqnr₂, hqnr₃]
  have hcoeff (r : ZMod p) : coeff r = 0 :=
    (hconstant r q).trans hcoeff_q
  have hself_inv_sign {d : K} (hd : d ≠ 0) (hself : d - d⁻¹ = 0) :
      d = 1 ∨ d = -1 := by
    have heq : d = d⁻¹ := sub_eq_zero.mp hself
    have hsquare : d ^ 2 = 1 := by
      calc
        d ^ 2 = d * d := pow_two d
        _ = d * d⁻¹ := congrArg (fun x : K => d * x) heq
        _ = 1 := mul_inv_cancel₀ hd
    exact sq_eq_one_iff.mp hsquare
  have hzero_two : Cassels.IsSumOfTwoRootsOfUnity (0 : K) :=
    ⟨1, -1, by
      rw [isOfFinOrder_iff_pow_eq_one]
      exact ⟨1, by simp⟩, Cassels.finOrder_neg_one, by ring⟩
  have hneg_self_of_nonzero {r : ZMod p} (hr : r ≠ 0) : r ≠ -r := by
    intro h
    exact hr ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      (p := p) hp_two r).mp h.symm)
  rcases hcases with hfirst | hsecond |
      hthird | horbit | hsingle₁ | hsingle₂ | hsingle₃
  · rcases hfirst with ⟨hr₁, hsame | hopp⟩
    · subst r₁
      subst r₃
      by_cases hr₂ : r₂ = 0
      · subst r₂
        left
        rw [huform, hvform, hwform, hweight_zero]
        simpa only [one_mul] using
          add_mem (add_mem hd₁lower hd₂lower) hd₃lower
      · have hr₂neg := hneg_self_of_nonzero hr₂
        have hsum23 : d₂ + d₃ = 0 := by
          have hc := hcoeff r₂
          simp [coeff, hr₂, hr₂neg] at hc
          exact hc
        left
        rw [huform, hvform, hwform, hweight_zero, one_mul]
        rw [show d₁ + weight r₂ * d₂ + weight r₂ * d₃ =
          d₁ + weight r₂ * (d₂ + d₃) by ring,
          hsum23, mul_zero, add_zero]
        exact hd₁lower
    · subst r₁
      subst r₂
      by_cases hr₃ : r₃ = 0
      · subst r₃
        left
        rw [huform, hvform, hwform, hweight_zero]
        simpa only [neg_zero, hweight_zero, one_mul] using
          add_mem (add_mem hd₁lower hd₂lower) hd₃lower
      ·
        have hd₁self : d₁ - d₁⁻¹ = 0 := by
          have hc := hcoeff 0
          simp [coeff, hr₃, Ne.symm hr₃] at hc
          simpa only [sub_eq_add_neg] using hc
        rcases hself_inv_sign hd₁_ne hd₁self with hd₁one | hd₁neg
        · exact Or.inr (Or.inr (Or.inl (by
            rw [huform, hweight_zero, hd₁one, one_mul])))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by
            rw [huform, hweight_zero, hd₁neg, one_mul]))))
  · rcases hsecond with ⟨hr₂, hsame | hopp⟩
    · subst r₂
      subst r₃
      by_cases hr₁ : r₁ = 0
      · subst r₁
        left
        rw [huform, hvform, hwform, hweight_zero]
        simpa only [one_mul] using
          add_mem (add_mem hd₁lower hd₂lower) hd₃lower
      · have hr₁neg := hneg_self_of_nonzero hr₁
        have hsum13 : d₁ + d₃ = 0 := by
          have hc := hcoeff r₁
          simp [coeff, hr₁, hr₁neg] at hc
          exact hc
        left
        rw [huform, hvform, hwform, hweight_zero, one_mul]
        rw [show weight r₁ * d₁ + d₂ + weight r₁ * d₃ =
          d₂ + weight r₁ * (d₁ + d₃) by ring,
          hsum13, mul_zero, add_zero]
        exact hd₂lower
    · subst r₂
      subst r₁
      by_cases hr₃ : r₃ = 0
      · subst r₃
        left
        rw [huform, hvform, hwform, hweight_zero]
        simpa only [neg_zero, hweight_zero, one_mul] using
          add_mem (add_mem hd₁lower hd₂lower) hd₃lower
      ·
        have hd₂self : d₂ - d₂⁻¹ = 0 := by
          have hc := hcoeff 0
          simp [coeff, hr₃, Ne.symm hr₃] at hc
          simpa only [sub_eq_add_neg] using hc
        rcases hself_inv_sign hd₂_ne hd₂self with hd₂one | hd₂neg
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
            rw [hvform, hweight_zero, hd₂one, one_mul])))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl (by
              rw [hvform, hweight_zero, hd₂neg, one_mul]))))))
  · rcases hthird with ⟨hr₃, hsame | hopp⟩
    · subst r₃
      subst r₂
      by_cases hr₁ : r₁ = 0
      · subst r₁
        left
        rw [huform, hvform, hwform, hweight_zero]
        simpa only [one_mul] using
          add_mem (add_mem hd₁lower hd₂lower) hd₃lower
      · have hr₁neg := hneg_self_of_nonzero hr₁
        have hsum12 : d₁ + d₂ = 0 := by
          have hc := hcoeff r₁
          simp [coeff, hr₁, hr₁neg] at hc
          exact hc
        left
        rw [huform, hvform, hwform, hweight_zero, one_mul,
          ← mul_add, hsum12, mul_zero, zero_add]
        exact hd₃lower
    · subst r₃
      subst r₁
      by_cases hr₂ : r₂ = 0
      · subst r₂
        left
        rw [huform, hvform, hwform, hweight_zero]
        simpa only [neg_zero, hweight_zero, one_mul] using
          add_mem (add_mem hd₁lower hd₂lower) hd₃lower
      ·
        have hd₃self : d₃ - d₃⁻¹ = 0 := by
          have hc := hcoeff 0
          simp [coeff, hr₂, Ne.symm hr₂] at hc
          simpa only [sub_eq_add_neg] using hc
        rcases hself_inv_sign hd₃_ne hd₃self with hd₃one | hd₃neg
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl (by
              rw [hwform, hweight_zero, hd₃one, one_mul])))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (by
              rw [hwform, hweight_zero, hd₃neg, one_mul])))))))
  · by_cases hr₁ : r₁ = 0
    · have hr₂ : r₂ = 0 := by
        rcases horbit.1 with h | h <;> simpa [hr₁] using h
      have hr₃ : r₃ = 0 := by
        rcases horbit.2 with h | h <;> simpa [hr₁] using h
      left
      rw [huform, hvform, hwform, hr₁, hr₂, hr₃, hweight_zero]
      simpa only [one_mul] using
        add_mem (add_mem hd₁lower hd₂lower) hd₃lower
    · have hr₁neg := hneg_self_of_nonzero hr₁
      rcases horbit with ⟨h₂ | h₂, h₃ | h₃⟩
      · subst r₂
        subst r₃
        have hsum123 : d₁ + d₂ + d₃ = 0 := by
          have hc := hcoeff r₁
          simp [coeff, hr₁neg] at hc
          exact hc
        right
        left
        rw [huform, hvform, hwform, ← mul_add, ← mul_add,
          hsum123, mul_zero]
        exact hzero_two
      · subst r₂
        subst r₃
        have hrel : d₁ + d₂ = d₃⁻¹ := by
          have hc := hcoeff r₁
          simp [coeff, hr₁neg] at hc
          linear_combination hc
        right
        left
        refine ⟨w, w⁻¹, hw, RootGeometry.inv_isOfFinOrder hw, ?_⟩
        rw [huform, hvform, hwform]
        rw [show weight r₁ * d₁ + weight r₁ * d₂ +
            weight (-r₁) * d₃ =
          weight r₁ * (d₁ + d₂) + weight (-r₁) * d₃ by ring,
          hrel, hwinv]
        simp only [neg_neg]
        ring
      · subst r₂
        subst r₃
        have hrel : d₁ + d₃ = d₂⁻¹ := by
          have hc := hcoeff r₁
          simp [coeff, hr₁neg] at hc
          linear_combination hc
        right
        left
        refine ⟨v, v⁻¹, hv, RootGeometry.inv_isOfFinOrder hv, ?_⟩
        rw [huform, hvform, hwform]
        rw [show weight r₁ * d₁ + weight (-r₁) * d₂ +
            weight r₁ * d₃ =
          weight r₁ * (d₁ + d₃) + weight (-r₁) * d₂ by ring,
          hrel, hwinv]
        simp only [neg_neg]
        ring
      · subst r₂
        subst r₃
        have hrel : d₂ + d₃ = d₁⁻¹ := by
          have hc := hcoeff (-r₁)
          simp [coeff, Ne.symm hr₁neg] at hc
          linear_combination hc
        right
        left
        refine ⟨u, u⁻¹, hu, RootGeometry.inv_isOfFinOrder hu, ?_⟩
        rw [huform, hvform, hwform]
        rw [show weight r₁ * d₁ + weight (-r₁) * d₂ +
            weight (-r₁) * d₃ =
          weight r₁ * d₁ + weight (-r₁) * (d₂ + d₃) by ring,
          hrel, hwinv]
  · have hr₁neg := hneg_self_of_nonzero hsingle₁.1
    have hc := hcoeff r₁
    simp [SignedSingleton] at hsingle₁
    simp [coeff, hsingle₁.2.1, hsingle₁.2.2.1,
      hsingle₁.2.2.2.1, hsingle₁.2.2.2.2,
      hr₁neg] at hc
    exact (hd₁_ne hc).elim
  · have hr₂neg := hneg_self_of_nonzero hsingle₂.1
    have hc := hcoeff r₂
    simp [SignedSingleton] at hsingle₂
    simp [coeff, hsingle₂.2.1, hsingle₂.2.2.1,
      hsingle₂.2.2.2.1, hsingle₂.2.2.2.2,
      hr₂neg] at hc
    exact (hd₂_ne hc).elim
  · have hr₃neg := hneg_self_of_nonzero hsingle₃.1
    have hc := hcoeff r₃
    simp [SignedSingleton] at hsingle₃
    simp [coeff, hsingle₃.2.1, hsingle₃.2.2.1,
      hsingle₃.2.2.2.1, hsingle₃.2.2.2.2,
      hr₃neg] at hc
    exact (hd₃_ne hc).elim

theorem real_sum_three_roots_of_missing_signed_residue
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hp_two : p ≠ 2) (hpm : Nat.Coprime p m)
    (hmissing : ∀ r₁ r₂ r₃ : ZMod p,
      ∃ q : ZMod p,
        q ≠ r₁ ∧ q ≠ r₂ ∧ q ≠ r₃ ∧
        q ≠ -r₁ ∧ q ≠ -r₂ ∧ q ≠ -r₃)
    (hcases : ∀ r₁ r₂ r₃ : ZMod p,
      (r₁ = 0 ∧ (r₂ = r₃ ∨ r₂ = -r₃)) ∨
      (r₂ = 0 ∧ (r₁ = r₃ ∨ r₁ = -r₃)) ∨
      (r₃ = 0 ∧ (r₁ = r₂ ∨ r₁ = -r₂)) ∨
      ((r₂ = r₁ ∨ r₂ = -r₁) ∧ (r₃ = r₁ ∨ r₃ = -r₁)) ∨
      SignedSingleton r₁ r₂ r₃ ∨
      SignedSingleton r₂ r₁ r₃ ∨
      SignedSingleton r₃ r₁ r₂)
    {u v w : K} (hu : IsOfFinOrder u) (hv : IsOfFinOrder v)
    (hw : IsOfFinOrder w)
    (hreal : u + v + w ∈ NumberField.maximalRealSubfield K) :
    u + v + w ∈ Cassels.lowerCyclotomicField (K := K) p m ∨
      Cassels.IsSumOfTwoRootsOfUnity (u + v + w) ∨
      u = 1 ∨ u = -1 ∨ v = 1 ∨ v = -1 ∨ w = 1 ∨ w = -1 := by
  obtain ⟨r₁, d₁, hd₁, hd₁lower, huform⟩ :=
    SquarefreeRoots.root_eq_weight_mul_lower_root p m hpm hu
  obtain ⟨r₂, d₂, hd₂, hd₂lower, hvform⟩ :=
    SquarefreeRoots.root_eq_weight_mul_lower_root p m hpm hv
  obtain ⟨r₃, d₃, hd₃, hd₃lower, hwform⟩ :=
    SquarefreeRoots.root_eq_weight_mul_lower_root p m hpm hw
  exact real_sum_three_roots_of_explicit_phases
    p m hp_two hpm r₁ r₂ r₃ d₁ d₂ d₃ hd₁ hd₂ hd₃
      hd₁lower hd₂lower hd₃lower (hmissing r₁ r₂ r₃)
      (hcases r₁ r₂ r₃) hu hv hw huform hvform hwform hreal

theorem real_sum_three_roots
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m)
    {u v w : K} (hu : IsOfFinOrder u) (hv : IsOfFinOrder v)
    (hw : IsOfFinOrder w)
    (hreal : u + v + w ∈ NumberField.maximalRealSubfield K) :
    u + v + w ∈ Cassels.lowerCyclotomicField (K := K) 7 m ∨
      Cassels.IsSumOfTwoRootsOfUnity (u + v + w) ∨
      u = 1 ∨ u = -1 ∨ v = 1 ∨ v = -1 ∨ w = 1 ∨ w = -1 := by
  exact real_sum_three_roots_of_missing_signed_residue
    7 m (by norm_num) hpm
      (fun r₁ r₂ r₃ => exists_missing_signed_residue r₁ r₂ r₃)
      (fun r₁ r₂ r₃ => phase_triple_cases r₁ r₂ r₃)
      hu hv hw hreal

end Submission.SevenRootReality
