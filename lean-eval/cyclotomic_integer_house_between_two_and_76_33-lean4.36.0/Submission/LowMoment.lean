import Submission.MomentGap

namespace Submission.Cassels

open NumberField
open scoped ZMod

def IsSumOfTwoRootsOfUnity
    {K : Type*} [Field K] (x : K) : Prop :=
  ∃ u v : K, IsOfFinOrder u ∧ IsOfFinOrder v ∧ x = u + v

lemma isSumOfTwoRootsOfUnity_mul_left
    {K : Type*} [Field K] {u x : K}
    (hu : IsOfFinOrder u) (hx : IsSumOfTwoRootsOfUnity x) :
    IsSumOfTwoRootsOfUnity (u * x) := by
  obtain ⟨v, w, hv, hw, rfl⟩ := hx
  exact ⟨u * v, u * w, hu.mul hv, hu.mul hw, by ring⟩

lemma isSumOfTwoRootsOfUnity_map
    {K L : Type*} [Field K] [Field L]
    (f : K →+* L) {x : K} (hx : IsSumOfTwoRootsOfUnity x) :
    IsSumOfTwoRootsOfUnity (f x) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := hx
  refine ⟨f u, f v, ?_, ?_, by simp⟩
  · exact isOfFinOrder_map_of_injective f.toMonoidHom hu
  · exact isOfFinOrder_map_of_injective f.toMonoidHom hv

lemma finOrder_neg_one {K : Type*} [Field K] : IsOfFinOrder (-1 : K) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  exact ⟨2, by norm_num⟩

lemma sum_pairwise_lower_of_subset
    {I : Type*} [Fintype I] [DecidableEq I]
    (moment : I → I → ℝ) (P : Finset (I × I)) (q : ℝ)
    (hP : ∀ x ∈ P, q ≤ moment x.1 x.2)
    (hnonneg : ∀ r s, 0 ≤ moment r s) :
    (P.card : ℝ) * q ≤ ∑ r : I, ∑ s : I, moment r s := by
  calc
    (P.card : ℝ) * q = ∑ x ∈ P, q := by simp
    _ ≤ ∑ x ∈ P, moment x.1 x.2 := by
      apply Finset.sum_le_sum
      intro x hx
      exact hP x hx
    _ ≤ ∑ x ∈ (Finset.univ : Finset (I × I)), moment x.1 x.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro x _ _
      exact hnonneg x.1 x.2
    _ = ∑ r : I, ∑ s : I, moment r s := by
      rw [Fintype.sum_prod_type]

lemma card_cross_pairs
    {I : Type*} [DecidableEq I] (A B : Finset I) (hAB : Disjoint A B) :
    (A.product B ∪ B.product A).card = 2 * A.card * B.card := by
  rw [Finset.card_union_of_disjoint]
  · change (A ×ˢ B).card + (B ×ˢ A).card = _
    rw [Finset.card_product, Finset.card_product]
    ring
  · change Disjoint (A ×ˢ B) (B ×ˢ A)
    exact Finset.disjoint_product.mpr (Or.inl hAB)

lemma card_cross_union_internal_pair
    {I : Type*} [DecidableEq I] (A B : Finset I) (hAB : Disjoint A B)
    {x y : I} (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) :
    ((A.product B ∪ B.product A) ∪ {(x, y), (y, x)}).card =
      2 * A.card * B.card + 2 := by
  have hdisj : Disjoint (A.product B ∪ B.product A) {(x, y), (y, x)} := by
    rw [Finset.disjoint_left]
    intro z hzCross hzPair
    rcases Finset.mem_union.mp hzCross with hz | hz
    · obtain ⟨hzA, hzB⟩ := Finset.mem_product.mp hz
      rcases Finset.mem_insert.mp hzPair with hxy' | hyx'
      · subst z
        exact (Finset.disjoint_left.mp hAB hzA hx).elim
      · have : z = (y, x) := Finset.mem_singleton.mp hyx'
        subst z
        exact (Finset.disjoint_left.mp hAB hzA hy).elim
    · obtain ⟨hzB, hzA⟩ := Finset.mem_product.mp hz
      rcases Finset.mem_insert.mp hzPair with hxy' | hyx'
      · subst z
        exact (Finset.disjoint_left.mp hAB hzA hy).elim
      · have : z = (y, x) := Finset.mem_singleton.mp hyx'
        subst z
        exact (Finset.disjoint_left.mp hAB hzA hx).elim
  rw [Finset.card_union_of_disjoint hdisj, card_cross_pairs A B hAB]
  simp [hxy]

theorem exists_repeated_one_term_descent_of_moment_lt_two
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p ∣ m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_ne : β ≠ 0) (ι : K →+* ℂ)
    (hM :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 2) :
    ∃ e : ZMod p,
      residueBlock (K := K) p m f e ≠ 0 ∧
      (∀ r : ZMod p, r ≠ e → residueBlock (K := K) p m f r = 0) ∧
      β = IsCyclotomicExtension.zeta (p * m) ℚ K ^ e.val *
        residueBlock (K := K) p m f e ∧
      residueBlock (K := K) p m f e ∈ lowerCyclotomicField (K := K) p m := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
  let block : ZMod p → K := residueBlock (K := K) p m f
  let moment : ZMod p → ℝ := fun r =>
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (block r))‖ ^ 2
  let support : Finset (ZMod p) := Finset.univ.filter fun r => block r ≠ 0
  have hmoment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 =
        ∑ r : ZMod p, moment r := by
    simpa only [block, moment] using
      absolute_moment_eq_sum_residueBlocks p m hpm f hβ ι
  have heach (r : ZMod p) (hr : block r ≠ 0) : 1 ≤ moment r := by
    exact OrbitMoments.one_le_absolute_second_moment
      (residueBlock_isIntegral (K := K) p m f r) hr ι
  have hnonneg (r : ZMod p) : 0 ≤ moment r := by
    dsimp [moment]
    positivity
  have hcard_real : (support.card : ℝ) ≤ ∑ r : ZMod p, moment r := by
    calc
      (support.card : ℝ) = ∑ r ∈ support, (1 : ℝ) := by simp
      _ ≤ ∑ r ∈ support, moment r := by
        apply Finset.sum_le_sum
        intro r hr
        exact heach r (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r ∈ (Finset.univ : Finset (ZMod p)), moment r := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro r _ _
        exact hnonneg r
      _ = ∑ r : ZMod p, moment r := rfl
  have hcard_lt : (support.card : ℝ) < 2 := by
    rw [← hmoment] at hcard_real
    exact hcard_real.trans_lt hM
  have hcard_le : support.card ≤ 1 := by
    have : support.card < 2 := by exact_mod_cast hcard_lt
    omega
  have hsupport_nonempty : support.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty] at hs
    have hzero (r : ZMod p) : block r = 0 := by
      by_contra hr
      have : r ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      rw [hs] at this
      simp at this
    apply hβ_ne
    rw [← hβ, sum_range_eq_sum_zmod]
    apply Finset.sum_eq_zero
    intro r _
    rw [show
      (CyclotomicRepresentation.residuePart p r.val f).eval₂ (algebraMap ℤ K)
          (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = block r by rfl,
      hzero r, mul_zero]
  have hcard_pos : 0 < support.card := Finset.card_pos.mpr hsupport_nonempty
  have hcard : support.card = 1 := by omega
  obtain ⟨e, heq⟩ := Finset.card_eq_one.mp hcard
  have he_mem : e ∈ support := by simp [heq]
  have he_ne : block e ≠ 0 := (Finset.mem_filter.mp he_mem).2
  have hother (r : ZMod p) (hre : r ≠ e) : block r = 0 := by
    by_contra hr
    have hrmem : r ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
    rw [heq] at hrmem
    exact hre (Finset.mem_singleton.mp hrmem)
  have hformula : β = IsCyclotomicExtension.zeta (p * m) ℚ K ^ e.val * block e := by
    rw [← hβ, sum_range_eq_sum_zmod]
    change (∑ r : ZMod p,
      IsCyclotomicExtension.zeta (p * m) ℚ K ^ r.val * block r) = _
    apply Finset.sum_eq_single e
    · intro r _ hre
      rw [hother r hre, mul_zero]
    · intro he
      exact (he (Finset.mem_univ e)).elim
  exact ⟨e, he_ne, hother, hformula, residueBlock_mem_lower p m f e⟩

set_option maxHeartbeats 800000 in
theorem exists_squarefree_one_term_or_sum_two_of_moment_lt_two
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_ne : β ≠ 0) (ι : K →+* ℂ)
    (hM :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 2) :
    (∃ e r₀ : ZMod p,
      e ≠ r₀ ∧
      (∀ r : ZMod p, r ≠ e →
        squarefreeCoeff (K := K) p m f r = squarefreeCoeff (K := K) p m f r₀) ∧
      β = squarefreeWeight (K := K) p m e *
        (squarefreeCoeff (K := K) p m f e -
          squarefreeCoeff (K := K) p m f r₀)) ∨
      IsSumOfTwoRootsOfUnity β := by
  classical
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod p → K := squarefreeCoeff (K := K) p m f
  let weight : ZMod p → K := squarefreeWeight (K := K) p m
  let moment : ZMod p → ZMod p → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g (coeff r - coeff s))‖ ^ 2
  let M : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖ι (g β)‖ ^ 2
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
  have htotal : 2 * (p - 1) * M =
      ∑ r : ZMod p, ∑ s : ZMod p, moment r s := by
    simpa only [G, coeff, moment, M] using
      squarefree_absolute_moment_pairwise p m hpm f hβ ι
  have htotal_lt :
      ∑ r : ZMod p, ∑ s : ZMod p, moment r s <
        4 * (p - 1) := by
    rw [← htotal]
    change M < 2 at hM
    have hpR : (1 : ℝ) < p := by
      exact_mod_cast (Fact.out : Nat.Prime p).one_lt
    nlinarith
  have heach (r s : ZMod p) (hrs : coeff r ≠ coeff s) : 1 ≤ moment r s := by
    exact OrbitMoments.one_le_absolute_second_moment
      ((squarefreeCoeff_isIntegral (K := K) p m f r).sub
        (squarefreeCoeff_isIntegral (K := K) p m f s))
      (sub_ne_zero.mpr hrs) ι
  have hnonneg (r s : ZMod p) : 0 ≤ moment r s := by
    dsimp [moment]
    positivity
  have hsymm (r s : ZMod p) : moment r s = moment s r := by
    dsimp [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [show coeff r - coeff s = -(coeff s - coeff r) by ring]
    simp only [map_neg, norm_neg]
  have hdiag (r : ZMod p) : moment r r = 0 := by simp [moment]
  have hroot (r s : ZMod p) (hrs : coeff r ≠ coeff s)
      (hlt : moment r s < (3 : ℝ) / 2) :
      IsOfFinOrder (coeff r - coeff s) := by
    apply isOfFinOrder_of_absolute_moment_lt_three_halves (p * m)
      ((squarefreeCoeff_isIntegral (K := K) p m f r).sub
        (squarefreeCoeff_isIntegral (K := K) p m f s))
      (sub_ne_zero.mpr hrs) ι
    simpa only [moment, coeff, G] using hlt
  obtain ⟨r₀, hr₀budget⟩ :=
    exists_squarefree_coeff_with_moment_budget p m hpm f hβ ι
  change ∑ s : ZMod p, moment r₀ s ≤ 2 * M at hr₀budget
  let D : Finset (ZMod p) := Finset.univ.filter fun s => coeff s ≠ coeff r₀
  have hDcard_real : (D.card : ℝ) ≤ ∑ s : ZMod p, moment r₀ s := by
    calc
      (D.card : ℝ) = ∑ s ∈ D, (1 : ℝ) := by simp
      _ ≤ ∑ s ∈ D, moment r₀ s := by
        apply Finset.sum_le_sum
        intro s hs
        exact heach r₀ s (Finset.mem_filter.mp hs).2.symm
      _ ≤ ∑ s ∈ (Finset.univ : Finset (ZMod p)), moment r₀ s := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro s _ _
        exact hnonneg r₀ s
      _ = ∑ s : ZMod p, moment r₀ s := rfl
  have hDcard_lt : (D.card : ℝ) < 4 := by
    change M < 2 at hM
    linarith
  have hDcard_le : D.card ≤ 3 := by
    have : D.card < 4 := by exact_mod_cast hDcard_lt
    omega
  have hweighted : ∑ r : ZMod p, weight r * coeff r = β := by
    calc
      ∑ r : ZMod p, weight r * coeff r =
          ∑ r : ZMod p,
            IsCyclotomicExtension.zeta (p * m) ℚ K ^ r.val *
              residueBlock p m f r := by
        apply Finset.sum_congr rfl
        intro r _
        exact squarefreeWeight_mul_coeff p m f r
      _ = ∑ r ∈ Finset.range p,
          IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
            (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
              (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) := by
        rw [sum_range_eq_sum_zmod]
        rfl
      _ = β := hβ
  have hD_nonempty : D.Nonempty := by
    by_contra hD
    rw [Finset.not_nonempty_iff_eq_empty] at hD
    have hconst (r : ZMod p) : coeff r = coeff r₀ := by
      by_contra hr
      have : r ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      rw [hD] at this
      simp at this
    apply hβ_ne
    rw [← hweighted]
    calc
      ∑ r : ZMod p, weight r * coeff r =
          ∑ r : ZMod p, weight r * coeff r₀ := by
        apply Finset.sum_congr rfl
        intro r _
        rw [hconst r]
      _ = (∑ r : ZMod p, weight r) * coeff r₀ := by rw [Finset.sum_mul]
      _ = 0 := by
        rw [show (∑ r : ZMod p, weight r) = 0 by
          exact sum_squarefreeWeight_eq_zero p m hpm]
        simp
  have hDcard_pos : 0 < D.card := Finset.card_pos.mpr hD_nonempty
  have hDcard_cases : D.card = 1 ∨ D.card = 2 ∨ D.card = 3 := by omega
  have houtside (r : ZMod p) (hrD : r ∉ D) : coeff r = coeff r₀ := by
    by_contra hr
    exact hrD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
  have hshift :
      ∑ r : ZMod p, weight r * (coeff r - coeff r₀) =
        ∑ r : ZMod p, weight r * coeff r := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, sum_squarefreeWeight_eq_zero p m hpm, zero_mul, sub_zero]
  have hformulaD : β = ∑ r ∈ D, weight r * (coeff r - coeff r₀) := by
    rw [← hweighted, ← hshift]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r _ hrD
    rw [houtside r hrD, sub_self, mul_zero]
  have hformula (e b : ZMod p) (heb : e ≠ b)
      (hcommon : ∀ r : ZMod p, r ≠ e → coeff r = coeff b) :
      β = weight e * (coeff e - coeff b) := by
    rw [← hweighted]
    have hshiftb :
        ∑ r : ZMod p, weight r * (coeff r - coeff b) =
          ∑ r : ZMod p, weight r * coeff r := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, sum_squarefreeWeight_eq_zero p m hpm,
        zero_mul, sub_zero]
    rw [← hshiftb]
    apply Finset.sum_eq_single e
    · intro r _ hre
      rw [hcommon r hre, sub_self, mul_zero]
    · intro he
      exact (he (Finset.mem_univ e)).elim
  rcases hDcard_cases with hDone | hDtwo | hDthree
  · obtain ⟨e, hDe⟩ := Finset.card_eq_one.mp hDone
    have he_mem : e ∈ D := by simp [hDe]
    have her₀ : e ≠ r₀ := by
      intro h
      subst e
      exact (Finset.mem_filter.mp he_mem).2 rfl
    have hcommon (r : ZMod p) (hre : r ≠ e) : coeff r = coeff r₀ := by
      by_contra hr
      have hrD : r ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      rw [hDe] at hrD
      exact hre (Finset.mem_singleton.mp hrD)
    exact Or.inl ⟨e, r₀, her₀, hcommon, hformula e r₀ her₀ hcommon⟩
  · obtain ⟨s, t, hst, hD⟩ := Finset.card_eq_two.mp hDtwo
    have hsD : s ∈ D := by simp [hD]
    have htD : t ∈ D := by simp [hD]
    have hsr₀ : s ≠ r₀ := by
      intro h
      subst s
      exact (Finset.mem_filter.mp hsD).2 rfl
    have htr₀ : t ≠ r₀ := by
      intro h
      subst t
      exact (Finset.mem_filter.mp htD).2 rfl
    let C : Finset (ZMod p) := Finset.univ \ D
    have hCD : Disjoint C D := Finset.sdiff_disjoint
    have hCcard : C.card = p - 2 := by
      dsimp [C]
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
        Finset.card_univ, ZMod.card, hDtwo]
    let P : Finset (ZMod p × ZMod p) := C.product D ∪ D.product C
    have hp_ge : 3 ≤ p := by
      have hr₀not : r₀ ∉ D := by simp [D]
      have hproper : D ⊂ (Finset.univ : Finset (ZMod p)) :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun hEq => hr₀not (hEq.symm ▸ Finset.mem_univ r₀)⟩
      have := Finset.card_lt_card hproper
      rw [hDtwo, Finset.card_univ, ZMod.card] at this
      omega
    have hCcoeff (r : ZMod p) (hr : r ∈ C) : coeff r = coeff r₀ :=
      houtside r (Finset.mem_sdiff.mp hr).2
    have hprod_disjoint : Disjoint (C.product D) (D.product C) :=
      Finset.disjoint_product.mpr (Or.inl hCD)
    have hleft :
        ∑ x ∈ C.product D, moment x.1 x.2 =
          (C.card : ℝ) * (moment s r₀ + moment t r₀) := by
      calc
        ∑ x ∈ C.product D, moment x.1 x.2 =
            ∑ a ∈ C, ∑ b ∈ D, moment a b :=
          Finset.sum_product' C D moment
        _ = ∑ a ∈ C, (moment a s + moment a t) := by
          rw [hD]
          simp [hst]
        _ =
            ∑ _a ∈ C, (moment s r₀ + moment t r₀) := by
          apply Finset.sum_congr rfl
          intro a ha
          have ha0 := hCcoeff a ha
          rw [hsymm a s, hsymm a t]
          simp [moment, ha0]
        _ = (C.card : ℝ) * (moment s r₀ + moment t r₀) := by
          simp
          ring
    have hright :
        ∑ x ∈ D.product C, moment x.1 x.2 =
          (C.card : ℝ) * (moment s r₀ + moment t r₀) := by
      calc
        ∑ x ∈ D.product C, moment x.1 x.2 =
            ∑ a ∈ D, ∑ b ∈ C, moment a b :=
          Finset.sum_product' D C moment
        _ = (∑ b ∈ C, moment s b) + ∑ b ∈ C, moment t b := by
          rw [hD]
          simp [hst]
        _ =
            (∑ _b ∈ C, moment s r₀) + ∑ _b ∈ C, moment t r₀ := by
          congr 1 <;> apply Finset.sum_congr rfl <;> intro b hb <;>
            simp [moment, hCcoeff b hb]
        _ = (C.card : ℝ) * (moment s r₀ + moment t r₀) := by simp; ring
    have hPsum :
        ∑ x ∈ P, moment x.1 x.2 =
          2 * (C.card : ℝ) * (moment s r₀ + moment t r₀) := by
      dsimp [P]
      calc
        (∑ x ∈ C.product D ∪ D.product C, moment x.1 x.2) =
            (∑ x ∈ C.product D, moment x.1 x.2) +
              ∑ x ∈ D.product C, moment x.1 x.2 :=
          Finset.sum_union hprod_disjoint
        _ = 2 * (C.card : ℝ) * (moment s r₀ + moment t r₀) := by
          rw [hleft, hright]
          ring
    have hPsum_le :
        ∑ x ∈ P, moment x.1 x.2 ≤
          ∑ r : ZMod p, ∑ u : ZMod p, moment r u := by
      calc
        ∑ x ∈ P, moment x.1 x.2 ≤
            ∑ x ∈ (Finset.univ : Finset (ZMod p × ZMod p)), moment x.1 x.2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro x _ _
          exact hnonneg x.1 x.2
        _ = ∑ r : ZMod p, ∑ u : ZMod p, moment r u := by
          rw [Fintype.sum_prod_type]
    have hform : β = weight s * (coeff s - coeff r₀) +
        weight t * (coeff t - coeff r₀) := by
      rw [hformulaD, hD]
      simp [hst]
    by_cases hp3 : p = 3
    · subst p
      by_cases hstcoeff : coeff s = coeff t
      · let C₃ : Finset (ZMod 3) := Finset.univ \ D
        have hC₃card : C₃.card = 1 := by
          dsimp [C₃]
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
            Finset.card_univ, ZMod.card, hDtwo]
        obtain ⟨u, hCu⟩ := Finset.card_eq_one.mp hC₃card
        have hr₀C : r₀ ∈ C₃ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [D]⟩
        have hu : u = r₀ := by
          rw [hCu] at hr₀C
          exact (Finset.mem_singleton.mp hr₀C).symm
        have hcommon (r : ZMod 3) (hr : r ≠ r₀) : coeff r = coeff s := by
          have hrD : r ∈ D := by
            by_contra hrnot
            have hrC : r ∈ C₃ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrnot⟩
            rw [hCu] at hrC
            exact hr (Finset.mem_singleton.mp hrC |>.trans hu)
          rw [hD] at hrD
          rcases Finset.mem_insert.mp hrD with rfl | hrT
          · rfl
          · have : r = t := Finset.mem_singleton.mp hrT
            subst r
            exact hstcoeff.symm
        exact Or.inl ⟨r₀, s, hsr₀.symm, hcommon,
          hformula r₀ s hsr₀.symm hcommon⟩
      · have huniv : (Finset.univ : Finset (ZMod 3)) = {r₀, s, t} := by
          symm
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          simp [ZMod.card, hsr₀.symm, htr₀.symm, hst]
        have htotal_expanded :
            moment r₀ r₀ + (moment r₀ s + moment r₀ t) +
              (moment s r₀ + (moment s s + moment s t) +
                (moment t r₀ + (moment t s + moment t t))) < 8 := by
          norm_num at htotal_lt
          simpa [huniv, hsr₀.symm, htr₀.symm, hst] using htotal_lt
        have hc₀s : coeff r₀ ≠ coeff s := (Finset.mem_filter.mp hsD).2.symm
        have hc₀t : coeff r₀ ≠ coeff t := (Finset.mem_filter.mp htD).2.symm
        have hdiag0 : moment r₀ r₀ = 0 ∧ moment s s = 0 ∧ moment t t = 0 :=
          ⟨hdiag r₀, hdiag s, hdiag t⟩
        have hsum_lt : moment s r₀ + moment t r₀ + moment s t < 4 := by
          rcases hdiag0 with ⟨hr0, hs0, ht0⟩
          rw [hr0, hs0, ht0, hsymm r₀ s, hsymm r₀ t, hsymm t s] at htotal_expanded
          nlinarith
        have hs_one : 1 ≤ moment s r₀ := heach s r₀ (Finset.mem_filter.mp hsD).2
        have ht_one : 1 ≤ moment t r₀ := heach t r₀ (Finset.mem_filter.mp htD).2
        have hst_one : 1 ≤ moment s t := heach s t hstcoeff
        have hpairs :
            (moment s r₀ < (3 : ℝ) / 2 ∧ moment t r₀ < (3 : ℝ) / 2) ∨
            (moment s r₀ < (3 : ℝ) / 2 ∧ moment s t < (3 : ℝ) / 2) ∨
            (moment t r₀ < (3 : ℝ) / 2 ∧ moment s t < (3 : ℝ) / 2) := by
          by_cases hslt : moment s r₀ < (3 : ℝ) / 2
          · by_cases htlt : moment t r₀ < (3 : ℝ) / 2
            · exact Or.inl ⟨hslt, htlt⟩
            · right; left
              push Not at htlt
              exact ⟨hslt, by nlinarith⟩
          · push Not at hslt
            right; right
            constructor <;> nlinarith
        have hweights : weight r₀ + weight s + weight t = 0 := by
          have hz := sum_squarefreeWeight_eq_zero (K := K) 3 m hpm
          rw [huniv] at hz
          change squarefreeWeight (K := K) 3 m r₀ +
            squarefreeWeight (K := K) 3 m s +
              squarefreeWeight (K := K) 3 m t = 0
          rw [add_assoc]
          simpa [hsr₀.symm, htr₀.symm, hst] using hz
        rcases hpairs with hab | hac | hbc
        · have hsroot := hroot s r₀ (Finset.mem_filter.mp hsD).2 hab.1
          have htroot := hroot t r₀ (Finset.mem_filter.mp htD).2 hab.2
          exact Or.inr ⟨weight s * (coeff s - coeff r₀),
            weight t * (coeff t - coeff r₀),
            (squarefreeWeight_isOfFinOrder (K := K) 3 m s).mul hsroot,
            (squarefreeWeight_isOfFinOrder (K := K) 3 m t).mul htroot, hform⟩
        · have hsroot := hroot s r₀ (Finset.mem_filter.mp hsD).2 hac.1
          have hstroot := hroot s t hstcoeff hac.2
          have hws : weight s + weight t = -weight r₀ := by
            linear_combination hweights
          have hform' : β = (-weight r₀) * (coeff s - coeff r₀) +
              weight t * (coeff t - coeff s) := by
            rw [hform, ← hws]
            ring
          have hnegweight : IsOfFinOrder (-weight r₀) := by
            simpa only [neg_one_mul] using
              finOrder_neg_one.mul
                (squarefreeWeight_isOfFinOrder (K := K) 3 m r₀)
          have htsroot : IsOfFinOrder (coeff t - coeff s) := by
            simpa only [neg_one_mul, neg_sub] using finOrder_neg_one.mul hstroot
          exact Or.inr ⟨(-weight r₀) * (coeff s - coeff r₀),
            weight t * (coeff t - coeff s),
            hnegweight.mul hsroot,
            (squarefreeWeight_isOfFinOrder (K := K) 3 m t).mul htsroot, hform'⟩
        · have htroot := hroot t r₀ (Finset.mem_filter.mp htD).2 hbc.1
          have hstroot := hroot s t hstcoeff hbc.2
          have hwt : weight s + weight t = -weight r₀ := by
            linear_combination hweights
          have hform' : β = (-weight r₀) * (coeff t - coeff r₀) +
              weight s * (coeff s - coeff t) := by
            rw [hform, ← hwt]
            ring
          have hnegweight : IsOfFinOrder (-weight r₀) := by
            simpa only [neg_one_mul] using
              finOrder_neg_one.mul
                (squarefreeWeight_isOfFinOrder (K := K) 3 m r₀)
          exact Or.inr ⟨(-weight r₀) * (coeff t - coeff r₀),
            weight s * (coeff s - coeff t),
            hnegweight.mul htroot,
            (squarefreeWeight_isOfFinOrder (K := K) 3 m s).mul hstroot, hform'⟩
    · have hp5 : 5 ≤ p := by
        have hpprime := (Fact.out : Nat.Prime p)
        have hp_ne_four : p ≠ 4 := by
          intro hp4
          subst p
          norm_num at hpprime
        omega
      have hcastC : (C.card : ℝ) = (p : ℝ) - 2 := by
        rw [hCcard, Nat.cast_sub (by omega : 2 ≤ p)]
        norm_num
      rw [hPsum, hcastC] at hPsum_le
      by_cases hstcoeff : coeff s = coeff t
      · have hm_eq : moment t r₀ = moment s r₀ := by simp [moment, hstcoeff]
        have hs_lt : moment s r₀ < (3 : ℝ) / 2 := by
          have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
          rw [hm_eq] at hPsum_le
          nlinarith [htotal_lt]
        let d : K := coeff s - coeff r₀
        have hdroot := hroot s r₀ (Finset.mem_filter.mp hsD).2 hs_lt
        have hform' : β = weight s * d + weight t * d := by
          rw [hform]
          simp [d, hstcoeff]
        exact Or.inr ⟨weight s * d, weight t * d,
          (squarefreeWeight_isOfFinOrder (K := K) p m s).mul hdroot,
          (squarefreeWeight_isOfFinOrder (K := K) p m t).mul hdroot, hform'⟩
      · let Q : Finset (ZMod p × ZMod p) := P ∪ {(s, t), (t, s)}
        have hpair_disjoint : Disjoint P {(s, t), (t, s)} := by
          rw [Finset.disjoint_left]
          intro x hxP hxPair
          dsimp [P] at hxP
          rcases Finset.mem_union.mp hxP with hx | hx
          · obtain ⟨hxC, hxD⟩ := Finset.mem_product.mp hx
            rcases Finset.mem_insert.mp hxPair with rfl | hyx
            · exact (Finset.disjoint_left.mp hCD hxC hsD).elim
            · have : x = (t, s) := Finset.mem_singleton.mp hyx
              subst x
              exact (Finset.disjoint_left.mp hCD hxC htD).elim
          · obtain ⟨hxD, hxC⟩ := Finset.mem_product.mp hx
            rcases Finset.mem_insert.mp hxPair with rfl | hyx
            · exact (Finset.disjoint_left.mp hCD hxC htD).elim
            · have : x = (t, s) := Finset.mem_singleton.mp hyx
              subst x
              exact (Finset.disjoint_left.mp hCD hxC hsD).elim
        have hQsum :
            ∑ x ∈ Q, moment x.1 x.2 =
              2 * (C.card : ℝ) * (moment s r₀ + moment t r₀) +
                2 * moment s t := by
          dsimp [Q]
          rw [Finset.sum_union hpair_disjoint, hPsum]
          simp [hst, hsymm t s]
          ring
        have hQsum_le :
            ∑ x ∈ Q, moment x.1 x.2 ≤
              ∑ r : ZMod p, ∑ u : ZMod p, moment r u := by
          calc
            ∑ x ∈ Q, moment x.1 x.2 ≤
                ∑ x ∈ (Finset.univ : Finset (ZMod p × ZMod p)),
                  moment x.1 x.2 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              intro x _ _
              exact hnonneg x.1 x.2
            _ = ∑ r : ZMod p, ∑ u : ZMod p, moment r u := by
              rw [Fintype.sum_prod_type]
        rw [hQsum, hcastC] at hQsum_le
        have hs_one : 1 ≤ moment s r₀ :=
          heach s r₀ (Finset.mem_filter.mp hsD).2
        have ht_one : 1 ≤ moment t r₀ :=
          heach t r₀ (Finset.mem_filter.mp htD).2
        have hst_one : 1 ≤ moment s t := heach s t hstcoeff
        have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
        have hs_lt : moment s r₀ < (3 : ℝ) / 2 := by
          nlinarith [htotal_lt]
        have ht_lt : moment t r₀ < (3 : ℝ) / 2 := by
          nlinarith [htotal_lt]
        have hsroot := hroot s r₀ (Finset.mem_filter.mp hsD).2 hs_lt
        have htroot := hroot t r₀ (Finset.mem_filter.mp htD).2 ht_lt
        exact Or.inr ⟨weight s * (coeff s - coeff r₀),
          weight t * (coeff t - coeff r₀),
          (squarefreeWeight_isOfFinOrder (K := K) p m s).mul hsroot,
          (squarefreeWeight_isOfFinOrder (K := K) p m t).mul htroot, hform⟩
  · obtain ⟨s, t, u, hst, hsu, htu, hD⟩ := Finset.card_eq_three.mp hDthree
    have hsD : s ∈ D := by simp [hD]
    have htD : t ∈ D := by simp [hD]
    have huD : u ∈ D := by simp [hD]
    let C : Finset (ZMod p) := Finset.univ \ D
    have hCD : Disjoint C D := Finset.sdiff_disjoint
    have hCcard : C.card = p - 3 := by
      dsimp [C]
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
        Finset.card_univ, ZMod.card, hDthree]
    let P : Finset (ZMod p × ZMod p) := C.product D ∪ D.product C
    have hPcard : P.card = 6 * (p - 3) := by
      calc
        P.card = 2 * C.card * D.card := card_cross_pairs C D hCD
        _ = 6 * (p - 3) := by rw [hCcard, hDthree]; ring
    have hPdiff (x : ZMod p × ZMod p) (hx : x ∈ P) : coeff x.1 ≠ coeff x.2 := by
      dsimp [P] at hx
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_product] at hx
      rcases hx with ⟨hxC, hxD⟩ | ⟨hxD, hxC⟩
      · rw [houtside x.1 (Finset.mem_sdiff.mp hxC).2]
        exact (Finset.mem_filter.mp hxD).2.symm
      · rw [houtside x.2 (Finset.mem_sdiff.mp hxC).2]
        exact (Finset.mem_filter.mp hxD).2
    have hPmoment : (P.card : ℝ) ≤
        ∑ r : ZMod p, ∑ v : ZMod p, moment r v := by
      simpa using sum_pairwise_lower_of_subset moment P 1
        (fun x hx => heach x.1 x.2 (hPdiff x hx)) hnonneg
    rw [hPcard] at hPmoment
    have hp_ge : 5 ≤ p := by
      have hr₀not : r₀ ∉ D := by simp [D]
      have hproper : D ⊂ (Finset.univ : Finset (ZMod p)) :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun hEq => hr₀not (hEq.symm ▸ Finset.mem_univ r₀)⟩
      have := Finset.card_lt_card hproper
      rw [hDthree, Finset.card_univ, ZMod.card] at this
      have hpprime := (Fact.out : Nat.Prime p)
      have hp_ne_four : p ≠ 4 := by
        intro hp4
        subst p
        norm_num at hpprime
      omega
    have hp_le : p ≤ 5 := by
      have hcast : ((6 * (p - 3) : ℕ) : ℝ) = 6 * ((p : ℝ) - 3) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ p)]
        norm_num
      rw [hcast] at hPmoment
      have hpR : (p : ℝ) < 7 := by nlinarith [htotal_lt]
      have hpNat : p < 7 := by exact_mod_cast hpR
      have hp_ne_six : p ≠ 6 := by
        have hpprime := (Fact.out : Nat.Prime p)
        intro hp6
        subst p
        norm_num at hpprime
      omega
    have hp5 : p = 5 := by omega
    subst p
    have htwo_internal_pairs_contradiction
        (x y z : ZMod 5) (hxD : x ∈ D) (hyD : y ∈ D) (hzD : z ∈ D)
        (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
        (hcxy : coeff x ≠ coeff y) (hcxz : coeff x ≠ coeff z) : False := by
      let R : Finset (ZMod 5 × ZMod 5) := {(x, y), (y, x), (x, z), (z, x)}
      have hRcard : R.card = 4 := by
        dsimp [R]
        simp [hxy, hxz, hyz]
      have hPR : Disjoint P R := by
        rw [Finset.disjoint_left]
        intro q hqP hqR
        dsimp [P] at hqP
        rcases Finset.mem_union.mp hqP with hq | hq
        · obtain ⟨hqC, hqD⟩ := Finset.mem_product.mp hq
          have hfirstD : q.1 ∈ D := by
            dsimp [R] at hqR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hqR
            rcases hqR with rfl | rfl | rfl | rfl
            · exact hxD
            · exact hyD
            · exact hxD
            · exact hzD
          exact (Finset.disjoint_left.mp hCD hqC hfirstD).elim
        · obtain ⟨hqD, hqC⟩ := Finset.mem_product.mp hq
          have hsecondD : q.2 ∈ D := by
            dsimp [R] at hqR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hqR
            rcases hqR with rfl | rfl | rfl | rfl
            · exact hyD
            · exact hxD
            · exact hzD
            · exact hxD
          exact (Finset.disjoint_left.mp hCD hqC hsecondD).elim
      let Q : Finset (ZMod 5 × ZMod 5) := P ∪ R
      have hQcard : Q.card = 16 := by
        dsimp [Q]
        rw [Finset.card_union_of_disjoint hPR, hPcard, hRcard]
      have hQdiff (q : ZMod 5 × ZMod 5) (hq : q ∈ Q) :
          coeff q.1 ≠ coeff q.2 := by
        rcases Finset.mem_union.mp hq with hqP | hqR
        · exact hPdiff q hqP
        · dsimp [R] at hqR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqR
          rcases hqR with rfl | rfl | rfl | rfl
          · exact hcxy
          · exact hcxy.symm
          · exact hcxz
          · exact hcxz.symm
      have hQmoment : (Q.card : ℝ) ≤
          ∑ r : ZMod 5, ∑ v : ZMod 5, moment r v := by
        simpa using sum_pairwise_lower_of_subset moment Q 1
          (fun q hq => heach q.1 q.2 (hQdiff q hq)) hnonneg
      rw [hQcard] at hQmoment
      norm_num at hQmoment htotal_lt
      linarith
    have hsame_st : coeff s = coeff t := by
      by_contra hne
      by_cases hsucoeff : coeff s = coeff u
      · have htune : coeff t ≠ coeff u := by
          intro htucoeff
          exact hne (hsucoeff.trans htucoeff.symm)
        exact htwo_internal_pairs_contradiction t s u htD hsD huD
          hst.symm htu hsu (Ne.symm hne) htune
      · exact htwo_internal_pairs_contradiction s t u hsD htD huD
          hst hsu htu hne hsucoeff
    have hsame_su : coeff s = coeff u := by
      by_contra hne
      have htune : coeff t ≠ coeff u := by
        intro htucoeff
        exact hne (hsame_st.trans htucoeff)
      exact htwo_internal_pairs_contradiction u s t huD hsD htD
        hsu.symm htu.symm hst (Ne.symm hne) (Ne.symm htune)
    have hsr₀ : coeff s ≠ coeff r₀ := (Finset.mem_filter.mp hsD).2
    have hPq (x : ZMod 5 × ZMod 5) (hx : x ∈ P) :
        moment s r₀ ≤ moment x.1 x.2 := by
      dsimp [P] at hx
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_product] at hx
      rcases hx with ⟨hxC, hxD⟩ | ⟨hxD, hxC⟩
      · have hbase := houtside x.1 (Finset.mem_sdiff.mp hxC).2
        have hxval : coeff x.2 = coeff s := by
          rw [hD] at hxD
          rcases Finset.mem_insert.mp hxD with rfl | hrest
          · rfl
          · rcases Finset.mem_insert.mp hrest with rfl | hu
            · exact hsame_st.symm
            · have : x.2 = u := Finset.mem_singleton.mp hu
              rw [this, hsame_su]
        exact (calc
          moment s r₀ = moment r₀ s := hsymm s r₀
          _ = moment x.1 x.2 := by simp [moment, hbase, hxval]).le
      · have hbase := houtside x.2 (Finset.mem_sdiff.mp hxC).2
        have hxval : coeff x.1 = coeff s := by
          rw [hD] at hxD
          rcases Finset.mem_insert.mp hxD with rfl | hrest
          · rfl
          · rcases Finset.mem_insert.mp hrest with rfl | hu
            · exact hsame_st.symm
            · have : x.1 = u := Finset.mem_singleton.mp hu
              rw [this, hsame_su]
        have hrhs : moment x.1 x.2 = moment s r₀ := by
          simp [moment, hbase, hxval]
        rw [hrhs]
    have hscaled := sum_pairwise_lower_of_subset moment P (moment s r₀) hPq hnonneg
    rw [hPcard] at hscaled
    have hd_lt : moment s r₀ < (3 : ℝ) / 2 := by
      norm_num at htotal_lt hscaled
      nlinarith
    have hdroot := hroot s r₀ hsr₀ hd_lt
    have hCcard_two : C.card = 2 := by simpa using hCcard
    obtain ⟨v, w, hvw, hC⟩ := Finset.card_eq_two.mp hCcard_two
    have hsum_split :
        ∑ r ∈ D, weight r = -(∑ r ∈ C, weight r) := by
      have hunion : C ∪ D = (Finset.univ : Finset (ZMod 5)) := by
        dsimp [C, D]
        ext r
        simp
      have hsumzero := sum_squarefreeWeight_eq_zero (K := K) 5 m hpm
      rw [← hunion, Finset.sum_union hCD] at hsumzero
      linear_combination hsumzero
    let d : K := coeff s - coeff r₀
    have hformD : β = (∑ r ∈ D, weight r) * d := by
      rw [hformulaD, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      have hrval : coeff r = coeff s := by
        rw [hD] at hr
        rcases Finset.mem_insert.mp hr with rfl | hrest
        · rfl
        · rcases Finset.mem_insert.mp hrest with rfl | hu
          · exact hsame_st.symm
          · have : r = u := Finset.mem_singleton.mp hu
            subst r
            exact hsame_su.symm
      rw [hrval]
    have hform : β = (-weight v * d) + (-weight w * d) := by
      rw [hformD, hsum_split, hC]
      simp [hvw]
      ring
    have hvroot : IsOfFinOrder (-weight v * d) := by
      simpa [d, mul_assoc] using
        (finOrder_neg_one.mul
          (squarefreeWeight_isOfFinOrder (K := K) 5 m v)).mul hdroot
    have hwroot : IsOfFinOrder (-weight w * d) := by
      simpa [d, mul_assoc] using
        (finOrder_neg_one.mul
          (squarefreeWeight_isOfFinOrder (K := K) 5 m w)).mul hdroot
    exact Or.inr ⟨-weight v * d, -weight w * d, hvroot, hwroot, hform⟩

theorem isOfFinOrder_or_isSumOfTwoRootsOfUnity_of_absolute_moment_lt_two
    (n : ℕ) :
    ∀ {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
      [NeZero n] [IsCyclotomicExtension {n} ℚ K] {β : K},
      IsIntegral ℤ β → β ≠ 0 → (ι : K →+* ℂ) →
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 2 →
          IsOfFinOrder β ∨ IsSumOfTwoRootsOfUnity β := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro K _ _ _ _ _ β hβ_int hβ_ne ι hβ_moment
      letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
      by_cases hn : n = 1
      · subst n
        obtain ⟨f, hfdeg, hβ⟩ :=
          CyclotomicRepresentation.exists_int_polynomial_eval_zeta_eq 1 hβ_int
        have hf0 : f.natDegree = 0 := by
          norm_num at hfdeg
          omega
        have hfC := Polynomial.eq_C_of_natDegree_eq_zero hf0
        rw [hfC, Polynomial.eval₂_C] at hβ
        let z : ℤ := f.coeff 0
        have hβz : (z : K) = β := by simpa [z] using hβ
        have hz_ne : z ≠ 0 := by
          intro hz
          apply hβ_ne
          rw [← hβz, hz]
          simp
        have hz_sq : (z : ℝ) ^ 2 < 2 := by
          rw [← absolute_moment_intCast z ι, hβz]
          exact hβ_moment
        have hzabs_lt : |z| < 2 := by
          have hzabs_nonneg : (0 : ℝ) ≤ (|z| : ℤ) := by positivity
          have hzabs_sq : (((|z| : ℤ) : ℝ)) ^ 2 = (z : ℝ) ^ 2 := by
            norm_num [sq_abs]
          have hzabs_lt_real : ((|z| : ℤ) : ℝ) < 2 := by
            nlinarith
          exact_mod_cast hzabs_lt_real
        have hz_bounds := abs_lt.mp hzabs_lt
        have hz : z = 1 ∨ z = -1 := by omega
        left
        rcases hz with hz | hz
        · rw [← hβz, hz, isOfFinOrder_iff_pow_eq_one]
          exact ⟨1, by norm_num⟩
        · rw [← hβz, hz, isOfFinOrder_iff_pow_eq_one]
          exact ⟨2, by norm_num⟩
      obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd hn
      obtain ⟨m, rfl⟩ := hpdiv
      letI : NeZero p := ⟨hp.ne_zero⟩
      letI : Fact p.Prime := ⟨hp⟩
      have hm_ne : m ≠ 0 := by
        intro hm
        subst m
        exact (NeZero.ne (p * 0)) (by simp)
      letI : NeZero m := ⟨hm_ne⟩
      have hm_lt : m < p * m := by
        simpa using (Nat.mul_lt_mul_right (NeZero.pos m)).2 hp.one_lt
      obtain ⟨f, -, hdecomp⟩ :=
        CyclotomicRepresentation.exists_int_polynomial_residue_decomposition
          (p * m) hβ_int
      have hβ_decomp := hdecomp p hp.pos
      let F := lowerCyclotomicField (K := K) p m
      letI : IsCyclotomicExtension {m} ℚ F :=
        lowerCyclotomicField_isCyclotomic p m
      by_cases hpm : p ∣ m
      · obtain ⟨e, he_ne, -, hformula, he_lower⟩ :=
          exists_repeated_one_term_descent_of_moment_lt_two
            p m hpm f hβ_decomp hβ_ne ι hβ_moment
        let γ : F := ⟨residueBlock (K := K) p m f e, he_lower⟩
        have hγ_int : IsIntegral ℤ γ :=
          isIntegral_intermediateField_of_isIntegral_val F γ
            (residueBlock_isIntegral (K := K) p m f e)
        have hγ_ne : γ ≠ 0 := by
          intro hγ
          apply he_ne
          exact congrArg Subtype.val hγ
        have hu : IsOfFinOrder
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ e.val) :=
          ((IsCyclotomicExtension.zeta_spec (p * m) ℚ K).isOfFinOrder
            (NeZero.ne (p * m))).pow
        have hγ_coe : algebraMap F K γ = residueBlock (K := K) p m f e := rfl
        let ιF : F →+* ℂ := ι.comp (algebraMap F K)
        have hγ_moment :
            (Fintype.card (F ≃ₐ[ℚ] F) : ℝ)⁻¹ *
                ∑ a : F ≃ₐ[ℚ] F, ‖ιF (a γ)‖ ^ 2 < 2 := by
          rw [← absolute_moment_algebraMap_eq (p * m) m F γ ι, hγ_coe,
            ← absolute_moment_mul_eq_of_isOfFinOrder hu ι, ← hformula]
          exact hβ_moment
        rcases ih m hm_lt hγ_int hγ_ne ιF hγ_moment with hγ_order | hγ_two
        · left
          have hγ_order_K : IsOfFinOrder (algebraMap F K γ) :=
            isOfFinOrder_map_of_injective (algebraMap F K).toMonoidHom hγ_order
          rw [hformula]
          exact hu.mul (by simpa only [hγ_coe] using hγ_order_K)
        · right
          rw [hformula]
          apply isSumOfTwoRootsOfUnity_mul_left hu
          have hγ_two_K := isSumOfTwoRootsOfUnity_map (algebraMap F K) hγ_two
          simpa only [hγ_coe] using hγ_two_K
      · have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hpm
        rcases exists_squarefree_one_term_or_sum_two_of_moment_lt_two
            p m hcop f hβ_decomp hβ_ne ι hβ_moment with hdescent | hβ_two
        · obtain ⟨e, r₀, -, -, hformula⟩ := hdescent
          have he_lower := squarefreeCoeff_mem_lower (K := K) p m hcop f e
          have hr₀_lower := squarefreeCoeff_mem_lower (K := K) p m hcop f r₀
          let γ : F := ⟨squarefreeCoeff (K := K) p m f e -
            squarefreeCoeff (K := K) p m f r₀, sub_mem he_lower hr₀_lower⟩
          have hγ_int : IsIntegral ℤ γ :=
            isIntegral_intermediateField_of_isIntegral_val F γ
              ((squarefreeCoeff_isIntegral (K := K) p m f e).sub
                (squarefreeCoeff_isIntegral (K := K) p m f r₀))
          have hu := squarefreeWeight_isOfFinOrder (K := K) p m e
          have hγ_ne : γ ≠ 0 := by
            intro hγ
            apply hβ_ne
            rw [hformula]
            have hval := congrArg Subtype.val hγ
            change squarefreeCoeff (K := K) p m f e -
                squarefreeCoeff (K := K) p m f r₀ = 0 at hval
            rw [hval, mul_zero]
          have hγ_coe : algebraMap F K γ =
              squarefreeCoeff (K := K) p m f e -
                squarefreeCoeff (K := K) p m f r₀ := rfl
          let ιF : F →+* ℂ := ι.comp (algebraMap F K)
          have hγ_moment :
              (Fintype.card (F ≃ₐ[ℚ] F) : ℝ)⁻¹ *
                  ∑ a : F ≃ₐ[ℚ] F, ‖ιF (a γ)‖ ^ 2 < 2 := by
            rw [← absolute_moment_algebraMap_eq (p * m) m F γ ι, hγ_coe,
              ← absolute_moment_mul_eq_of_isOfFinOrder hu ι, ← hformula]
            exact hβ_moment
          rcases ih m hm_lt hγ_int hγ_ne ιF hγ_moment with hγ_order | hγ_two
          · left
            have hγ_order_K : IsOfFinOrder (algebraMap F K γ) :=
              isOfFinOrder_map_of_injective (algebraMap F K).toMonoidHom hγ_order
            rw [hformula]
            exact hu.mul (by simpa only [hγ_coe] using hγ_order_K)
          · right
            rw [hformula]
            apply isSumOfTwoRootsOfUnity_mul_left hu
            have hγ_two_K := isSumOfTwoRootsOfUnity_map (algebraMap F K) hγ_two
            simpa only [hγ_coe] using hγ_two_K
        · exact Or.inr hβ_two

theorem isOfFinOrder_or_isSumOfTwoRootsOfUnity_of_absolute_moment_lt_five_thirds
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β) (hβ_ne : β ≠ 0)
    (ι : K →+* ℂ)
    (hβ_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (5 : ℝ) / 3) :
    IsOfFinOrder β ∨ IsSumOfTwoRootsOfUnity β := by
  apply isOfFinOrder_or_isSumOfTwoRootsOfUnity_of_absolute_moment_lt_two
    n hβ_int hβ_ne ι
  exact hβ_moment.trans (by norm_num)

lemma house_eq_one_of_isOfFinOrder
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {u : K} (hu : IsOfFinOrder u) : house u = 1 := by
  calc
    house u = house (1 : K) := by
      simpa using (house_mul_eq_of_isOfFinOrder (x := (1 : K)) hu)
    _ = 1 := by
      simpa using (NumberField.house_intCast (K := K) (1 : ℤ))

lemma house_le_two_of_isSumOfTwoRootsOfUnity
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {x : K} (hx : IsSumOfTwoRootsOfUnity x) : house x ≤ 2 := by
  obtain ⟨u, v, hu, hv, rfl⟩ := hx
  calc
    house (u + v) ≤ house u + house v := NumberField.house_add_le u v
    _ = 2 := by
      rw [house_eq_one_of_isOfFinOrder hu, house_eq_one_of_isOfFinOrder hv]
      norm_num

theorem house_le_two_of_absolute_moment_lt_two
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β) (hβ_ne : β ≠ 0)
    (ι : K →+* ℂ)
    (hβ_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 2) :
    house β ≤ 2 := by
  rcases isOfFinOrder_or_isSumOfTwoRootsOfUnity_of_absolute_moment_lt_two
      n hβ_int hβ_ne ι hβ_moment with hβ_order | hβ_two
  · rw [house_eq_one_of_isOfFinOrder hβ_order]
    norm_num
  · exact house_le_two_of_isSumOfTwoRootsOfUnity hβ_two

theorem two_le_absolute_moment_of_two_lt_house
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β) (hβ_ne : β ≠ 0)
    (ι : K →+* ℂ) (hβ_house : 2 < house β) :
    2 ≤ (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 := by
  by_contra hmoment
  push Not at hmoment
  have hhouse := house_le_two_of_absolute_moment_lt_two
    n hβ_int hβ_ne ι hmoment
  linarith

theorem house_le_two_of_absolute_moment_lt_five_thirds
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β) (hβ_ne : β ≠ 0)
    (ι : K →+* ℂ)
    (hβ_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (5 : ℝ) / 3) :
    house β ≤ 2 := by
  rcases isOfFinOrder_or_isSumOfTwoRootsOfUnity_of_absolute_moment_lt_five_thirds
      n hβ_int hβ_ne ι hβ_moment with hβ_order | hβ_two
  · rw [house_eq_one_of_isOfFinOrder hβ_order]
    norm_num
  · exact house_le_two_of_isSumOfTwoRootsOfUnity hβ_two

end Submission.Cassels
