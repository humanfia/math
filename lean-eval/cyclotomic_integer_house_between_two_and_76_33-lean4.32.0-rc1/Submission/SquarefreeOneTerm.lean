import Submission.SquarefreeCassels

namespace Submission.Cassels

open NumberField
open scoped ZMod

theorem exists_squarefree_one_term_descent_of_moment_lt_three_halves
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
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (3 : ℝ) / 2) :
    ∃ e r₀ : ZMod p,
      e ≠ r₀ ∧
      (∀ r : ZMod p, r ≠ e →
        squarefreeCoeff (K := K) p m f r = squarefreeCoeff (K := K) p m f r₀) ∧
      β = squarefreeWeight (K := K) p m e *
        (squarefreeCoeff (K := K) p m f e -
          squarefreeCoeff (K := K) p m f r₀) := by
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
      ∑ r : ZMod p, ∑ s : ZMod p, moment r s < 3 * (p - 1) := by
    rw [← htotal]
    change M < (3 : ℝ) / 2 at hM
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
  have hDcard_lt : (D.card : ℝ) < 3 := by
    change M < (3 : ℝ) / 2 at hM
    linarith
  have hDcard_lt_nat : D.card < 3 := by exact_mod_cast hDcard_lt
  have hDcard_le : D.card ≤ 2 := by omega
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
  have hDcard_cases : D.card = 1 ∨ D.card = 2 := by omega
  have hformula (e b : ZMod p) (heb : e ≠ b)
      (hcommon : ∀ r : ZMod p, r ≠ e → coeff r = coeff b) :
      β = weight e * (coeff e - coeff b) := by
    rw [← hweighted]
    have hshift :
        ∑ r : ZMod p, weight r * (coeff r - coeff b) =
          ∑ r : ZMod p, weight r * coeff r := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, sum_squarefreeWeight_eq_zero p m hpm, zero_mul, sub_zero]
    rw [← hshift]
    apply Finset.sum_eq_single e
    · intro r _ hre
      rw [hcommon r hre, sub_self, mul_zero]
    · intro he
      exact (he (Finset.mem_univ e)).elim
  rcases hDcard_cases with hDone | hDtwo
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
      simp only [Finset.mem_singleton] at hrD
      exact hre hrD
    exact ⟨e, r₀, her₀, hcommon, hformula e r₀ her₀ hcommon⟩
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
    have houtside (r : ZMod p) (hrD : r ∉ D) : coeff r = coeff r₀ := by
      by_contra hr
      exact hrD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
    have hD_lt_p : D.card < p := by
      have hr₀_not : r₀ ∉ D := by simp [D]
      have hproper : D ⊂ (Finset.univ : Finset (ZMod p)) :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun hEq => hr₀_not (hEq.symm ▸ Finset.mem_univ r₀)⟩
      have := Finset.card_lt_card hproper
      simpa [ZMod.card] using this
    have hp3 : 3 ≤ p := by omega
    by_cases hp_eq : p = 3
    · subst p
      by_cases hstcoeff : coeff s = coeff t
      · let C : Finset (ZMod 3) := Finset.univ \ D
        have hCcard : C.card = 1 := by
          dsimp [C]
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
            Finset.card_univ, ZMod.card, hDtwo]
        obtain ⟨u, hCu⟩ := Finset.card_eq_one.mp hCcard
        have hr₀C : r₀ ∈ C := by
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [D]⟩
        have hu : u = r₀ := by
          rw [hCu] at hr₀C
          exact (Finset.mem_singleton.mp hr₀C).symm
        have hC : C = {r₀} := by simpa [hu] using hCu
        have hcommon (r : ZMod 3) (hr : r ≠ r₀) : coeff r = coeff s := by
          have hrD : r ∈ D := by
            by_contra hrnot
            have hrC : r ∈ C :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrnot⟩
            rw [hC] at hrC
            exact hr (Finset.mem_singleton.mp hrC)
          rw [hD] at hrD
          rcases Finset.mem_insert.mp hrD with rfl | hrT
          · rfl
          · have : r = t := Finset.mem_singleton.mp hrT
            subst r
            exact hstcoeff.symm
        exact ⟨r₀, s, hsr₀.symm, hcommon,
          hformula r₀ s hsr₀.symm hcommon⟩
      · have huniv : (Finset.univ : Finset (ZMod 3)) = {r₀, s, t} := by
          symm
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          have hr₀s : r₀ ≠ s := hsr₀.symm
          have hr₀t : r₀ ≠ t := htr₀.symm
          simp [ZMod.card, hr₀s, hr₀t, hst]
        have htotal_ge : (6 : ℝ) ≤
            ∑ r : ZMod 3, ∑ u : ZMod 3, moment r u := by
          rw [show (∑ r : ZMod 3, ∑ u : ZMod 3, moment r u) =
              ∑ r ∈ ({r₀, s, t} : Finset (ZMod 3)),
                ∑ u ∈ ({r₀, s, t} : Finset (ZMod 3)), moment r u by
            simp only [← huniv]]
          have hr₀s : r₀ ≠ s := hsr₀.symm
          have hr₀t : r₀ ≠ t := htr₀.symm
          simp only [Finset.sum_insert, Finset.sum_singleton, hr₀s, hr₀t, hst,
            Finset.mem_insert, Finset.mem_singleton, or_false, not_false_eq_true]
          have hc₀s : coeff r₀ ≠ coeff s := (Finset.mem_filter.mp hsD).2.symm
          have hc₀t : coeff r₀ ≠ coeff t := (Finset.mem_filter.mp htD).2.symm
          nlinarith [heach r₀ s hc₀s, heach s r₀ hc₀s.symm,
            heach r₀ t hc₀t, heach t r₀ hc₀t.symm,
            heach s t hstcoeff, heach t s (Ne.symm hstcoeff),
            hnonneg r₀ r₀, hnonneg s s, hnonneg t t]
        have htotal_lt_six :
            (∑ r : ZMod 3, ∑ u : ZMod 3, moment r u) < 6 := by
          norm_num at htotal_lt ⊢
          exact htotal_lt
        linarith
    · have hp5 : 5 ≤ p := by
        have hpprime := (Fact.out : Nat.Prime p)
        have hp_ne4 : p ≠ 4 := by
          intro hp4
          subst p
          norm_num at hpprime
        omega
      let C : Finset (ZMod p) := Finset.univ \ D
      let P : Finset (ZMod p × ZMod p) := C.product D ∪ D.product C
      have hCD : Disjoint C D := Finset.sdiff_disjoint
      have hPcard : P.card = 4 * (p - 2) := by
        dsimp [P]
        rw [Finset.card_union_of_disjoint]
        · simp only [Finset.card_product]
          have hCcard : C.card = p - 2 := by
            dsimp [C]
            rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
              Finset.card_univ, ZMod.card, hDtwo]
          rw [hCcard, hDtwo]
          omega
        · rw [Finset.disjoint_product]
          exact Or.inl hCD
      have hPsubset : P ⊆ (Finset.univ : Finset (ZMod p × ZMod p)) :=
        Finset.subset_univ _
      have hPdiff (x : ZMod p × ZMod p) (hx : x ∈ P) : coeff x.1 ≠ coeff x.2 := by
        dsimp [P] at hx
        rw [Finset.mem_union, Finset.mem_product, Finset.mem_product] at hx
        rcases hx with ⟨hxC, hxD⟩ | ⟨hxD, hxC⟩
        · have hbase := houtside x.1 (Finset.mem_sdiff.mp hxC).2
          have hdiff := (Finset.mem_filter.mp hxD).2
          rw [hbase]
          exact hdiff.symm
        · have hbase := houtside x.2 (Finset.mem_sdiff.mp hxC).2
          have hdiff := (Finset.mem_filter.mp hxD).2
          rw [hbase]
          exact hdiff
      have hPmoment : (P.card : ℝ) ≤
          ∑ r : ZMod p, ∑ u : ZMod p, moment r u := by
        calc
          (P.card : ℝ) = ∑ x ∈ P, (1 : ℝ) := by simp
          _ ≤ ∑ x ∈ P, moment x.1 x.2 := by
            apply Finset.sum_le_sum
            intro x hx
            exact heach x.1 x.2 (hPdiff x hx)
          _ ≤ ∑ x ∈ (Finset.univ : Finset (ZMod p × ZMod p)),
              moment x.1 x.2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hPsubset
            intro x _ _
            exact hnonneg x.1 x.2
          _ = ∑ r : ZMod p, ∑ u : ZMod p, moment r u := by
            rw [Fintype.sum_prod_type]
      rw [hPcard] at hPmoment
      have hcast : ((4 * (p - 2) : ℕ) : ℝ) = 4 * ((p : ℝ) - 2) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ p)]
        norm_num
      rw [hcast] at hPmoment
      have hnum : (3 : ℝ) * (p - 1) ≤ 4 * (p - 2) := by
        have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
        nlinarith
      linarith

end Submission.Cassels
