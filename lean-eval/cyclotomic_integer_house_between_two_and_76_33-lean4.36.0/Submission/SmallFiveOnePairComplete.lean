import Submission.SmallFiveOnePairResidual

namespace Submission.SmallFiveOnePairComplete

open NumberField
open scoped ZMod

set_option maxHeartbeats 800000

private lemma zmod_five_neg_one : (-1 : ZMod 5) = 4 := by decide

private lemma zmod_five_neg_two : (-2 : ZMod 5) = 3 := by decide

theorem five_conclusion_of_one_stable_coefficient_pair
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
    (h₁₀ : Cassels.squarefreeCoeff (K := K) 5 m f 1 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₂₀ : Cassels.squarefreeCoeff (K := K) 5 m f 2 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₂₁ : Cassels.squarefreeCoeff (K := K) 5 m f 2 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 1)
    (h₃₁ : Cassels.squarefreeCoeff (K := K) 5 m f 3 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 1)
    (h₂₃ : Cassels.squarefreeCoeff (K := K) 5 m f 2 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 3) :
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
  let d : K := coeff 1 - coeff 0
  let e : K := coeff 2 - coeff 0
  let ebar : K := coeff 3 - coeff 0
  let δ : K := coeff 2 - coeff 1
  let δbar : K := coeff 3 - coeff 1
  let η : K := coeff 2 - coeff 3
  have hd_int : IsIntegral ℤ d := by
    dsimp only [d, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 1).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0)
  have he_int : IsIntegral ℤ e := by
    dsimp only [e, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 2).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0)
  have hδ_int : IsIntegral ℤ δ := by
    dsimp only [δ, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 2).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 1)
  have hδbar_int : IsIntegral ℤ δbar := by
    dsimp only [δbar, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 3).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 1)
  have hη_int : IsIntegral ℤ η := by
    dsimp only [η, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 2).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 3)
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
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 2)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 0)
  have hδ_lower :
      δ ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [δ, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 2)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 1)
  have hη_lower :
      η ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [η, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 2)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 3)
  have hd_ne : d ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₁₀)
  have he_ne : e ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₂₀)
  have hδ_ne : δ ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₂₁)
  have hδbar_ne : δbar ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₃₁)
  have hη_ne : η ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₂₃)
  have hbar₀ : moment ebar = moment e := by
    have h :=
      Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
        5 m hpm f hβ hβ_real ι 2 0
    simpa only [zmod_five_neg_two, neg_zero, moment, e, ebar, coeff] using h
  have hbar₁ : moment δbar = moment δ := by
    have h :=
      Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
        5 m hpm f hβ hβ_real ι 2 1
    simpa only [zmod_five_neg_two, zmod_five_neg_one, h₁,
      moment, δ, δbar, coeff] using h
  have hpair :
      (∑ r : ZMod 5, ∑ q : ZMod 5, moment (coeff r - coeff q)) =
        4 * moment d + 4 * moment e +
          8 * moment δ + 2 * moment η := by
    have h := SmallFiveOnePair.pairwise_moment_sum_of_one_stable_pair
      ι coeff (by simpa only [coeff] using h₁)
      (by simpa only [moment, e, ebar, coeff] using hbar₀)
      (by simpa only [moment, δ, δbar, coeff] using hbar₁)
    dsimp only at h
    simpa only [moment, d, e, δ, η, coeff] using h
  have htotal :=
    Cassels.squarefree_absolute_moment_pairwise 5 m hpm f hβ ι
  have hmoment_budget :
      2 * moment d + 2 * moment e +
          4 * moment δ + moment η < (78 : ℝ) / 5 := by
    change 2 * ((5 : ℝ) - 1) *
        ((Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2) =
      ∑ r : ZMod 5, ∑ q : ZMod 5,
        moment (coeff r - coeff q) at htotal
    rw [hpair] at htotal
    nlinarith
  obtain ⟨a, ha⟩ :=
    LowerBudget.integralMoment_of_mem_lower 5 m hm
      hd_int hd_lower ι
  obtain ⟨b, hb⟩ :=
    LowerBudget.integralMoment_of_mem_lower 5 m hm
      he_int he_lower ι
  obtain ⟨t, ht⟩ :=
    LowerBudget.integralMoment_of_mem_lower 5 m hm
      hδ_int hδ_lower ι
  obtain ⟨s, hs⟩ :=
    LowerBudget.integralMoment_of_mem_lower 5 m hm
      hη_int hη_lower ι
  change moment d = (a : ℝ) at ha
  change moment e = (b : ℝ) at hb
  change moment δ = (t : ℝ) at ht
  change moment η = (s : ℝ) at hs
  have ha_one_real : (1 : ℝ) ≤ moment d := by
    dsimp only [moment]
    exact OrbitMoments.one_le_absolute_second_moment hd_int hd_ne ι
  have hb_one_real : (1 : ℝ) ≤ moment e := by
    dsimp only [moment]
    exact OrbitMoments.one_le_absolute_second_moment he_int he_ne ι
  have ht_one_real : (1 : ℝ) ≤ moment δ := by
    dsimp only [moment]
    exact OrbitMoments.one_le_absolute_second_moment hδ_int hδ_ne ι
  have hs_one_real : (1 : ℝ) ≤ moment η := by
    dsimp only [moment]
    exact OrbitMoments.one_le_absolute_second_moment hη_int hη_ne ι
  have ha_one : (1 : ℤ) ≤ a := by
    rw [ha] at ha_one_real
    exact_mod_cast ha_one_real
  have hb_one : (1 : ℤ) ≤ b := by
    rw [hb] at hb_one_real
    exact_mod_cast hb_one_real
  have ht_one : (1 : ℤ) ≤ t := by
    rw [ht] at ht_one_real
    exact_mod_cast ht_one_real
  have hs_one : (1 : ℤ) ≤ s := by
    rw [hs] at hs_one_real
    exact_mod_cast hs_one_real
  have hbudget_real :
      2 * (a : ℝ) + 2 * (b : ℝ) +
          4 * (t : ℝ) + (s : ℝ) < (78 : ℝ) / 5 := by
    rw [← ha, ← hb, ← ht, ← hs]
    exact hmoment_budget
  have hbudget : 2 * a + 2 * b + 4 * t + s ≤ (15 : ℤ) := by
    have hlt : 2 * a + 2 * b + 4 * t + s < (16 : ℤ) := by
      exact_mod_cast (show
        2 * (a : ℝ) + 2 * (b : ℝ) +
            4 * (t : ℝ) + (s : ℝ) < 16 by
          linarith)
    omega
  have hcases :=
    SmallFiveOnePair.one_stable_pair_integer_cases
      a b t s ha_one hb_one ht_one hs_one hbudget
  have hd_root (ha1 : a = 1) : IsOfFinOrder d := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hd_int hd_ne ι
    change moment d < (3 : ℝ) / 2
    rw [ha, ha1]
    norm_num
  have he_root (hb1 : b = 1) : IsOfFinOrder e := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) he_int he_ne ι
    change moment e < (3 : ℝ) / 2
    rw [hb, hb1]
    norm_num
  have hδ_root (ht1 : t = 1) : IsOfFinOrder δ := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hδ_int hδ_ne ι
    change moment δ < (3 : ℝ) / 2
    rw [ht, ht1]
    norm_num
  have hδbar_root (ht1 : t = 1) : IsOfFinOrder δbar := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hδbar_int hδbar_ne ι
    change moment δbar < (3 : ℝ) / 2
    rw [hbar₁, ht, ht1]
    norm_num
  have hη_root (hs1 : s = 1) : IsOfFinOrder η := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hη_int hη_ne ι
    change moment η < (3 : ℝ) / 2
    rw [hs, hs1]
    norm_num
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
  have hweight_sum :
      (weight 1 + weight 4) + (weight 2 + weight 3) = -1 := by
    simpa only [weight, zmod_five_neg_one, zmod_five_neg_two] using
      SmallFiveStable.five_squarefreeWeight_pair_sum m hpm
  have hformula :
      β = -d + weight 2 * δ + weight 3 * δbar := by
    rw [hfull, hconvert]
    norm_num [Fin.sum_univ_succ, h₁, d, δ, δbar, coeff]
    linear_combination d * hweight_sum
  have hd_value (k : ℤ) (hak : a = k) : moment d = (k : ℝ) := by
    rw [ha, hak]
  have he_value (k : ℤ) (hbk : b = k) : moment e = (k : ℝ) := by
    rw [hb, hbk]
  have hδ_value (k : ℤ) (htk : t = k) : moment δ = (k : ℝ) := by
    rw [ht, htk]
  have hη_value (k : ℤ) (hsk : s = k) : moment η = (k : ℝ) := by
    rw [hs, hsk]
  have hδ_as_ed :
      (coeff 2 - coeff 0) - (coeff 1 - coeff 0) = δ := by
    dsimp only [δ]
    ring
  rcases hcases with ⟨ht1, ha1 | hb1 | hs1 | ⟨ha2, hb2, hs23⟩⟩ |
      ⟨ht2, hab | hab | hab⟩
  · have hnegd : IsOfFinOrder (-d) := by
      simpa only [neg_one_mul] using
        (Cassels.finOrder_neg_one (K := K)).mul (hd_root ha1)
    have hwδ : IsOfFinOrder (weight 2 * δ) :=
      (Cassels.squarefreeWeight_isOfFinOrder (K := K) 5 m 2).mul
        (hδ_root ht1)
    have hwδbar : IsOfFinOrder (weight 3 * δbar) :=
      (Cassels.squarefreeWeight_isOfFinOrder (K := K) 5 m 3).mul
        (hδbar_root ht1)
    have hroot_budget : TwoPower.HasRootListBudget β 3 := by
      refine ⟨[-d, weight 2 * δ, weight 3 * δbar], ?_, ?_, ?_⟩
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hnegd
        · exact hwδ
        · exact hwδbar
      · simpa only [List.sum_cons, List.sum_nil, add_zero, add_assoc] using
          hformula.symm
      · norm_num
    exact SmallOddSquarefree.five_conclusion_of_root_list_budget
      m hpm hβ_int hβ_real hβ_bounds hroot_budget (by norm_num)
  · exact (SmallFiveOnePair.no_one_stable_coefficient_pair_of_root_moments
      m hpm f hβ hβ_real hβ_bounds.2 ι h₁ h₁₀ h₂₀ h₂₁
      (by simpa [moment, e, coeff] using he_value 1 hb1)
      (by
        rw [hδ_as_ed]
        simpa [moment, δ, coeff] using hδ_value 1 ht1)).elim
  · exact
      (SmallFiveOnePair.no_one_stable_coefficient_pair_of_delta_skew_root_moments
        m hpm f hβ hβ_real hβ_bounds.2 ι h₁ h₁₀ h₂₁ h₂₃
        (by simpa [moment, δ, coeff] using hδ_value 1 ht1)
        (by simpa [moment, η, coeff] using hη_value 1 hs1)).elim
  · exact
      (Submission.SmallFiveOnePairResidual.no_one_stable_coefficient_pair_of_unit_difference_moments
        m hpm hm f hβ hβ_real hβ_bounds.2 ι h₁ h₁₀ h₂₁
        (by simpa [moment, d, coeff] using hd_value 2 ha2)
        (by simpa [moment, e, coeff] using he_value 2 hb2)
        (by simpa [moment, δ, coeff] using hδ_value 1 ht1)
        (s : ℝ)
        (by rcases hs23 with hs2 | hs3
            · exact Or.inl (by exact_mod_cast hs2)
            · exact Or.inr (by exact_mod_cast hs3))
        (by simpa [moment, η, coeff] using hη_value s rfl)).elim
  · rcases hab with ⟨ha1, hb1, hs1 | hs2 | hs3⟩
    · exact
        (Submission.SmallFiveOnePairTwoUnit.no_one_stable_coefficient_pair_of_two_unit_moments
          m hpm f hβ hβ_real hβ_bounds.2 ι h₁ h₁₀ h₂₀ h₂₃
          (by simpa [moment, d, coeff] using hd_value 1 ha1)
          (by simpa [moment, e, coeff] using he_value 1 hb1)
          (by
            rw [hδ_as_ed]
            simpa [moment, δ, coeff] using hδ_value 2 ht2)
          1 (Or.inl rfl)
          (by simpa [moment, η, coeff] using hη_value 1 hs1)).elim
    · exact
        (Submission.SmallFiveOnePairTwoUnit.no_one_stable_coefficient_pair_of_two_unit_moments
          m hpm f hβ hβ_real hβ_bounds.2 ι h₁ h₁₀ h₂₀ h₂₃
          (by simpa [moment, d, coeff] using hd_value 1 ha1)
          (by simpa [moment, e, coeff] using he_value 1 hb1)
          (by
            rw [hδ_as_ed]
            simpa [moment, δ, coeff] using hδ_value 2 ht2)
          2 (Or.inr (Or.inl rfl))
          (by simpa [moment, η, coeff] using hη_value 2 hs2)).elim
    · exact
        (Submission.SmallFiveOnePairTwoUnit.no_one_stable_coefficient_pair_of_two_unit_moments
          m hpm f hβ hβ_real hβ_bounds.2 ι h₁ h₁₀ h₂₀ h₂₃
          (by simpa [moment, d, coeff] using hd_value 1 ha1)
          (by simpa [moment, e, coeff] using he_value 1 hb1)
          (by
            rw [hδ_as_ed]
            simpa [moment, δ, coeff] using hδ_value 2 ht2)
          3 (Or.inr (Or.inr rfl))
          (by simpa [moment, η, coeff] using hη_value 3 hs3)).elim
  · rcases hab with ⟨ha1, hb2, hs1⟩
    exact
      (Submission.SmallFiveOnePairResidual.no_one_stable_coefficient_pair_of_mixed_moments
        m hpm f hβ hβ_real hβ_bounds.2 ι h₁ h₁₀ h₂₀ h₂₃
        1 2 (Or.inl ⟨rfl, rfl⟩)
        (by simpa [moment, d, coeff] using hd_value 1 ha1)
        (by simpa [moment, e, coeff] using he_value 2 hb2)
        (by
          rw [hδ_as_ed]
          simpa [moment, δ, coeff] using hδ_value 2 ht2)
        (by simpa [moment, η, coeff] using hη_value 1 hs1)).elim
  · rcases hab with ⟨ha2, hb1, hs1⟩
    exact
      (Submission.SmallFiveOnePairResidual.no_one_stable_coefficient_pair_of_mixed_moments
        m hpm f hβ hβ_real hβ_bounds.2 ι h₁ h₁₀ h₂₀ h₂₃
        2 1 (Or.inr ⟨rfl, rfl⟩)
        (by simpa [moment, d, coeff] using hd_value 2 ha2)
        (by simpa [moment, e, coeff] using he_value 1 hb1)
        (by
          rw [hδ_as_ed]
          simpa [moment, δ, coeff] using hδ_value 2 ht2)
        (by simpa [moment, η, coeff] using hη_value 1 hs1)).elim

end Submission.SmallFiveOnePairComplete
