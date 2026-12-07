import Submission.SmallFiveOnePair

namespace Submission.SmallFiveOnePairTwoUnit

open NumberField
open scoped ZMod

set_option maxHeartbeats 800000

private lemma zmod_five_neg_one : (-1 : ZMod 5) = 4 := by decide

private lemma zmod_five_neg_two : (-2 : ZMod 5) = 3 := by decide

lemma no_one_stable_coefficient_pair_of_two_unit_moments
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 5,
        IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 5 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (h₁ : Cassels.squarefreeCoeff (K := K) 5 m f 4 =
      Cassels.squarefreeCoeff (K := K) 5 m f 1)
    (h₁₀ : Cassels.squarefreeCoeff (K := K) 5 m f 1 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₂₀ : Cassels.squarefreeCoeff (K := K) 5 m f 2 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₂₃ : Cassels.squarefreeCoeff (K := K) 5 m f 2 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 3)
    (hd_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (Cassels.squarefreeCoeff (K := K) 5 m f 1 -
              Cassels.squarefreeCoeff (K := K) 5 m f 0))‖ ^ 2 = 1)
    (he_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (Cassels.squarefreeCoeff (K := K) 5 m f 2 -
              Cassels.squarefreeCoeff (K := K) 5 m f 0))‖ ^ 2 = 1)
    (hδ_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g ((Cassels.squarefreeCoeff (K := K) 5 m f 2 -
              Cassels.squarefreeCoeff (K := K) 5 m f 0) -
              (Cassels.squarefreeCoeff (K := K) 5 m f 1 -
                Cassels.squarefreeCoeff (K := K) 5 m f 0)))‖ ^ 2 = 2)
    (s : ℝ) (hs : s = 1 ∨ s = 2 ∨ s = 3)
    (hη_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (Cassels.squarefreeCoeff (K := K) 5 m f 2 -
              Cassels.squarefreeCoeff (K := K) 5 m f 3))‖ ^ 2 = s) :
    False := by
  let coeff : ZMod 5 → K :=
    Cassels.squarefreeCoeff (K := K) 5 m f
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  let d : K := coeff 1 - coeff 0
  let e : K := coeff 2 - coeff 0
  let ebar : K := coeff 3 - coeff 0
  let δ : K := e - d
  let η : K := coeff 2 - coeff 3
  have hd_int : IsIntegral ℤ d := by
    dsimp only [d, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 1).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0)
  have he_int : IsIntegral ℤ e := by
    dsimp only [e, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 2).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0)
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
  have hebar_lower :
      ebar ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [ebar, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 3)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 0)
  have hd_ne : d ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₁₀)
  have he_ne : e ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₂₀)
  have hη_ne : η ≠ 0 := by
    intro hzero
    apply h₂₃
    exact sub_eq_zero.mp (by simpa only [η, coeff] using hzero)
  have hd_real : d ∈ NumberField.maximalRealSubfield K := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro φ
    have hstar :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        5 m hpm f hβ hβ_real φ 1 0
    dsimp only [d, coeff]
    simpa only [zmod_five_neg_one, neg_zero, h₁] using hstar
  have hebarmap (φ : K →+* ℂ) : φ ebar = star (φ e) := by
    have hstar :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        5 m hpm f hβ hβ_real φ 2 0
    dsimp only [e, ebar, coeff]
    simpa only [zmod_five_neg_two, neg_zero] using hstar.symm
  have hd_root : IsOfFinOrder d := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hd_int hd_ne ι
    rw [show
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g d)‖ ^ 2 = 1 by
            simpa only [d, coeff] using hd_moment]
    norm_num
  have he_root : IsOfFinOrder e := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) he_int he_ne ι
    rw [show
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g e)‖ ^ 2 = 1 by
            simpa only [e, coeff] using he_moment]
    norm_num
  have hη_root (hs1 : s = 1) : IsOfFinOrder η := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hη_int hη_ne ι
    rw [show
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g η)‖ ^ 2 = s by
            simpa only [η, coeff] using hη_moment,
      hs1]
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
  have hformula :
      β = (weight 1 + weight 4) * d +
        weight 2 * e + weight 3 * ebar := by
    rw [hfull, hconvert]
    norm_num [Fin.sum_univ_succ, h₁, d, e, ebar, coeff]
    ring
  exact SmallFiveOnePair.no_one_stable_five_two_unit_pair
    m hpm hβ_upper hd_lower he_lower hebar_lower hd_real
      hd_root he_root rfl
      (by dsimp only [η, e, ebar, coeff]; ring) ι s hs
      (by simpa only [δ, e, d, coeff] using hδ_moment)
      (by simpa only [η, coeff] using hη_moment)
      hη_root hebarmap hformula

end Submission.SmallFiveOnePairTwoUnit
