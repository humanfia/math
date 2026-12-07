import Submission.PhaseFive
import Submission.FiveImagePolynomial
import Submission.SevenRootGraph
import Submission.SevenPeriodEnergy
import Submission.SquarefreeBounds

namespace Submission.SmallSquarefree

open NumberField
open scoped ZMod

noncomputable def baseSupport
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K] (f : Polynomial ℤ) :
    Finset (ZMod p) := by
  classical
  exact Finset.univ.filter fun r =>
    Cassels.squarefreeCoeff (K := K) p m f r ≠
      Cassels.squarefreeCoeff (K := K) p m f 0

lemma baseSupport_negationStable
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K) :
    PeriodEnergy.NegationStable (baseSupport (K := K) p m f) := by
  classical
  intro r
  simp only [baseSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  have h := Cassels.squarefreeCoeff_neg_eq_iff_of_real
    p m hpm f hβ hβ_real r 0
  simpa only [neg_zero] using not_congr h

lemma zero_not_mem_baseSupport
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K] (f : Polynomial ℤ) :
    (0 : ZMod p) ∉ baseSupport (K := K) p m f := by
  classical
  simp [baseSupport]

lemma baseSupport_nonempty
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_ne : β ≠ 0) :
    (baseSupport (K := K) p m f).Nonempty := by
  classical
  let coeff : ZMod p → K := Cassels.squarefreeCoeff (K := K) p m f
  let weight : ZMod p → K := Cassels.squarefreeWeight (K := K) p m
  by_contra hD
  rw [Finset.not_nonempty_iff_eq_empty] at hD
  have hconst (r : ZMod p) : coeff r = coeff 0 := by
    by_contra hr
    have hrD : r ∈ baseSupport (K := K) p m f :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [coeff] using hr⟩
    rw [hD] at hrD
    simp at hrD
  apply hβ_ne
  rw [← hβ, Cassels.sum_range_eq_sum_zmod]
  calc
    ∑ r : ZMod p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r.val *
          Cassels.residueBlock p m f r =
        ∑ r : ZMod p, weight r * coeff r := by
          apply Finset.sum_congr rfl
          intro r _
          exact (Cassels.squarefreeWeight_mul_coeff p m f r).symm
    _ = ∑ r : ZMod p, weight r * coeff 0 := by
      apply Finset.sum_congr rfl
      intro r _
      rw [hconst r]
    _ = 0 := by
      rw [← Finset.sum_mul, Cassels.sum_squarefreeWeight_eq_zero p m hpm,
        zero_mul]

lemma baseSupport_formula
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β) :
    β = ∑ r ∈ baseSupport (K := K) p m f,
      Cassels.squarefreeWeight (K := K) p m r *
        (Cassels.squarefreeCoeff (K := K) p m f r -
          Cassels.squarefreeCoeff (K := K) p m f 0) := by
  classical
  let coeff : ZMod p → K := Cassels.squarefreeCoeff (K := K) p m f
  let weight : ZMod p → K := Cassels.squarefreeWeight (K := K) p m
  have hweighted : ∑ r : ZMod p, weight r * coeff r = β := by
    calc
      ∑ r : ZMod p, weight r * coeff r =
          ∑ r : ZMod p,
            IsCyclotomicExtension.zeta (p * m) ℚ K ^ r.val *
              Cassels.residueBlock p m f r := by
                apply Finset.sum_congr rfl
                intro r _
                exact Cassels.squarefreeWeight_mul_coeff p m f r
      _ = ∑ r ∈ Finset.range p,
          IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
            (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
              (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) := by
                rw [Cassels.sum_range_eq_sum_zmod]
                rfl
      _ = β := hβ
  rw [← hweighted]
  have hshift :
      ∑ r : ZMod p, weight r * (coeff r - coeff 0) =
        ∑ r : ZMod p, weight r * coeff r := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, Cassels.sum_squarefreeWeight_eq_zero p m hpm,
      zero_mul, sub_zero]
  rw [← hshift]
  symm
  change (∑ r ∈ Finset.univ.filter fun r => coeff r ≠ coeff 0,
      weight r * (coeff r - coeff 0)) =
    ∑ r : ZMod p, weight r * (coeff r - coeff 0)
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro r _ hr
  have heq : coeff r = coeff 0 := by
    by_contra hne
    exact hr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa only [coeff] using hne⟩)
  rw [heq, sub_self, mul_zero]

lemma baseSupport_card_cases_three
    (D : Finset (ZMod 3)) (hneg : PeriodEnergy.NegationStable D)
    (hzero : (0 : ZMod 3) ∉ D) (hne : D.Nonempty) :
    D.card = 2 := by
  unfold PeriodEnergy.NegationStable at hneg
  decide +revert

lemma baseSupport_card_cases_five
    (D : Finset (ZMod 5)) (hneg : PeriodEnergy.NegationStable D)
    (hzero : (0 : ZMod 5) ∉ D) (hne : D.Nonempty) :
    D.card = 2 ∨ D.card = 4 := by
  unfold PeriodEnergy.NegationStable at hneg
  decide +revert

lemma baseSupport_card_cases_seven
    (D : Finset (ZMod 7)) (hneg : PeriodEnergy.NegationStable D)
    (hzero : (0 : ZMod 7) ∉ D) (hne : D.Nonempty) :
    D.card = 2 ∨ D.card = 4 ∨ D.card = 6 := by
  unfold PeriodEnergy.NegationStable at hneg
  set_option maxRecDepth 10000 in
    decide +revert

theorem mem_lower_of_baseSupport_uniform_on_all_nonzero
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hcard : (baseSupport (K := K) p m f).card = p - 1)
    (r₀ : ZMod p)
    (huniform : ∀ r ∈ baseSupport (K := K) p m f,
      Cassels.squarefreeCoeff (K := K) p m f r -
          Cassels.squarefreeCoeff (K := K) p m f 0 =
        Cassels.squarefreeCoeff (K := K) p m f r₀ -
          Cassels.squarefreeCoeff (K := K) p m f 0) :
    β ∈ Cassels.lowerCyclotomicField (K := K) p m := by
  classical
  let D : Finset (ZMod p) := baseSupport (K := K) p m f
  let d : K :=
    Cassels.squarefreeCoeff (K := K) p m f r₀ -
      Cassels.squarefreeCoeff (K := K) p m f 0
  have hDsubset : D ⊆ Finset.univ.erase 0 := by
    intro r hr
    exact Finset.mem_erase.mpr
      ⟨fun hrzero => zero_not_mem_baseSupport p m f (by simpa [D, hrzero] using hr),
        Finset.mem_univ r⟩
  have herase_card : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
      ZMod.card]
  have hD : D = Finset.univ.erase 0 := by
    apply Finset.eq_of_subset_of_card_le hDsubset
    rw [herase_card]
    simpa only [D] using hcard.ge
  let weight : ZMod p → K := Cassels.squarefreeWeight (K := K) p m
  have hweight_zero : weight 0 = 1 := by
    simp [weight, Cassels.squarefreeWeight]
  have hsum_weight :
      ∑ r ∈ D, weight r = -1 := by
    have htotal := Cassels.sum_squarefreeWeight_eq_zero
      (K := K) p m hpm
    rw [hD]
    have herase :=
      Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod p)))
        (f := weight) (Finset.mem_univ 0)
    change (∑ r ∈ Finset.univ.erase 0, weight r) + weight 0 =
      ∑ r : ZMod p, weight r at herase
    rw [hweight_zero, htotal] at herase
    linear_combination herase
  have hformula := baseSupport_formula p m hpm f hβ
  have hβd : β = -d := by
    rw [hformula]
    calc
      (∑ r ∈ D, weight r *
          (Cassels.squarefreeCoeff (K := K) p m f r -
            Cassels.squarefreeCoeff (K := K) p m f 0)) =
          ∑ r ∈ D, weight r * d := by
            apply Finset.sum_congr rfl
            intro r hr
            congr 1
            simpa only [D, d] using huniform r (by simpa only [D] using hr)
      _ = (∑ r ∈ D, weight r) * d := by rw [Finset.sum_mul]
      _ = -d := by rw [hsum_weight]; ring
  rw [hβd]
  exact neg_mem (sub_mem
    (Cassels.squarefreeCoeff_mem_lower (K := K) p m hpm f r₀)
    (Cassels.squarefreeCoeff_mem_lower (K := K) p m hpm f 0))

theorem seven_support_card_two_house_le_two
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 7,
        IsCyclotomicExtension.zeta (7 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 7 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (hcard : (baseSupport (K := K) 7 m f).card = 2) :
    house β ≤ 2 := by
  apply SquarefreeLargeOrbit.house_le_two_of_negationStable_support_card_two
    7 m (by norm_num) hpm f hβ hβ_real hβ_upper 0
      (baseSupport (K := K) 7 m f) (by simp [baseSupport])
      (baseSupport_negationStable 7 m hpm f hβ hβ_real) hcard
  exact baseSupport_formula 7 m hpm f hβ

theorem seven_uniform_support_card_four_no_five_images
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 7,
        IsCyclotomicExtension.zeta (7 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 7 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < (39 : ℝ) / 10)
    (hcard : (baseSupport (K := K) 7 m f).card = 4)
    (r₀ : ZMod 7) (hr₀ : r₀ ∈ baseSupport (K := K) 7 m f)
    (huniform : ∀ r ∈ baseSupport (K := K) 7 m f,
      Cassels.squarefreeCoeff (K := K) 7 m f r -
          Cassels.squarefreeCoeff (K := K) 7 m f 0 =
        Cassels.squarefreeCoeff (K := K) 7 m f r₀ -
          Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (g a b c : K ≃ₐ[ℚ] K)
    (hg : g β ≠ β) (ha : a β ≠ β) (hag : a β ≠ g β)
    (hb : b β ≠ β) (hbg : b β ≠ g β) (hba : b β ≠ a β)
    (hc : c β ≠ β) (hcg : c β ≠ g β)
    (hca : c β ≠ a β) (hcb : c β ≠ b β) :
    False := by
  classical
  let D : Finset (ZMod 7) := baseSupport (K := K) 7 m f
  let coeff : ZMod 7 → K := Cassels.squarefreeCoeff (K := K) 7 m f
  let diff : ZMod 7 → K := fun r => coeff r - coeff 0
  let d : K := diff r₀
  have hDneg : PeriodEnergy.NegationStable D :=
    baseSupport_negationStable 7 m hpm f hβ hβ_real
  have hDcard : D.card = 4 := by simpa only [D] using hcard
  have hd_ne : d ≠ 0 := by
    have hr₀_ne : coeff r₀ ≠ coeff 0 := by
      simpa only [D, baseSupport, Finset.mem_filter, Finset.mem_univ,
        true_and, coeff] using hr₀
    exact sub_ne_zero.mpr hr₀_ne
  have hd_int : IsIntegral ℤ d := by
    dsimp only [d, diff, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r₀).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0)
  have houtside (r : ZMod 7) (hr : r ∉ D) : diff r = 0 := by
    have heq : coeff r = coeff 0 := by
      by_contra hne
      apply hr
      simpa only [D, baseSupport, Finset.mem_filter, Finset.mem_univ,
        true_and, coeff] using hne
    exact sub_eq_zero.mpr heq
  have hdiff (r : ZMod 7) (hr : r ∈ D) : diff r = d := by
    simpa only [D, diff, coeff, d] using
      huniform r (by simpa only [D] using hr)
  have hd_embedding (σ : K →+* ℂ) : ‖σ d‖ ^ 2 < (3 : ℝ) / 2 := by
    let hω : IsPrimitiveRoot (Cassels.phaseRoot 7 m σ) 7 :=
      Cassels.phaseRoot_isPrimitive 7 m σ
    obtain ⟨q, hq, hperiod⟩ :=
      SevenPeriodEnergy.exists_periodValue_normSq_ge_thirteen_div_three
        hω D hDneg hDcard
    obtain ⟨hk, hembed⟩ :=
      SquarefreeLargeOrbit.embedding_shifted_squarefreePhaseAut_eq_difference_fourier
        7 m hpm f hβ σ 0 q hq
    let χ : AddChar (ZMod 7) ℂ :=
      AddChar.zmodChar 7 hω.pow_eq_one
    change σ (Cassels.squarefreePhaseAut 7 m hpm
        (q + Cassels.excludedPhase 7 m) hk β) =
      ∑ r : ZMod 7, χ (-(r * q)) * σ (diff r) at hembed
    have hsum :
        (∑ r : ZMod 7, χ (-(r * q)) * σ (diff r)) =
          PeriodEnergy.periodValue hω D q * σ d := by
      calc
        (∑ r : ZMod 7, χ (-(r * q)) * σ (diff r)) =
            ∑ r ∈ D, χ (-(r * q)) * σ (diff r) := by
              symm
              apply Finset.sum_subset (Finset.subset_univ D)
              intro r _ hr
              rw [houtside r hr, map_zero, mul_zero]
        _ = ∑ r ∈ D, χ (-(r * q)) * σ d := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [hdiff r hr]
        _ = PeriodEnergy.periodValue hω D q * σ d := by
          change (∑ r ∈ D, χ (-(r * q)) * σ d) =
            (∑ r ∈ D, χ (-(r * q))) * σ d
          rw [Finset.sum_mul]
    have hupper :
        ‖PeriodEnergy.periodValue hω D q * σ d‖ < (76 : ℝ) / 33 := by
      rw [← hsum, ← hembed]
      exact (NumberField.norm_embedding_le_house
        (Cassels.squarefreePhaseAut 7 m hpm
          (q + Cassels.excludedPhase 7 m) hk β) σ).trans_lt
            (by simpa only [Helpers.house_algEquiv] using hβ_bounds.2)
    rw [Complex.normSq_eq_norm_sq] at hperiod
    rw [norm_mul] at hupper
    have hupper_sq :
        (‖PeriodEnergy.periodValue hω D q‖ * ‖σ d‖) ^ 2 <
          ((76 : ℝ) / 33) ^ 2 := by
      have hprod_nonneg :
          0 ≤ ‖PeriodEnergy.periodValue hω D q‖ * ‖σ d‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hHpos : (0 : ℝ) < 76 / 33 := by norm_num
      nlinarith
    rw [mul_pow] at hupper_sq
    have hscaled :
        (13 : ℝ) / 3 * ‖σ d‖ ^ 2 ≤
          ‖PeriodEnergy.periodValue hω D q‖ ^ 2 * ‖σ d‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hperiod (sq_nonneg ‖σ d‖)
    nlinarith
  have hd_house : house d ^ 2 < (3 : ℝ) / 2 := by
    obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun τ : K →+* ℂ => ‖τ d‖₊)
    have hhouse : house d = ‖σ d‖ := by
      rw [NumberField.house_eq_sup', hσ]
      rfl
    rw [hhouse]
    exact hd_embedding σ
  have hdroot : IsOfFinOrder d :=
    Cassels.isOfFinOrder_of_house_sq_lt_three_halves
      (7 * m) hd_int hd_ne hd_house
  have hformula : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) 7 m r * d := by
    rw [baseSupport_formula 7 m hpm f hβ]
    apply Finset.sum_congr rfl
    intro r hr
    rw [show Cassels.squarefreeCoeff (K := K) 7 m f r -
        Cassels.squarefreeCoeff (K := K) 7 m f 0 = d by
      simpa only [diff, coeff] using hdiff r hr]
  have hMfour : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < 4 := by
    linarith
  exact SquarefreeBounds.no_five_images_of_uniform_squarefree_support
    7 m hpm f hβ hβ_real hβ_bounds ι hMfour 0 D
      (by simp [D, baseSupport]) hDneg
      ⟨by omega, by omega⟩ hdroot hformula
        g a b c hg ha hag hb hbg hba hc hcg hca hcb

theorem five_support_card_two_house_le_two_or_norm_two
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 5,
        IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 5 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (hcard : (baseSupport (K := K) 5 m f).card = 2) :
    house β ≤ 2 ∨
      ∃ r : ZMod 5, r ≠ 0 ∧
        baseSupport (K := K) 5 m f = {r, -r} ∧
        house (Cassels.squarefreeCoeff (K := K) 5 m f r -
          Cassels.squarefreeCoeff (K := K) 5 m f 0) ^ 2 = 2 ∧
        (Cassels.squarefreeCoeff (K := K) 5 m f r -
            Cassels.squarefreeCoeff (K := K) 5 m f 0) *
          (Cassels.squarefreeCoeff (K := K) 5 m f (-r) -
            Cassels.squarefreeCoeff (K := K) 5 m f 0) = 2 := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {5 * m} ℚ K
  let coeff : ZMod 5 → K := Cassels.squarefreeCoeff (K := K) 5 m f
  let diff : ZMod 5 → K := fun r => coeff r - coeff 0
  let weight : ZMod 5 → K := Cassels.squarefreeWeight (K := K) 5 m
  let D : Finset (ZMod 5) := baseSupport (K := K) 5 m f
  obtain ⟨r, hr0, hD⟩ :=
    Cassels.neg_stable_finset_card_two (p := 5) (by norm_num) D
      (baseSupport_negationStable 5 m hpm f hβ hβ_real) hcard
  have hrneg : r ≠ -r := by
    intro hr
    exact hr0 ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      (p := 5) (by norm_num) r).mp hr.symm)
  have hbase_neg : coeff (-0) = coeff 0 := by simp
  have houtside (s : ZMod 5) (hs : s ∉ D) : diff s = 0 := by
    have heq : coeff s = coeff 0 := by
      by_contra hne
      exact hs (by
        simpa only [D, baseSupport, Finset.mem_filter, Finset.mem_univ,
          true_and, coeff] using hne)
    change coeff s - coeff 0 = 0
    rw [heq, sub_self]
  have hdiff_ne (s : ZMod 5) (hs : s ∈ D) : diff s ≠ 0 := by
    intro hzero
    have heq : coeff s = coeff 0 := sub_eq_zero.mp hzero
    have hsne : coeff s ≠ coeff 0 := by
      simpa only [D, baseSupport, Finset.mem_filter, Finset.mem_univ,
        true_and, coeff] using hs
    exact hsne heq
  have hweight (s : ZMod 5) : IsOfFinOrder (weight s) := by
    simpa only [weight] using
      Cassels.squarefreeWeight_isOfFinOrder (K := K) 5 m s
  have hdiff_house (s : ZMod 5) (hs : s ∈ D) (hs0 : s ≠ 0) :
      house (diff s) ^ 2 < (9025 : ℝ) / 4356 := by
    obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun τ : K →+* ℂ => ‖τ (diff s)‖₊)
    have hhouse : house (diff s) = ‖σ (diff s)‖ := by
      rw [NumberField.house_eq_sup', hσ]
      rfl
    let ω : ℂ := Cassels.phaseRoot 5 m σ
    have hω : IsPrimitiveRoot ω 5 := Cassels.phaseRoot_isPrimitive 5 m σ
    obtain ⟨q, hq, hqbound⟩ :=
      PhaseGeometry.exists_fourier_pair_norm_ge_eight_fifths_avoiding
        (by norm_num) hω s hs0 (σ (diff s)) 0
    let χ : AddChar (ZMod 5) ℂ := AddChar.zmodChar 5 hω.pow_eq_one
    obtain ⟨hk, hembed⟩ :=
      SquarefreeLargeOrbit.embedding_shifted_squarefreePhaseAut_eq_difference_fourier
        5 m hpm f hβ σ 0 q hq
    change σ (Cassels.squarefreePhaseAut 5 m hpm
        (q + Cassels.excludedPhase 5 m) hk β) =
      ∑ t : ZMod 5, χ (-(t * q)) * σ (diff t) at hembed
    have hs_cases : s = r ∨ s = -r := by
      rw [hD] at hs
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hs
    have hsum :
        (∑ t : ZMod 5, χ (-(t * q)) * σ (diff t)) =
          χ (-(s * q)) * σ (diff s) +
            χ (-((-s) * q)) * σ (diff (-s)) := by
      calc
        (∑ t : ZMod 5, χ (-(t * q)) * σ (diff t)) =
            ∑ t ∈ D, χ (-(t * q)) * σ (diff t) := by
              symm
              apply Finset.sum_subset (Finset.subset_univ D)
              intro t _ ht
              rw [houtside t ht, map_zero, mul_zero]
        _ = χ (-(s * q)) * σ (diff s) +
            χ (-((-s) * q)) * σ (diff (-s)) := by
          rw [hD]
          rcases hs_cases with rfl | hsneg
          · simp [hrneg]
          · rw [hsneg]
            simp [hrneg, add_comm]
    have hstar : star (σ (diff s)) = σ (diff (-s)) := by
      have h := Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        5 m hpm f hβ hβ_real σ s 0
      change star (σ (diff s)) = σ (coeff (-s) - coeff (-0)) at h
      rw [hbase_neg] at h
      exact h
    have hχstar : star (χ (-(s * q))) = χ (-((-s) * q)) := by
      dsimp [χ]
      rw [PeriodEnergy.star_zmodChar hω]
      congr 1
      ring
    have hpair :
        χ (-(s * q)) * σ (diff s) + χ (-((-s) * q)) * σ (diff (-s)) =
          χ (-(s * q)) * σ (diff s) +
            star (χ (-(s * q)) * σ (diff s)) := by
      rw [← hstar, ← hχstar]
      rw [show star (χ (-(s * q)) * σ (diff s)) =
        star (χ (-(s * q))) * star (σ (diff s)) by
          exact map_mul (starRingEnd ℂ) _ _]
    let pair : ℂ := χ (-(s * q)) * σ (diff s) +
      star (χ (-(s * q)) * σ (diff s))
    have hnorm_upper : ‖pair‖ < (76 : ℝ) / 33 := by
      dsimp only [pair]
      rw [← hpair, ← hsum, ← hembed]
      exact (NumberField.norm_embedding_le_house
        (Cassels.squarefreePhaseAut 5 m hpm
          (q + Cassels.excludedPhase 5 m) hk β) σ).trans_lt
            (by simpa only [Helpers.house_algEquiv] using hβ_upper)
    change (8 : ℝ) / 5 * ‖σ (diff s)‖ ≤ ‖pair‖ at hqbound
    rw [hhouse]
    nlinarith [norm_nonneg (σ (diff s))]
  have hr_mem : r ∈ D := by simp [hD]
  have hneg_mem : -r ∈ D := by simp [hD]
  have hstar_pair (σ : K →+* ℂ) :
      σ (diff (-r)) = star (σ (diff r)) := by
    have h := Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
      5 m hpm f hβ hβ_real σ r 0
    change star (σ (diff r)) = σ (coeff (-r) - coeff (-0)) at h
    rw [hbase_neg] at h
    exact h.symm
  have hsq_cases :=
    NormTwoGap.house_sq_eq_one_or_two_of_star_pair
      (5 * m)
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0))
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f (-r)).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0))
      (hdiff_ne r hr_mem) (hdiff_ne (-r) hneg_mem) hstar_pair
      (hdiff_house r hr_mem hr0)
  rcases hsq_cases with hr_sq | hr_sq
  · left
    have hr_order : IsOfFinOrder (diff r) :=
      Cassels.isOfFinOrder_of_house_sq_lt_three_halves (5 * m)
        ((Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f r).sub
          (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0))
        (hdiff_ne r hr_mem) (by nlinarith)
    have hneg_house : house (diff (-r)) = house (diff r) := by
      apply NormTwoGap.house_eq_of_embedding_norm_eq
      intro σ
      rw [hstar_pair σ, norm_star]
    have hneg_order : IsOfFinOrder (diff (-r)) :=
      Cassels.isOfFinOrder_of_house_sq_lt_three_halves (5 * m)
        ((Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f (-r)).sub
          (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0))
        (hdiff_ne (-r) hneg_mem) (by rw [hneg_house, hr_sq]; norm_num)
    apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
    refine ⟨weight r * diff r, weight (-r) * diff (-r),
      (hweight r).mul hr_order, (hweight (-r)).mul hneg_order, ?_⟩
    rw [baseSupport_formula 5 m hpm f hβ]
    change (∑ s ∈ D, weight s * diff s) =
      weight r * diff r + weight (-r) * diff (-r)
    rw [hD]
    simp [hrneg, weight, diff, coeff]
  · right
    have hmul_cases :=
      NormTwoGap.mul_eq_one_or_two_of_star_pair_of_house_sq_lt_9025_div_4356
        (5 * m)
        ((Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f r).sub
          (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0))
        ((Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f (-r)).sub
          (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0))
        (hdiff_ne r hr_mem) (hdiff_ne (-r) hneg_mem) hstar_pair
        (hdiff_house r hr_mem hr0)
    rcases hmul_cases with hmul | hmul
    · have hmul_house :=
        NormTwoGap.house_mul_eq_house_sq_of_star_pair hstar_pair
      rw [hmul] at hmul_house
      have hone : house (1 : K) = 1 := by
        simpa using NumberField.house_intCast (K := K) (1 : ℤ)
      rw [hone] at hmul_house
      nlinarith
    · exact ⟨r, hr0, by simpa only [D] using hD,
        by simpa only [diff, coeff] using hr_sq,
        by simpa only [diff, coeff] using hmul⟩

theorem five_support_card_two_house_le_two_or_quartic
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 5,
        IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 5 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (hcard : (baseSupport (K := K) 5 m f).card = 2) :
    house β ≤ 2 ∨
      β ^ 4 - 6 * β ^ 2 + 4 = 0 := by
  classical
  rcases five_support_card_two_house_le_two_or_norm_two
      m hpm f hβ hβ_real hβ_bounds.2 hcard with hsmall |
        ⟨r, hr0, hD, -, hmul⟩
  · exact Or.inl hsmall
  right
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {5 * m} ℚ K
  let coeff : ZMod 5 → K := Cassels.squarefreeCoeff (K := K) 5 m f
  let diff : ZMod 5 → K := fun s => coeff s - coeff 0
  let weight : ZMod 5 → K := Cassels.squarefreeWeight (K := K) 5 m
  let D : Finset (ZMod 5) := baseSupport (K := K) 5 m f
  have hD' : D = {r, -r} := by simpa only [D] using hD
  have hrneg : r ≠ -r := by
    intro hr
    exact hr0 ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      (p := 5) (by norm_num) r).mp hr.symm)
  have hstar_pair (σ : K →+* ℂ) :
      σ (diff (-r)) = star (σ (diff r)) := by
    have h := Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
      5 m hpm f hβ hβ_real σ r 0
    change star (σ (diff r)) = σ (coeff (-r) - coeff (-0)) at h
    simp only [neg_zero] at h
    exact h.symm
  have houtside (s : ZMod 5) (hs : s ∉ D) : diff s = 0 := by
    have heq : coeff s = coeff 0 := by
      by_contra hne
      exact hs (by
        simpa only [D, baseSupport, Finset.mem_filter, Finset.mem_univ,
          true_and, coeff] using hne)
    change coeff s - coeff 0 = 0
    rw [heq, sub_self]
  have hphase_upper (σ : K →+* ℂ) (q : ZMod 5) (hq : q ≠ 0) :
      ‖PhaseFour.pair (Cassels.phaseRoot_isPrimitive 5 m σ)
        r (σ (diff r)) q‖ < (76 : ℝ) / 33 := by
    let ω : ℂ := Cassels.phaseRoot 5 m σ
    let χ : AddChar (ZMod 5) ℂ := AddChar.zmodChar 5
      (Cassels.phaseRoot_isPrimitive 5 m σ).pow_eq_one
    obtain ⟨hk, hembed⟩ :=
      SquarefreeLargeOrbit.embedding_shifted_squarefreePhaseAut_eq_difference_fourier
        5 m hpm f hβ σ 0 q hq
    change σ (Cassels.squarefreePhaseAut 5 m hpm
        (q + Cassels.excludedPhase 5 m) hk β) =
      ∑ s : ZMod 5, χ (-(s * q)) * σ (diff s) at hembed
    have hsum :
        (∑ s : ZMod 5, χ (-(s * q)) * σ (diff s)) =
          χ (-(r * q)) * σ (diff r) +
            χ (-((-r) * q)) * σ (diff (-r)) := by
      calc
        (∑ s : ZMod 5, χ (-(s * q)) * σ (diff s)) =
            ∑ s ∈ D, χ (-(s * q)) * σ (diff s) := by
              symm
              apply Finset.sum_subset (Finset.subset_univ D)
              intro s _ hs
              rw [houtside s hs, map_zero, mul_zero]
        _ = _ := by
          rw [hD']
          simp [hrneg]
    have hpair :
        (∑ s : ZMod 5, χ (-(s * q)) * σ (diff s)) =
          PhaseFour.pair (Cassels.phaseRoot_isPrimitive 5 m σ)
            r (σ (diff r)) q := by
      rw [hsum, hstar_pair σ]
      rfl
    rw [← hpair, ← hembed]
    exact (NumberField.norm_embedding_le_house
      (Cassels.squarefreePhaseAut 5 m hpm
        (q + Cassels.excludedPhase 5 m) hk β) σ).trans_lt
          (by simpa only [Helpers.house_algEquiv] using hβ_bounds.2)
  have hnormSq (σ : K →+* ℂ) :
      Complex.normSq (σ (diff r)) = 2 := by
    have hmap := congrArg σ hmul
    change σ (diff r * diff (-r)) = σ 2 at hmap
    rw [map_mul, hstar_pair σ, map_ofNat] at hmap
    have hc : ((Complex.normSq (σ (diff r)) : ℝ) : ℂ) = 2 := by
      calc
        ((Complex.normSq (σ (diff r)) : ℝ) : ℂ) =
            star (σ (diff r)) * σ (diff r) :=
              Complex.normSq_eq_conj_mul_self
        _ = σ (diff r) * star (σ (diff r)) := mul_comm _ _
        _ = 2 := hmap
    exact_mod_cast hc
  have hdiff_embedding (σ : K →+* ℂ) :
      ‖σ (diff r - diff (-r))‖ ^ 2 < 1 := by
    rw [map_sub, hstar_pair σ]
    exact PhaseFive.norm_sub_star_sq_lt_one_of_five_phase_bounds
      (Cassels.phaseRoot_isPrimitive 5 m σ) r hr0 (σ (diff r))
        (hnormSq σ) (hphase_upper σ)
  have hdiff_house : house (diff r - diff (-r)) ^ 2 < 1 := by
    obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun τ : K →+* ℂ => ‖τ (diff r - diff (-r))‖₊)
    have hhouse :
        house (diff r - diff (-r)) =
          ‖σ (diff r - diff (-r))‖ := by
      rw [NumberField.house_eq_sup', hσ]
      rfl
    rw [hhouse]
    exact hdiff_embedding σ
  have hdiff_eq : diff r = diff (-r) := by
    rw [← sub_eq_zero]
    by_contra hne
    have hint : IsIntegral ℤ (diff r - diff (-r)) := by
      dsimp [diff, coeff]
      exact ((Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0)).sub
          ((Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f (-r)).sub
            (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0))
    have hroot := Cassels.isOfFinOrder_of_house_sq_lt_three_halves
      (5 * m) hint hne (by nlinarith)
    have hone := Cassels.house_eq_one_of_isOfFinOrder hroot
    rw [hone] at hdiff_house
    norm_num at hdiff_house
  let x : K := diff r
  have hx_sq : x ^ 2 = 2 := by
    change diff r ^ 2 = 2
    rw [show diff r ^ 2 = diff r * diff (-r) by rw [hdiff_eq]; ring]
    simpa only [diff, coeff] using hmul
  let w : K := weight r
  have hw_neg : weight (-r) = w⁻¹ := by
    dsimp [weight, w, Cassels.squarefreeWeight]
    rw [show -r * Cassels.excludedPhase 5 m =
      -(r * Cassels.excludedPhase 5 m) by ring,
      AddChar.map_neg_eq_inv]
  have hre : r * Cassels.excludedPhase 5 m ≠ 0 :=
    mul_ne_zero hr0 (Cassels.excludedPhase_ne_zero 5 m hpm)
  have hcop :
      (r * Cassels.excludedPhase 5 m).val.Coprime 5 := by
    apply Nat.Coprime.symm
    apply (show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr
    intro hdiv
    have hval : (r * Cassels.excludedPhase 5 m).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt _)
    exact hre ((ZMod.val_eq_zero _).mp hval)
  have hw : IsPrimitiveRoot w 5 := by
    dsimp [w, weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [AddChar.zmodChar_apply]
    exact (Cassels.algebraicPhaseRoot_isPrimitive (K := K) 5 m).pow_of_coprime
      _ hcop
  let P : K := w + w⁻¹
  have hP : P ^ 2 + P - 1 = 0 := by
    have hgold := ShiftedSmallHouse.primitive_five_shift_poly hw
    dsimp [P]
    linear_combination hgold
  have hβxP : β = x * P := by
    rw [baseSupport_formula 5 m hpm f hβ]
    change (∑ s ∈ D, weight s * diff s) =
      diff r * (w + w⁻¹)
    rw [hD']
    simp only [Finset.sum_insert, Finset.mem_singleton, hrneg,
      not_false_eq_true, Finset.sum_singleton]
    rw [← hdiff_eq, hw_neg]
    dsimp only [w]
    ring
  have hP_sq : P ^ 2 = 1 - P := by
    linear_combination hP
  have hP_four : P ^ 4 = 2 - 3 * P := by
    calc
      P ^ 4 = (P ^ 2) ^ 2 := by ring
      _ = (1 - P) ^ 2 := by rw [hP_sq]
      _ = 1 - 2 * P + P ^ 2 := by ring
      _ = 2 - 3 * P := by rw [hP_sq]; ring
  have hx_four : x ^ 4 = 4 := by
    calc
      x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hx_sq]; norm_num
  have hquartic : β ^ 4 - 6 * β ^ 2 + 6 = 2 := by
    rw [hβxP]
    calc
      (x * P) ^ 4 - 6 * (x * P) ^ 2 + 6 =
          x ^ 4 * P ^ 4 - 6 * x ^ 2 * P ^ 2 + 6 := by ring
      _ = 2 := by rw [hx_four, hx_sq, hP_four, hP_sq]; ring
  linear_combination hquartic

theorem five_support_card_two_conclusion
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 5,
        IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 5 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (hcard : (baseSupport (K := K) 5 m f).card = 2) :
    house β ≤ 2 ∨
      house β = (1 + Real.sqrt 5) / Real.sqrt 2 := by
  rcases five_support_card_two_house_le_two_or_quartic
      m hpm f hβ hβ_real hβ_bounds hcard with hsmall | hquartic
  · exact Or.inl hsmall
  · right
    have hquartic' : β ^ 4 - 6 * β ^ 2 + 6 = 2 := by
      linear_combination hquartic
    exact Reductions.house_eq_fourth_candidate_of_quartic_eq_two
      hβ_real hquartic' hβ_bounds.1

theorem five_support_card_two_house_le_two_of_five_images
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 5,
        IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 5 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (hcard : (baseSupport (K := K) 5 m f).card = 2)
    (g a b c : K ≃ₐ[ℚ] K)
    (hg : g β ≠ β) (ha : a β ≠ β) (hag : a β ≠ g β)
    (hb : b β ≠ β) (hbg : b β ≠ g β) (hba : b β ≠ a β)
    (hc : c β ≠ β) (hcg : c β ≠ g β)
    (hca : c β ≠ a β) (hcb : c β ≠ b β) :
    house β ≤ 2 := by
  rcases five_support_card_two_house_le_two_or_quartic
      m hpm f hβ hβ_real hβ_bounds hcard with hsmall | hquartic
  · exact hsmall
  · exact (FiveImagePolynomial.no_five_distinct_images_of_quartic
      hquartic g a b c hg ha hag hb hbg hba hc hcg hca hcb).elim

theorem seven_squarefreeCoeff_not_injective_of_moment_lt_39_div_10
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 7,
        IsCyclotomicExtension.zeta (7 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 7 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) = β)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (39 : ℝ) / 10) :
    ¬Function.Injective (Cassels.squarefreeCoeff (K := K) 7 m f) := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {7 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 7 → K := Cassels.squarefreeCoeff (K := K) 7 m f
  let moment : ZMod 7 → ZMod 7 → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g (coeff r - coeff s))‖ ^ 2
  have htotal :
      2 * ((7 : ℝ) - 1) *
          ((Fintype.card G : ℝ)⁻¹ *
            ∑ g : G, ‖ι (g β)‖ ^ 2) =
        ∑ r : ZMod 7, ∑ s : ZMod 7, moment r s := by
    simpa [G, coeff, moment] using
      Cassels.squarefree_absolute_moment_pairwise 7 m hpm f hβ ι
  have htotal_lt :
      (∑ r : ZMod 7, ∑ s : ZMod 7, moment r s) < (234 : ℝ) / 5 := by
    rw [← htotal]
    change (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g β)‖ ^ 2 < (39 : ℝ) / 10 at hM
    nlinarith
  intro hinj
  have hlower : 47 ≤ ∑ r : ZMod 7, ∑ s : ZMod 7, moment r s := by
    apply SevenRootGraph.forty_seven_le_pairwise_sum coeff moment
    · intro r s
      dsimp only [moment]
      positivity
    · intro r s hrs
      exact OrbitMoments.one_le_absolute_second_moment
        ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r).sub
          (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f s))
        (sub_ne_zero.mpr (hinj.ne hrs)) ι
    · intro r s hrs hlt
      apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
        (7 * m)
        ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r).sub
          (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f s))
        (sub_ne_zero.mpr (hinj.ne hrs)) ι
      simpa only [moment, coeff, G] using hlt
  linarith

end Submission.SmallSquarefree
