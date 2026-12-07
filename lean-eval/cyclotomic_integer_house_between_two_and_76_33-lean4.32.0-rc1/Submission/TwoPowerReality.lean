import Submission.ShiftedSmallHouse
import Submission.TwoPower

namespace Submission.TwoPowerReality

open NumberField

noncomputable section

lemma isOfFinOrder_pow_conductor_of_even
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    (hn_even : Even n) {u : K} (hu : IsOfFinOrder u) : u ^ n = 1 := by
  have halg : (inferInstance : Algebra ℚ K) =
      (DivisionRing.toRatAlgebra : Algebra ℚ K) := Subsingleton.elim _ _
  cases halg
  have horder_pos : 0 < orderOf u := hu.orderOf_pos
  letI : NeZero (orderOf u) := ⟨horder_pos.ne'⟩
  have hdiv : orderOf u ∣ NumberField.Units.torsionOrder K :=
    NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot (n := orderOf u)
      (IsPrimitiveRoot.orderOf u)
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := n), if_pos hn_even] at hdiv
  exact (IsPrimitiveRoot.orderOf u).pow_eq_one_iff_dvd n |>.2 hdiv

lemma root_normal_form
    {K : Type*} [Field K] (d : ℕ) [NeZero d]
    {z u : K} (hz : IsPrimitiveRoot z (2 * d)) (hu : u ^ (2 * d) = 1) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∃ j : ℕ, j < d ∧ u = (s : K) * z ^ j := by
  obtain ⟨a, ha, hza⟩ := hz.eq_pow_of_pow_eq_one hu
  have hzd_primitive : IsPrimitiveRoot (z ^ d) 2 := by
    exact hz.pow (Nat.mul_pos (by norm_num) (NeZero.pos d)) (Nat.mul_comm 2 d)
  have hzd : z ^ d = -1 :=
    IsPrimitiveRoot.eq_neg_one_of_two_right hzd_primitive
  by_cases had : a < d
  · exact ⟨1, Or.inl rfl, a, had, by simpa using hza.symm⟩
  · have hj : a - d < d := by omega
    refine ⟨-1, Or.inr rfl, a - d, hj, ?_⟩
    calc
      u = z ^ a := hza.symm
      _ = z ^ (d + (a - d)) := by congr 1; omega
      _ = z ^ d * z ^ (a - d) := pow_add _ _ _
      _ = (-(1 : K)) * z ^ (a - d) := by rw [hzd]
      _ = ((-1 : ℤ) : K) * z ^ (a - d) := by norm_num

lemma no_zero_sum_of_three_signed_inverse_pairs
    {K : Type*} [Field K] [Algebra ℚ K]
    (d : ℕ) [NeZero d] [IsCyclotomicExtension {2 * d} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z (2 * d))
    (hdim : (hz.powerBasis ℚ).dim = d)
    (s₁ s₂ s₃ : ℤ)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hs₃ : s₃ = 1 ∨ s₃ = -1)
    (j₁ j₂ j₃ : ℕ)
    (hj₁_pos : 0 < j₁) (hj₂_pos : 0 < j₂) (hj₃_pos : 0 < j₃)
    (hj₁ : j₁ < d) (hj₂ : j₂ < d) (hj₃ : j₃ < d) :
    (s₁ : K) * z ^ j₁ + (s₂ : K) * z ^ j₂ + (s₃ : K) * z ^ j₃ +
        ((s₁ : K) * z ^ (d - j₁) + (s₂ : K) * z ^ (d - j₂) +
          (s₃ : K) * z ^ (d - j₃)) ≠ 0 := by
  let pb := hz.powerBasis ℚ
  let index (q : ℕ) (hq : q < d) : Fin pb.dim :=
    ⟨q, by simpa only [pb, hdim] using hq⟩
  let coord (q : ℕ) (hq : q < d) : K →ₗ[ℚ] ℚ :=
    pb.basis.coord (index q hq)
  have hbasis (q : ℕ) (hq : q < d) :
      pb.basis (index q hq) = z ^ q := by
    rw [PowerBasis.coe_basis]
    change pb.gen ^ q = z ^ q
    rw [show pb.gen = z by exact IsPrimitiveRoot.powerBasis_gen ℚ hz]
  have hcoord_pow (q r : ℕ) (hq : q < d) (hr : r < d) :
      coord q hq (z ^ r) = if r = q then 1 else 0 := by
    rw [← hbasis r hr]
    simp only [coord]
    rw [show pb.basis.coord (index q hq) (pb.basis (index r hr)) =
        if index r hr = index q hq then 1 else 0 by
      change pb.basis.repr (pb.basis (index r hr)) (index q hq) = _
      exact
        (pb.basis.repr_self_apply (index r hr) (index q hq))]
    simp only [Fin.ext_iff, index]
  have hcoord_term (q r : ℕ) (hq : q < d) (hr : r < d) (s : ℤ) :
      coord q hq ((s : K) * z ^ r) =
        (s : ℚ) * (if r = q then 1 else 0) := by
    rw [show (s : K) * z ^ r = (s : ℚ) • z ^ r by
      simp only [Algebra.smul_def, map_intCast]]
    rw [map_smul, hcoord_pow q r hq hr]
    rfl
  have hcomp₁ : d - j₁ < d := by omega
  have hcomp₂ : d - j₂ < d := by omega
  have hcomp₃ : d - j₃ < d := by omega
  let pairCoeff (q r : ℕ) : ℚ :=
    (if r = q then 1 else 0) + (if d - r = q then 1 else 0)
  have hcoordinate (q : ℕ) (hq : q < d)
      (hzero :
        (s₁ : K) * z ^ j₁ + (s₂ : K) * z ^ j₂ + (s₃ : K) * z ^ j₃ +
            ((s₁ : K) * z ^ (d - j₁) + (s₂ : K) * z ^ (d - j₂) +
              (s₃ : K) * z ^ (d - j₃)) = 0) :
      (s₁ : ℚ) * pairCoeff q j₁ + (s₂ : ℚ) * pairCoeff q j₂ +
          (s₃ : ℚ) * pairCoeff q j₃ = 0 := by
    have hc := congrArg (coord q hq) hzero
    simp only [map_add, map_zero,
      hcoord_term q j₁ hq hj₁, hcoord_term q j₂ hq hj₂,
      hcoord_term q j₃ hq hj₃,
      hcoord_term q (d - j₁) hq hcomp₁,
      hcoord_term q (d - j₂) hq hcomp₂,
      hcoord_term q (d - j₃) hq hcomp₃] at hc
    dsimp only [pairCoeff]
    linarith
  have hpair_in (q r : ℕ) (hq_pos : 0 < q) (hq : q < d)
      (hr_pos : 0 < r) (hr : r < d) (horbit : r = q ∨ r = d - q) :
      pairCoeff q r = if d - q = q then 2 else 1 := by
    dsimp only [pairCoeff]
    by_cases hself : d - q = q
    · have hrq : r = q := by rcases horbit with h | h <;> omega
      norm_num [hrq, hself]
    · rcases horbit with hrq | hrq
      · subst r
        simp [hself]
      · have hqr : d - r = q := by omega
        have hcancel : d - (d - q) = q := by omega
        norm_num [hrq, hself, hcancel]
  have hpair_out (q r : ℕ) (hq_pos : 0 < q) (hq : q < d)
      (hr_pos : 0 < r) (hr : r < d) (horbit : ¬ (r = q ∨ r = d - q)) :
      pairCoeff q r = 0 := by
    have hrq : r ≠ q := fun h => horbit (Or.inl h)
    have hcomp : d - r ≠ q := by
      intro h
      apply horbit (Or.inr ?_)
      omega
    simp [pairCoeff, hrq, hcomp]
  intro hzero
  by_cases h₂ : j₂ = j₁ ∨ j₂ = d - j₁
  · by_cases h₃ : j₃ = j₁ ∨ j₃ = d - j₁
    · have hc := hcoordinate j₁ hj₁ hzero
      rw [hpair_in j₁ j₁ hj₁_pos hj₁ hj₁_pos hj₁ (Or.inl rfl),
        hpair_in j₁ j₂ hj₁_pos hj₁ hj₂_pos hj₂ h₂,
        hpair_in j₁ j₃ hj₁_pos hj₁ hj₃_pos hj₃ h₃] at hc
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
        rcases hs₃ with rfl | rfl <;> split at hc <;> norm_num at hc
    · have h₁out : ¬ (j₁ = j₃ ∨ j₁ = d - j₃) := by
        intro h
        apply h₃
        rcases h with h | h
        · exact Or.inl h.symm
        · right
          omega
      have h₂out : ¬ (j₂ = j₃ ∨ j₂ = d - j₃) := by
        intro h
        apply h₃
        rcases h₂ with h₂ | h₂ <;> rcases h with h | h <;> omega
      have hc := hcoordinate j₃ hj₃ hzero
      rw [hpair_out j₃ j₁ hj₃_pos hj₃ hj₁_pos hj₁ h₁out,
        hpair_out j₃ j₂ hj₃_pos hj₃ hj₂_pos hj₂ h₂out,
        hpair_in j₃ j₃ hj₃_pos hj₃ hj₃_pos hj₃ (Or.inl rfl)] at hc
      rcases hs₃ with rfl | rfl <;> split at hc <;> norm_num at hc
  · by_cases h₃ : j₃ = j₁ ∨ j₃ = d - j₁
    · have h₁out : ¬ (j₁ = j₂ ∨ j₁ = d - j₂) := by
        intro h
        apply h₂
        rcases h with h | h
        · exact Or.inl h.symm
        · right
          omega
      have h₃out : ¬ (j₃ = j₂ ∨ j₃ = d - j₂) := by
        intro h
        apply h₂
        rcases h₃ with h₃ | h₃ <;> rcases h with h | h <;> omega
      have hc := hcoordinate j₂ hj₂ hzero
      rw [hpair_out j₂ j₁ hj₂_pos hj₂ hj₁_pos hj₁ h₁out,
        hpair_in j₂ j₂ hj₂_pos hj₂ hj₂_pos hj₂ (Or.inl rfl),
        hpair_out j₂ j₃ hj₂_pos hj₂ hj₃_pos hj₃ h₃out] at hc
      rcases hs₂ with rfl | rfl <;> split at hc <;> norm_num at hc
    · have hc := hcoordinate j₁ hj₁ hzero
      rw [hpair_in j₁ j₁ hj₁_pos hj₁ hj₁_pos hj₁ (Or.inl rfl),
        hpair_out j₁ j₂ hj₁_pos hj₁ hj₂_pos hj₂ h₂,
        hpair_out j₁ j₃ hj₁_pos hj₁ hj₃_pos hj₃ h₃] at hc
      rcases hs₁ with rfl | rfl <;> split at hc <;> norm_num at hc

lemma signed_normal_form_inv
    {K : Type*} [Field K] (d : ℕ) [NeZero d]
    {z : K} (hz : IsPrimitiveRoot z (2 * d))
    (s : ℤ) (hs : s = 1 ∨ s = -1) (j : ℕ) (_hj_pos : 0 < j) (hj : j < d) :
    ((s : K) * z ^ j)⁻¹ = -(s : K) * z ^ (d - j) := by
  have hzd_primitive : IsPrimitiveRoot (z ^ d) 2 :=
    hz.pow (Nat.mul_pos (by norm_num) (NeZero.pos d)) (Nat.mul_comm 2 d)
  have hzd : z ^ d = -1 :=
    IsPrimitiveRoot.eq_neg_one_of_two_right hzd_primitive
  apply inv_eq_of_mul_eq_one_right
  calc
    (s : K) * z ^ j * (-(s : K) * z ^ (d - j)) =
        -(z ^ j * z ^ (d - j)) := by
          rcases hs with rfl | rfl <;> norm_num
    _ = -(z ^ (j + (d - j))) := by rw [pow_add]
    _ = -(z ^ d) := by congr 2; omega
    _ = 1 := by rw [hzd]; norm_num

lemma complex_star_eq_inv_of_isOfFinOrder
    {K : Type*} [Field K] {u : K} (ι : K →+* ℂ) (hu : IsOfFinOrder u) :
    star (ι u) = ι u⁻¹ := by
  obtain ⟨q, hq, huq⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
  have hpow : (ι u) ^ q = 1 := by rw [← map_pow, huq, map_one]
  have hnorm : ‖ι u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hpow hq.ne'
  have hnormSq : Complex.normSq (ι u) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  rw [map_inv₀, Complex.inv_def, hnormSq]
  simp only [inv_one, Complex.ofReal_one, mul_one, Complex.star_def]

lemma real_sum_three_roots_has_real_summand
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (d : ℕ) [NeZero d] [IsCyclotomicExtension {2 * d} ℚ K]
    (hdim : ((IsCyclotomicExtension.zeta_spec (2 * d) ℚ K).powerBasis ℚ).dim = d)
    {u v w : K} (hu : IsOfFinOrder u) (hv : IsOfFinOrder v)
    (hw : IsOfFinOrder w)
    (hreal : u + v + w ∈ NumberField.maximalRealSubfield K) :
    u = 1 ∨ u = -1 ∨ v = 1 ∨ v = -1 ∨ w = 1 ∨ w = -1 := by
  let z : K := IsCyclotomicExtension.zeta (2 * d) ℚ K
  have hz : IsPrimitiveRoot z (2 * d) :=
    IsCyclotomicExtension.zeta_spec (2 * d) ℚ K
  have heven : Even (2 * d) := ⟨d, by ring⟩
  obtain ⟨s₁, hs₁, j₁, hj₁, huform⟩ :=
    root_normal_form d hz
      (isOfFinOrder_pow_conductor_of_even (2 * d) heven hu)
  obtain ⟨s₂, hs₂, j₂, hj₂, hvform⟩ :=
    root_normal_form d hz
      (isOfFinOrder_pow_conductor_of_even (2 * d) heven hv)
  obtain ⟨s₃, hs₃, j₃, hj₃, hwform⟩ :=
    root_normal_form d hz
      (isOfFinOrder_pow_conductor_of_even (2 * d) heven hw)
  by_cases hj₁_zero : j₁ = 0
  · rw [huform, hj₁_zero, pow_zero, mul_one]
    rcases hs₁ with rfl | rfl
    · exact Or.inl (by norm_num)
    · exact Or.inr (Or.inl (by norm_num))
  by_cases hj₂_zero : j₂ = 0
  · rw [hvform, hj₂_zero, pow_zero, mul_one]
    rcases hs₂ with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (by norm_num)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
  by_cases hj₃_zero : j₃ = 0
  · rw [hwform, hj₃_zero, pow_zero, mul_one]
    rcases hs₃ with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by norm_num)))))
  have hj₁_pos : 0 < j₁ := Nat.pos_of_ne_zero hj₁_zero
  have hj₂_pos : 0 < j₂ := Nat.pos_of_ne_zero hj₂_zero
  have hj₃_pos : 0 < j₃ := Nat.pos_of_ne_zero hj₃_zero
  let ι : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  have hfixed := Helpers.embedding_fixed_by_conj_of_mem_maximalRealSubfield hreal ι
  have hinvsum : u + v + w = u⁻¹ + v⁻¹ + w⁻¹ := by
    apply ι.injective
    simp only [map_add]
    calc
      ι u + ι v + ι w = star (ι u + ι v + ι w) := by
        simpa only [map_add] using hfixed.symm
      _ = star (ι u) + star (ι v) + star (ι w) := by
        simp only [star_add]
      _ = ι u⁻¹ + ι v⁻¹ + ι w⁻¹ := by
        rw [complex_star_eq_inv_of_isOfFinOrder ι hu,
          complex_star_eq_inv_of_isOfFinOrder ι hv,
          complex_star_eq_inv_of_isOfFinOrder ι hw]
  have huinv := signed_normal_form_inv d hz s₁ hs₁ j₁ hj₁_pos hj₁
  have hvinv := signed_normal_form_inv d hz s₂ hs₂ j₂ hj₂_pos hj₂
  have hwinv := signed_normal_form_inv d hz s₃ hs₃ j₃ hj₃_pos hj₃
  rw [huform, hvform, hwform] at hinvsum
  rw [huinv, hvinv, hwinv] at hinvsum
  have hzero :
      (s₁ : K) * z ^ j₁ + (s₂ : K) * z ^ j₂ + (s₃ : K) * z ^ j₃ +
          ((s₁ : K) * z ^ (d - j₁) + (s₂ : K) * z ^ (d - j₂) +
            (s₃ : K) * z ^ (d - j₃)) = 0 := by
    linear_combination hinvsum
  exact (no_zero_sum_of_three_signed_inverse_pairs d hz hdim
    s₁ s₂ s₃ hs₁ hs₂ hs₃ j₁ j₂ j₃ hj₁_pos hj₂_pos hj₃_pos
      hj₁ hj₂ hj₃ hzero).elim

theorem conclusion_of_two_power_conductor
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (k : ℕ) [NeZero (2 ^ k)] [IsCyclotomicExtension {2 ^ k} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4) :
    house β = (Real.sqrt 7 + Real.sqrt 3) / 2 ∨
      house β = Real.sqrt 5 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) ∨
      house β = (1 + Real.sqrt 5) / Real.sqrt 2 ∨
      house β = (1 + Real.sqrt 13) / 2 := by
  by_cases hk : k = 0
  · subst k
    exact Helpers.cyclotomic_integer_house_between_two_and_76_33_of_le_two
      (K := K) (2 ^ 0) (by norm_num) hβ_int hβ_bounds
  · obtain ⟨l, hlroots, hlsum, hllen⟩ :=
      TwoPower.hasRootListBudget_of_two_power k hβ_int ι hM
    have hllen_lt : (l.length : ℝ) < 4 := hllen.trans_lt hM
    have hllen_nat_lt : l.length < 4 := by
      exact_mod_cast hllen_lt
    have hllen_three : l.length ≤ 3 := by
      omega
    rcases l with _ | ⟨u, l⟩
    · simp only [List.sum_nil] at hlsum
      subst β
      have hhouse_zero : house (0 : K) = 0 := by
        simpa using NumberField.house_intCast (K := K) 0
      rw [hhouse_zero] at hβ_bounds
      norm_num at hβ_bounds
    · rcases l with _ | ⟨v, l⟩
      · have hu : IsOfFinOrder u := hlroots u (by simp)
        simp only [List.sum_cons, List.sum_nil, add_zero] at hlsum
        rw [hlsum] at hu
        have hhouse := Cassels.house_eq_one_of_isOfFinOrder hu
        linarith
      · rcases l with _ | ⟨w, l⟩
        · have hu : IsOfFinOrder u := hlroots u (by simp)
          have hv : IsOfFinOrder v := hlroots v (by simp)
          have hsum : u + v = β := by
            simpa only [List.sum_cons, List.sum_nil, add_zero] using hlsum
          have htwo : Cassels.IsSumOfTwoRootsOfUnity β :=
            ⟨u, v, hu, hv, hsum.symm⟩
          have hhouse := Cassels.house_le_two_of_isSumOfTwoRootsOfUnity htwo
          linarith
        · rcases l with _ | ⟨t, l⟩
          · have hu : IsOfFinOrder u := hlroots u (by simp)
            have hv : IsOfFinOrder v := hlroots v (by simp)
            have hw : IsOfFinOrder w := hlroots w (by simp)
            have hsum : u + v + w = β := by
              simpa only [List.sum_cons, List.sum_nil, add_zero, add_assoc]
                using hlsum
            let d : ℕ := 2 ^ (k - 1)
            have hd_ne : d ≠ 0 := by positivity
            letI : NeZero d := ⟨hd_ne⟩
            have hn : 2 ^ k = 2 * d := by
              obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
              simp [d, pow_succ, mul_comm]
            have hcycl : IsCyclotomicExtension {2 * d} ℚ K := by
              simpa only [← hn] using
                (inferInstance : IsCyclotomicExtension {2 ^ k} ℚ K)
            letI : IsCyclotomicExtension {2 * d} ℚ K := hcycl
            let z : K := IsCyclotomicExtension.zeta (2 * d) ℚ K
            let hz : IsPrimitiveRoot z (2 * d) :=
              IsCyclotomicExtension.zeta_spec (2 * d) ℚ K
            have htotient : (2 * d).totient = d := by
              rw [← hn, Nat.totient_prime_pow (by norm_num)
                (Nat.pos_of_ne_zero hk)]
              simp only [d]
              norm_num
            have hdim : (hz.powerBasis ℚ).dim = d := by
              rw [← (hz.powerBasis ℚ).finrank]
              rw [IsCyclotomicExtension.finrank K
                (Polynomial.cyclotomic.irreducible_rat (NeZero.pos (2 * d)))]
              exact htotient
            have hsum_real :
                u + v + w ∈ NumberField.maximalRealSubfield K := by
              rw [hsum]
              exact hβ_real
            have hrealroot := real_sum_three_roots_has_real_summand d hdim
              hu hv hw hsum_real
            have hshift : house (β - 1) ≤ 2 ∨ house (β + 1) ≤ 2 := by
              rcases hrealroot with
                hu_one | hu_neg | hv_one | hv_neg | hw_one | hw_neg
              · left
                apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
                exact ⟨v, w, hv, hw, by rw [← hsum, hu_one]; ring⟩
              · right
                apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
                exact ⟨v, w, hv, hw, by rw [← hsum, hu_neg]; ring⟩
              · left
                apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
                exact ⟨u, w, hu, hw, by rw [← hsum, hv_one]; ring⟩
              · right
                apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
                exact ⟨u, w, hu, hw, by rw [← hsum, hv_neg]; ring⟩
              · left
                apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
                exact ⟨u, v, hu, hv, by rw [← hsum, hw_one]; ring⟩
              · right
                apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
                exact ⟨u, v, hu, hv, by rw [← hsum, hw_neg]; ring⟩
            exact Or.inr (Or.inr (Or.inl
              (ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
                hβ_int hβ_real hβ_bounds hshift)))
          · simp only [List.length_cons] at hllen_three
            omega

end

end Submission.TwoPowerReality
