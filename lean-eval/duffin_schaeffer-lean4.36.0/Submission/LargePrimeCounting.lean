import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Submission.Overlap

open Set

open scoped BigOperators

namespace Submission.Overlap

noncomputable section

def largePrimeDivisorSum (T : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter fun p : ℕ => T ≤ (p : ℝ), 1 / (p : ℝ)

def exceptionalCofactors (T M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter fun n => 2 ≤ largePrimeDivisorSum (T : ℝ) n

lemma largePrimeSum_le_divisorSums {T : ℝ} {q r : ℕ}
    (hq : q ≠ 0) (hr : r ≠ 0) :
    largePrimeSum T q r ≤
      largePrimeDivisorSum T q + largePrimeDivisorSum T r := by
  classical
  let kernelFactors := (reducedKernel q r).primeFactors.filter fun p : ℕ => T ≤ (p : ℝ)
  let leftFactors := q.primeFactors.filter fun p : ℕ => T ≤ (p : ℝ)
  let rightFactors := r.primeFactors.filter fun p : ℕ => T ≤ (p : ℝ)
  have hsubset : kernelFactors ⊆ leftFactors ∪ rightFactors := by
    intro p hp
    have hpData := Finset.mem_filter.mp hp
    have hpPrime := Nat.prime_of_mem_primeFactors hpData.1
    have hpKernel := Nat.dvd_of_mem_primeFactors hpData.1
    have hpProduct : p ∣ q * r := by
      rw [← gcd_sq_mul_reducedKernel q r]
      exact dvd_mul_of_dvd_right hpKernel _
    rcases hpPrime.dvd_mul.mp hpProduct with hpLeft | hpRight
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hpPrime, hpLeft, hq⟩, hpData.2⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hpPrime, hpRight, hr⟩, hpData.2⟩
  have hunion : (∑ p ∈ leftFactors ∪ rightFactors, 1 / (p : ℝ)) ≤
      (∑ p ∈ leftFactors, 1 / (p : ℝ)) +
        ∑ p ∈ rightFactors, 1 / (p : ℝ) := by
    calc
      (∑ p ∈ leftFactors ∪ rightFactors, 1 / (p : ℝ)) =
          (∑ p ∈ leftFactors, 1 / (p : ℝ)) +
            ∑ p ∈ rightFactors \ leftFactors, 1 / (p : ℝ) := by
        have heq : leftFactors ∪ rightFactors =
            leftFactors ∪ (rightFactors \ leftFactors) := by
          ext p
          simp only [Finset.mem_union, Finset.mem_sdiff]
          tauto
        rw [heq, Finset.sum_union Finset.disjoint_sdiff]
      _ ≤ (∑ p ∈ leftFactors, 1 / (p : ℝ)) +
          ∑ p ∈ rightFactors, 1 / (p : ℝ) := by
        have hsum : (∑ p ∈ rightFactors \ leftFactors, 1 / (p : ℝ)) ≤
            ∑ p ∈ rightFactors, 1 / (p : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          intro p hp hnot
          positivity
        exact add_le_add_right hsum _
  calc
    largePrimeSum T q r = ∑ p ∈ kernelFactors, 1 / (p : ℝ) := rfl
    _ ≤ ∑ p ∈ leftFactors ∪ rightFactors, 1 / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro p hp hnot
      positivity
    _ ≤ (∑ p ∈ leftFactors, 1 / (p : ℝ)) +
        ∑ p ∈ rightFactors, 1 / (p : ℝ) := hunion
    _ = largePrimeDivisorSum T q + largePrimeDivisorSum T r := rfl

private lemma prod_dvd_iff_of_primes (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (n : ℕ) :
    (∏ p ∈ s, p) ∣ n ↔ ∀ p ∈ s, p ∣ n := by
  constructor
  · intro hprod p hp
    exact (Finset.dvd_prod_of_mem id hp).trans hprod
  · intro hdvd
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hpnot ih =>
        rw [Finset.prod_insert hpnot]
        have hpPrime := hs p (by simp)
        have hsPrime : ∀ q ∈ s, q.Prime := by
          intro q hq
          exact hs q (by simp [hq])
        have hcoprime : p.Coprime (∏ q ∈ s, q) := by
          apply Nat.Coprime.prod_right
          intro q hq
          exact (Nat.coprime_primes hpPrime (hsPrime q hq)).mpr fun hpq =>
            hpnot (hpq ▸ hq)
        apply hcoprime.mul_dvd_of_dvd_of_dvd
        · exact hdvd p (by simp)
        · exact ih hsPrime (fun q hq => hdvd q (by simp [hq]))

private lemma card_multiples_le_div (s : Finset ℕ) {d M : ℕ}
    (hd : 0 < d) (hs : s ⊆ Finset.Icc 1 M) (hdvd : ∀ n ∈ s, d ∣ n) :
    s.card ≤ M / d := by
  let quotients := s.image fun n => n / d
  have hinjective : Set.InjOn (fun n => n / d) s := by
    intro x hx y hy hxy
    change x / d = y / d at hxy
    calc
      x = d * (x / d) := (Nat.mul_div_cancel' (hdvd x hx)).symm
      _ = d * (y / d) := by rw [hxy]
      _ = y := Nat.mul_div_cancel' (hdvd y hy)
  have hcard : quotients.card = s.card := Finset.card_image_iff.mpr hinjective
  have hsubset : quotients ⊆ Finset.Icc 1 (M / d) := by
    intro q hq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
    have hnIcc : n ∈ Finset.Icc 1 M := hs hn
    have hnBounds := Finset.mem_Icc.mp hnIcc
    have hdn : d ≤ n := Nat.le_of_dvd hnBounds.1 (hdvd n hn)
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr
      (Nat.ne_of_gt (Nat.div_pos hdn hd)), Nat.div_le_div_right hnBounds.2⟩
  calc
    s.card = quotients.card := hcard.symm
    _ ≤ (Finset.Icc 1 (M / d)).card := Finset.card_le_card hsubset
    _ = M / d := by simp

private lemma prod_dvdIndicator_eq (s : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) :
    (∏ p ∈ s, if p ∣ n then a p else 0) =
      if (∀ p ∈ s, p ∣ n) then ∏ p ∈ s, a p else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp, ih]
      by_cases hpn : p ∣ n <;> by_cases hs : ∀ q ∈ s, q ∣ n <;> simp [hpn, hs]

private lemma shifted_inv_sq_sum_le {T : ℕ} (hT : 1 ≤ T) (s : Finset ℕ)
    (hs : ∀ n ∈ s, T ≤ n) :
    (∑ n ∈ s, 1 / (n : ℝ) ^ 2) ≤ 2 / (T : ℝ) := by
  let f : ℝ → ℝ := fun x => x ^ (-2 : ℝ)
  have hsummable : Summable (fun n : ℕ => f n) := by
    simpa [f] using (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1))
  let shifted := s.image fun n => n - T
  have hsumEq : (∑ n ∈ s, f n) = ∑ k ∈ shifted, f (k + T) := by
    apply Finset.sum_bij (fun n _ => n - T)
    · intro n hn
      exact Finset.mem_image.mpr ⟨n, hn, rfl⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have hn₁ := hs n₁ hn₁
      have hn₂ := hs n₂ hn₂
      omega
    · intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      exact ⟨n, hn, rfl⟩
    · intro n hn
      congr
      exact_mod_cast (Nat.sub_add_cancel (hs n hn)).symm
  have hshiftSummable : Summable (fun k : ℕ => f (k + T)) := by
    have hinj : Function.Injective (fun k : ℕ => k + T) := fun _ _ => Nat.add_right_cancel
    simpa [Function.comp_def] using hsummable.comp_injective hinj
  have hfinite : (∑ k ∈ shifted, f (k + T)) ≤ ∑' k : ℕ, f (k + T) :=
    hshiftSummable.sum_le_tsum shifted fun k _ => by
      simpa only [Nat.cast_add] using Real.rpow_nonneg (Nat.cast_nonneg (k + T)) (-2 : ℝ)
  have hanti : AntitoneOn f (Set.Ici (T : ℝ)) := by
    apply (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num)).mono
    intro x hx
    exact lt_of_lt_of_le (show (0 : ℝ) < T by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT))
      (show (T : ℝ) ≤ x from hx)
  have hintegrable : MeasureTheory.IntegrableOn f (Set.Ioi (T : ℝ)) := by
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) (by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT))
  have hnonneg : ∀ x ∈ Set.Ioi (T : ℝ), 0 ≤ f x := by
    intro x hx
    exact Real.rpow_nonneg (le_trans (by positivity : (0 : ℝ) ≤ T) (Set.mem_Ioi.mp hx).le) _
  have htail : (∑' k : ℕ, f (k + T + 1 : ℕ)) ≤ 1 / (T : ℝ) := by
    calc
      (∑' k : ℕ, f (k + T + 1 : ℕ)) ≤ ∫ x in Set.Ioi (T : ℝ), f x := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (AntitoneOn.tsum_comp_add_le_integral (f := f) T hanti hintegrable hnonneg)
      _ = 1 / (T : ℝ) := by
        simp only [f]
        rw [integral_Ioi_rpow_of_lt (by norm_num) (by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT))]
        norm_num
        rw [Real.rpow_neg_one]
  have hsplit := hshiftSummable.sum_add_tsum_nat_add 1
  have htotal : (∑' k : ℕ, f (k + T)) ≤ 2 / (T : ℝ) := by
    calc
      (∑' k : ℕ, f (k + T)) = f T + ∑' k : ℕ, f (k + T + 1) := by
        rw [← hsplit]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          Nat.cast_add, Nat.cast_zero]
        congr 1
        apply tsum_congr
        intro k
        congr 1
        norm_num
        ring
      _ ≤ 1 / (T : ℝ) + 1 / (T : ℝ) := by
        gcongr
        · dsimp only [f]
          rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
          rw [Real.rpow_two]
          have hTreal : (1 : ℝ) ≤ T := by exact_mod_cast hT
          have hTpos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) hTreal
          rw [one_div]
          exact (inv_le_inv₀ (sq_pos_of_pos hTpos) hTpos).2 (by nlinarith)
        · simpa only [Nat.cast_add, Nat.cast_one] using htail
      _ = 2 / (T : ℝ) := by ring
  calc
    (∑ n ∈ s, 1 / (n : ℝ) ^ 2) = ∑ n ∈ s, f n := by
      apply Finset.sum_congr rfl
      intro n hn
      dsimp only [f]
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_two]
      simp only [one_div]
    _ = ∑ k ∈ shifted, f (k + T) := hsumEq
    _ ≤ ∑' k : ℕ, f (k + T) := hfinite
    _ ≤ 2 / (T : ℝ) := htotal

private lemma exp_sub_one_le_four_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 4 * x := by
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have hexpOne : Real.exp (1 : ℝ) ≤ 4 := by
    calc
      Real.exp (1 : ℝ) = Real.exp (1 / 2 + 1 / 2 : ℝ) := by norm_num
      _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
      _ ≤ 2 * 2 := mul_le_mul hhalf hhalf (Real.exp_pos _).le (by norm_num)
      _ = 4 := by norm_num
  have hexpX : Real.exp x ≤ 4 :=
    (Real.exp_le_exp.mpr hx1).trans hexpOne
  have honeSub : 1 - Real.exp (-x) ≤ x := by
    linarith [Real.add_one_le_exp (-x)]
  have hid : Real.exp x - 1 = Real.exp x * (1 - Real.exp (-x)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    norm_num
  rw [hid]
  exact (mul_le_mul_of_nonneg_left honeSub (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right hexpX hx0)

private lemma largePrimeDivisorSum_eq (T M n : ℕ)
    (hn : n ∈ Finset.Icc 1 M) :
    largePrimeDivisorSum (T : ℝ) n =
      ∑ p ∈ ((Finset.Icc T M).filter Nat.Prime).filter fun p => p ∣ n,
        1 / (p : ℝ) := by
  classical
  have hnBounds := Finset.mem_Icc.mp hn
  unfold largePrimeDivisorSum
  apply Finset.sum_congr
  · ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hpPrime, hpDvd, _⟩, hpT⟩
      have hpLe : p ≤ n := Nat.le_of_dvd (by omega) hpDvd
      exact ⟨⟨⟨by exact_mod_cast hpT, hpLe.trans hnBounds.2⟩, hpPrime⟩, hpDvd⟩
    · rintro ⟨⟨⟨hpT, hpM⟩, hpPrime⟩, hpDvd⟩
      exact ⟨⟨hpPrime, hpDvd, Nat.one_le_iff_ne_zero.mp hnBounds.1⟩,
        by exact_mod_cast hpT⟩
  · intro p hp
    rfl

private lemma exponentialMomentSum_le (T M : ℕ) (hT : 1 ≤ T) :
    (∑ n ∈ Finset.Icc 1 M,
      Real.exp ((T : ℝ) * largePrimeDivisorSum (T : ℝ) n)) ≤
        (M : ℝ) * Real.exp 8 := by
  classical
  let P := (Finset.Icc T M).filter Nat.Prime
  let a : ℕ → ℝ := fun p => Real.exp ((T : ℝ) / p) - 1
  have hPPrime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hPRange : ∀ p ∈ P, T ≤ p ∧ p ≤ M := by
    intro p hp
    exact Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
  have haNonneg : ∀ p, 0 ≤ a p := by
    intro p
    dsimp only [a]
    exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hpoint : ∀ n ∈ Finset.Icc 1 M,
      Real.exp ((T : ℝ) * largePrimeDivisorSum (T : ℝ) n) =
        ∑ s ∈ P.powerset, ∏ p ∈ s, if p ∣ n then a p else 0 := by
    intro n hn
    rw [largePrimeDivisorSum_eq T M n hn, Finset.mul_sum, Real.exp_sum]
    calc
      (∏ p ∈ P.filter fun p => p ∣ n, Real.exp ((T : ℝ) * (1 / (p : ℝ)))) =
          ∏ p ∈ P, (1 + if p ∣ n then a p else 0) := by
        rw [Finset.prod_filter]
        apply Finset.prod_congr rfl
        intro p hp
        dsimp only [a]
        by_cases hpn : p ∣ n
        · simp only [hpn, if_true]
          ring_nf
        · simp [hpn]
      _ = ∑ s ∈ P.powerset, ∏ p ∈ s, if p ∣ n then a p else 0 := by
        rw [Finset.prod_one_add]
  have hsubsetTerm : ∀ s ∈ P.powerset,
      (∑ n ∈ Finset.Icc 1 M, ∏ p ∈ s, if p ∣ n then a p else 0) ≤
        (M : ℝ) * ∏ p ∈ s, a p / p := by
    intro s hsPowerset
    have hsP : s ⊆ P := Finset.mem_powerset.mp hsPowerset
    let d := ∏ p ∈ s, p
    let multiples := (Finset.Icc 1 M).filter fun n => d ∣ n
    have hsPrime : ∀ p ∈ s, p.Prime := fun p hp => hPPrime p (hsP hp)
    have hdPos : 0 < d := Finset.prod_pos fun p hp => (hsPrime p hp).pos
    have hcondition : ∀ n, (∀ p ∈ s, p ∣ n) ↔ d ∣ n := by
      intro n
      exact (prod_dvd_iff_of_primes s hsPrime n).symm
    have hsum : (∑ n ∈ Finset.Icc 1 M,
        ∏ p ∈ s, if p ∣ n then a p else 0) =
          (multiples.card : ℝ) * ∏ p ∈ s, a p := by
      simp_rw [prod_dvdIndicator_eq, hcondition]
      rw [← Finset.sum_filter]
      simp only [multiples, Finset.sum_const, nsmul_eq_mul]
    have hcardNat : multiples.card ≤ M / d := by
      apply card_multiples_le_div multiples hdPos
      · exact fun n hn => (Finset.mem_filter.mp hn).1
      · intro n hn
        exact (Finset.mem_filter.mp hn).2
    have hcastDiv : (multiples.card : ℝ) ≤ (M : ℝ) / d := by
      calc
        (multiples.card : ℝ) ≤ (M / d : ℕ) := by exact_mod_cast hcardNat
        _ ≤ (M : ℝ) / d := by
          apply (le_div_iff₀ (by positivity)).2
          exact_mod_cast Nat.div_mul_le_self M d
    have hprodNonneg : 0 ≤ ∏ p ∈ s, a p :=
      Finset.prod_nonneg fun p _ => haNonneg p
    rw [hsum]
    calc
      (multiples.card : ℝ) * ∏ p ∈ s, a p ≤
          ((M : ℝ) / d) * ∏ p ∈ s, a p :=
        mul_le_mul_of_nonneg_right hcastDiv hprodNonneg
      _ = (M : ℝ) * ∏ p ∈ s, a p / p := by
        rw [Finset.prod_div_distrib]
        have hdCast : (d : ℝ) = ∏ p ∈ s, (p : ℝ) := by simp [d]
        rw [← hdCast]
        field_simp
  calc
    (∑ n ∈ Finset.Icc 1 M,
        Real.exp ((T : ℝ) * largePrimeDivisorSum (T : ℝ) n)) =
        ∑ s ∈ P.powerset,
          ∑ n ∈ Finset.Icc 1 M, ∏ p ∈ s, if p ∣ n then a p else 0 := by
      calc
        _ = ∑ n ∈ Finset.Icc 1 M,
            ∑ s ∈ P.powerset, ∏ p ∈ s, if p ∣ n then a p else 0 := by
          exact Finset.sum_congr rfl fun n hn => hpoint n hn
        _ = _ := Finset.sum_comm
    _ ≤ ∑ s ∈ P.powerset, (M : ℝ) * ∏ p ∈ s, a p / p := by
      exact Finset.sum_le_sum fun s hs => hsubsetTerm s hs
    _ = (M : ℝ) * ∏ p ∈ P, (1 + a p / p) := by
      rw [← Finset.mul_sum, ← Finset.prod_one_add]
    _ ≤ (M : ℝ) * ∏ p ∈ P,
        Real.exp (4 * (T : ℝ) * (1 / (p : ℝ) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
      apply Finset.prod_le_prod₀
      · intro p hp
        exact add_nonneg (by norm_num) (div_nonneg (haNonneg p) (Nat.cast_nonneg p))
      · intro p hp
        have hpRange := hPRange p hp
        have hpPos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by omega) hpRange.1)
        have hx0 : 0 ≤ (T : ℝ) / p := by positivity
        have hx1 : (T : ℝ) / p ≤ 1 := (div_le_one hpPos).mpr (by exact_mod_cast hpRange.1)
        have haBound : a p ≤ 4 * ((T : ℝ) / p) :=
          exp_sub_one_le_four_mul hx0 hx1
        calc
          1 + a p / p ≤ 1 + (4 * ((T : ℝ) / p)) / p := by gcongr
          _ = 1 + 4 * (T : ℝ) * (1 / (p : ℝ) ^ 2) := by field_simp
          _ ≤ Real.exp (4 * (T : ℝ) * (1 / (p : ℝ) ^ 2)) := by
            simpa only [add_comm] using
              Real.add_one_le_exp (4 * (T : ℝ) * (1 / (p : ℝ) ^ 2))
    _ = (M : ℝ) * Real.exp
        (4 * (T : ℝ) * ∑ p ∈ P, 1 / (p : ℝ) ^ 2) := by
      rw [← Real.exp_sum]
      congr 2
      rw [Finset.mul_sum]
    _ ≤ (M : ℝ) * Real.exp 8 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
      apply Real.exp_le_exp.mpr
      have htail : (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 2 / (T : ℝ) := by
        apply shifted_inv_sq_sum_le hT P
        intro p hp
        exact (hPRange p hp).1
      have hTpos : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
      calc
        4 * (T : ℝ) * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 ≤
            4 * (T : ℝ) * (2 / (T : ℝ)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
        _ = 8 := by field_simp; norm_num

theorem exceptionalCofactors_card_le (T M : ℕ) (hT : 8 ≤ T) :
    ((exceptionalCofactors T M).card : ℝ) ≤
      (M : ℝ) * Real.exp (-(T : ℝ)) := by
  let rare := exceptionalCofactors T M
  have hmoment := exponentialMomentSum_le T M (by omega)
  have hrareSubset : rare ⊆ Finset.Icc 1 M := by
    simpa only [rare, exceptionalCofactors] using
      (Finset.filter_subset (fun n => 2 ≤ largePrimeDivisorSum (T : ℝ) n)
        (Finset.Icc 1 M))
  have hlower : (rare.card : ℝ) * Real.exp (2 * (T : ℝ)) ≤
      ∑ n ∈ rare, Real.exp ((T : ℝ) * largePrimeDivisorSum (T : ℝ) n) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro n hn
    have hnRare := (Finset.mem_filter.mp hn).2
    norm_num only [Nat.cast_one, one_mul]
    apply Real.exp_le_exp.mpr
    have hT0 : (0 : ℝ) ≤ T := by positivity
    nlinarith
  have hupper : (∑ n ∈ rare,
      Real.exp ((T : ℝ) * largePrimeDivisorSum (T : ℝ) n)) ≤
      ∑ n ∈ Finset.Icc 1 M,
        Real.exp ((T : ℝ) * largePrimeDivisorSum (T : ℝ) n) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hrareSubset
    intro n hn hnot
    exact (Real.exp_pos _).le
  have hcombined : (rare.card : ℝ) * Real.exp (2 * (T : ℝ)) ≤
      (M : ℝ) * Real.exp 8 := hlower.trans (hupper.trans hmoment)
  have hdiv : (rare.card : ℝ) ≤
      (M : ℝ) * Real.exp 8 / Real.exp (2 * (T : ℝ)) := by
    exact (le_div_iff₀ (Real.exp_pos _)).2 hcombined
  calc
    (rare.card : ℝ) ≤
        (M : ℝ) * Real.exp 8 / Real.exp (2 * (T : ℝ)) := hdiv
    _ = (M : ℝ) * Real.exp (8 - 2 * (T : ℝ)) := by
      rw [Real.exp_sub]
      ring
    _ ≤ (M : ℝ) * Real.exp (-(T : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
      apply Real.exp_le_exp.mpr
      have hTreal : (8 : ℝ) ≤ T := by exact_mod_cast hT
      linarith

end

end Submission.Overlap
