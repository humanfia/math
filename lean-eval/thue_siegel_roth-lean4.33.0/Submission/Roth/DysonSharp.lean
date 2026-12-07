import Submission.Roth.Dyson
import Submission.Roth.Transfer

namespace Submission.Roth

private lemma sum_range_max_sub_div_eq
    (r d : ℕ) (threshold : ℝ)
    (hbound : ∀ i < r, (i : ℝ) / d ≤ threshold) :
    (∑ i ∈ Finset.range r, max 0 (threshold - (i : ℝ) / d)) =
      (r : ℝ) * threshold -
        (∑ i ∈ Finset.range r, (i : ℝ)) / d := by
  calc
    (∑ i ∈ Finset.range r, max 0 (threshold - (i : ℝ) / d)) =
        ∑ i ∈ Finset.range r, (threshold - (i : ℝ) / d) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [max_eq_right]
      exact sub_nonneg.mpr (hbound i (Finset.mem_range.mp hi))
    _ = (r : ℝ) * threshold -
        (∑ i ∈ Finset.range r, (i : ℝ)) / d := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_div]
      simp [mul_comm]

private lemma two_mul_sum_range_cast (r : ℕ) :
    (2 : ℝ) * (∑ i ∈ Finset.range r, (i : ℝ)) =
      (r : ℝ) * (r - 1 : ℕ) := by
  have hsum := Finset.sum_range_id_mul_two r
  have hcast := congrArg (fun value : ℕ ↦ (value : ℝ)) hsum
  push_cast at hcast
  nlinarith

theorem quarter_mul_min_le_sum_range_max_sub_div
    (r d : ℕ) (threshold : ℝ) (hr : 0 < r) (hd : 0 < d)
    (hrd : r ≤ d + 1) :
    (r : ℝ) / 4 * min threshold (threshold ^ 2) ≤
      ∑ i ∈ Finset.range r, max 0 (threshold - (i : ℝ) / d) := by
  have hr_real : (0 : ℝ) < r := by exact_mod_cast hr
  have hd_real : (0 : ℝ) < d := by exact_mod_cast hd
  have hr_pred : r - 1 ≤ d := by omega
  have hr_pred_real : ((r - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hr_pred
  by_cases hthreshold : 0 < threshold
  · by_cases hone : 1 ≤ threshold
    · have hbound : ∀ i < r, (i : ℝ) / d ≤ threshold := by
        intro i hi
        have hi_pred : i ≤ r - 1 := by omega
        have hi_d : i ≤ d := hi_pred.trans hr_pred
        have hquotient : (i : ℝ) / d ≤ 1 := by
          apply (div_le_one hd_real).2
          exact_mod_cast hi_d
        exact hquotient.trans hone
      rw [sum_range_max_sub_div_eq r d threshold hbound]
      have hsum := two_mul_sum_range_cast r
      have hsum_bound :
          (∑ i ∈ Finset.range r, (i : ℝ)) / d ≤ (r : ℝ) / 2 := by
        apply (div_le_iff₀ hd_real).2
        nlinarith
      have hmin : min threshold (threshold ^ 2) = threshold := by
        rw [min_eq_left]
        nlinarith [mul_nonneg hthreshold.le (sub_nonneg.mpr hone)]
      rw [hmin]
      nlinarith
    · have hone' : threshold < 1 := lt_of_not_ge hone
      by_cases hr_one : r = 1
      · subst r
        have hsq : threshold ^ 2 ≤ threshold := by
          nlinarith [mul_nonneg hthreshold.le (sub_nonneg.mpr hone'.le)]
        have hsum_one :
            (∑ i ∈ Finset.range 1,
              max 0 (threshold - (i : ℝ) / d)) = threshold := by
          simp [max_eq_right hthreshold.le]
        rw [hsum_one]
        rw [min_eq_right hsq]
        simpa only [Nat.cast_one] using
          ((by nlinarith [sq_nonneg threshold] :
            (1 : ℝ) / 4 * threshold ^ 2 ≤ threshold ^ 2).trans hsq)
      · have hr_two : 2 ≤ r := by omega
        let k : ℕ := Nat.floor (threshold * d) + 1
        have hproduct_nonneg : 0 ≤ threshold * (d : ℝ) :=
          mul_nonneg hthreshold.le hd_real.le
        have hk_lower : threshold * (d : ℝ) < k := by
          simpa [k] using Nat.lt_floor_add_one (threshold * (d : ℝ))
        have hk_upper : ((k - 1 : ℕ) : ℝ) ≤ threshold * d := by
          have hfloor := Nat.floor_le hproduct_nonneg
          simpa [k] using hfloor
        have hk_pos : 0 < k := by simp [k]
        have hmin : min threshold (threshold ^ 2) = threshold ^ 2 := by
          rw [min_eq_right]
          nlinarith [mul_nonneg hthreshold.le (sub_nonneg.mpr hone'.le)]
        rw [hmin]
        by_cases hkr : k ≤ r
        · have hsubset : Finset.range k ⊆ Finset.range r :=
            Finset.range_mono hkr
          have hbound : ∀ i < k, (i : ℝ) / d ≤ threshold := by
            intro i hi
            have hi_floor : i ≤ k - 1 := by omega
            apply (div_le_iff₀ hd_real).2
            exact (by exact_mod_cast hi_floor : (i : ℝ) ≤ (k - 1 : ℕ)).trans
              hk_upper
          have hpartial := sum_range_max_sub_div_eq k d threshold hbound
          have hsum_nonneg :
              (∑ i ∈ Finset.range k, max 0 (threshold - (i : ℝ) / d)) ≤
              ∑ i ∈ Finset.range r, max 0 (threshold - (i : ℝ) / d) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
            intro i _ _
            exact le_max_left _ _
          rw [hpartial] at hsum_nonneg
          have hsum := two_mul_sum_range_cast k
          have hk_half :
              (∑ i ∈ Finset.range k, (i : ℝ)) / d ≤
                (k : ℝ) * threshold / 2 := by
            apply (div_le_iff₀ hd_real).2
            nlinarith
          have hd_lower : (r : ℝ) / 2 ≤ d := by
            have : ((r - 1 : ℕ) : ℝ) ≥ (r : ℝ) / 2 := by
              have hnat : r ≤ 2 * (r - 1) := by omega
              have hcast : (r : ℝ) ≤ 2 * ((r - 1 : ℕ) : ℝ) := by
                exact_mod_cast hnat
              linarith
            linarith
          have hk_threshold : (d : ℝ) * threshold < k := by
            nlinarith [hk_lower]
          nlinarith
        · have hrk : r ≤ k := by omega
          have hbound : ∀ i < r, (i : ℝ) / d ≤ threshold := by
            intro i hi
            have hi_floor : i ≤ k - 1 := by omega
            apply (div_le_iff₀ hd_real).2
            exact (by exact_mod_cast hi_floor : (i : ℝ) ≤ (k - 1 : ℕ)).trans
              hk_upper
          rw [sum_range_max_sub_div_eq r d threshold hbound]
          have hsum := two_mul_sum_range_cast r
          have hsum_bound :
              (∑ i ∈ Finset.range r, (i : ℝ)) / d ≤
                (r : ℝ) * threshold / 2 := by
            apply (div_le_iff₀ hd_real).2
            have hrk_pred : r - 1 ≤ k - 1 := Nat.sub_le_sub_right hrk 1
            have hr_threshold : ((r - 1 : ℕ) : ℝ) ≤ threshold * d :=
              (by exact_mod_cast hrk_pred : ((r - 1 : ℕ) : ℝ) ≤ (k - 1 : ℕ)).trans
                hk_upper
            nlinarith
          nlinarith [mul_nonneg hthreshold.le (sub_nonneg.mpr hone'.le)]
  · have hnonpos : threshold ≤ 0 := le_of_not_gt hthreshold
    have hmin_nonpos : min threshold (threshold ^ 2) ≤ 0 :=
      (min_le_left _ _).trans hnonpos
    have hleft_nonpos : (r : ℝ) / 4 * min threshold (threshold ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hmin_nonpos
    exact hleft_nonpos.trans (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)

end Submission.Roth

namespace Submission.Roth

open MvPolynomial

private theorem StableDysonData.degree_antitone
    {n : ℕ} {height : ℝ}
    (data : StableDysonData (n + 1) height) (i j : Fin (n + 1))
    (hij : i.val ≤ j.val) : data.degree j ≤ data.degree i := by
  have degree_add_le : ∀ offset (h : i.val + offset < n + 1),
      data.degree ⟨i.val + offset, h⟩ ≤ data.degree i := by
    intro offset h
    induction offset with
    | zero =>
        have hfin : (⟨i.val + 0, h⟩ : Fin (n + 1)) = i := by
          apply Fin.ext
          simp
        rw [hfin]
    | succ offset inductionHypothesis =>
        have hprevious : i.val + offset < n + 1 := by omega
        have hratio := data.degree_ratio
          ⟨i.val + offset, hprevious⟩ (by omega)
        have hadjacent :
            data.degree ⟨i.val + offset + 1, by omega⟩ ≤
              data.degree ⟨i.val + offset, hprevious⟩ := by
          have hdegree_pos :
              0 < (data.degree ⟨i.val + offset, hprevious⟩ : ℝ) := by
            exact_mod_cast data.degree_pos ⟨i.val + offset, hprevious⟩
          have hreal :
              (data.degree ⟨i.val + offset + 1, by omega⟩ : ℝ) <
                data.degree ⟨i.val + offset, hprevious⟩ := by
            calc
              (data.degree ⟨i.val + offset + 1, by omega⟩ : ℝ) ≤
                  data.sigma * data.degree ⟨i.val + offset, hprevious⟩ := by
                simpa only using hratio
              _ < 1 * data.degree ⟨i.val + offset, hprevious⟩ :=
                mul_lt_mul_of_pos_right data.sigma_lt_one hdegree_pos
              _ = data.degree ⟨i.val + offset, hprevious⟩ := one_mul _
          exact_mod_cast hreal.le
        exact hadjacent.trans (inductionHypothesis hprevious)
  have hsum : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
  have hbound := degree_add_le (j.val - i.val) (by omega)
  have hfin : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (n + 1)) = j := by
    apply Fin.ext
    exact hsum
  rw [hfin] at hbound
  exact hbound

private theorem quarter_mul_min_le_fin_sum_max_sub_div
    (r d : ℕ) (threshold : ℝ) (hr : 0 < r) (hd : 0 < d)
    (hrd : r ≤ d + 1) :
    (r : ℝ) / 4 * min threshold (threshold ^ 2) ≤
      ∑ i : Fin r, max 0 (threshold - (i.val : ℝ) / d) := by
  calc
    (r : ℝ) / 4 * min threshold (threshold ^ 2) ≤
        ∑ i ∈ Finset.range r, max 0 (threshold - (i : ℝ) / d) :=
      quarter_mul_min_le_sum_range_max_sub_div r d threshold hr hd hrd
    _ = ∑ i : Fin r, max 0 (threshold - (i.val : ℝ) / d) := by
      symm
      exact Fin.sum_univ_eq_sum_range
        (fun i => max 0 (threshold - (i : ℝ) / d)) r

private theorem lastCoefficientRank_le_degree_add_one
    {n : ℕ} {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data) :
    lastCoefficientRank polynomial.polynomial ≤ data.degree (Fin.last n) + 1 := by
  calc
    lastCoefficientRank polynomial.polynomial ≤
        (lastVariableEquiv ℤ n polynomial.polynomial).natDegree + 1 :=
      lastCoefficientRank_le polynomial.polynomial
    _ = degreeOf (Fin.last n) polynomial.polynomial + 1 := by
      rw [natDegree_lastVariableEquiv]
    _ ≤ data.degree (Fin.last n) + 1 :=
      Nat.add_le_add_right (polynomial.degree_le (Fin.last n)) 1

theorem quarter_mul_min_le_last_order_sum
    {n : ℕ} {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data)
    (orders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin 1))
    (horders : ∀ i, ∑ v, orders i v ≤ i.val) (threshold : ℝ) :
    (lastCoefficientRank polynomial.polynomial : ℝ) / 4 *
        min threshold (threshold ^ 2) ≤
      ∑ i, max 0 (threshold -
        weightedOrder (fun _ => data.degree (Fin.last n)) (orders i)) := by
  let rank := lastCoefficientRank polynomial.polynomial
  let lastDegree := data.degree (Fin.last n)
  have hrank : 0 < rank := lastCoefficientRank_pos polynomial.polynomial_ne
  have hlastDegree : 0 < lastDegree := data.degree_pos (Fin.last n)
  have hrankDegree : rank ≤ lastDegree + 1 :=
    lastCoefficientRank_le_degree_add_one polynomial
  have harithmetic := quarter_mul_min_le_fin_sum_max_sub_div
    rank lastDegree threshold hrank hlastDegree hrankDegree
  change (rank : ℝ) / 4 * min threshold (threshold ^ 2) ≤
    ∑ i : Fin rank, max 0 (threshold -
      weightedOrder (fun _ => lastDegree) (orders i))
  apply harithmetic.trans
  apply Finset.sum_le_sum
  intro i _
  apply max_le_max_left
  apply sub_le_sub_left
  rw [weightedOrder_fin_one]
  apply (div_le_div_iff_of_pos_right (by exact_mod_cast hlastDegree)).2
  have horder := horders i
  simpa using horder

end Submission.Roth

namespace Submission.Roth

open MvPolynomial

private theorem StableHasseChildren.front_order_le_sigma
    {n : ℕ} [NeZero n] {height : ℝ}
    {data : StableDysonData (n + 1) height}
    {polynomial : StableDysonPolynomial data} (hn : 0 < n)
    (children : StableHasseChildren polynomial hn)
    (i : Fin (lastCoefficientRank polynomial.polynomial)) :
    weightedOrder (fun v => data.degree v.castSucc) (children.frontOrders i) ≤
      data.sigma := by
  let previous : Fin (n + 1) := ⟨n - 1, by omega⟩
  have hprevious_pos : 0 < (data.degree previous : ℝ) := by
    exact_mod_cast data.degree_pos previous
  have hnext : previous.val + 1 < n + 1 := by
    dsimp only [previous]
    omega
  have hnext_eq : (⟨previous.val + 1, hnext⟩ : Fin (n + 1)) = Fin.last n := by
    apply Fin.ext
    dsimp only [previous]
    simp
    omega
  have hratio := data.degree_ratio previous hnext
  rw [hnext_eq] at hratio
  have hdegree : ∀ v : Fin n, data.degree previous ≤ data.degree v.castSucc := by
    intro v
    apply data.degree_antitone v.castSucc previous
    dsimp only [previous]
    change v.val ≤ n - 1
    have hv := v.isLt
    omega
  rw [weightedOrder_eq_sum_univ]
  calc
    (∑ v, ((children.frontOrders i v : ℕ) : ℝ) / data.degree v.castSucc) ≤
        ∑ v, ((children.frontOrders i v : ℕ) : ℝ) / data.degree previous := by
      apply Finset.sum_le_sum
      intro v _
      exact div_le_div_of_nonneg_left (by positivity) hprevious_pos
        (by exact_mod_cast hdegree v)
    _ = ((∑ v, children.frontOrders i v : ℕ) : ℝ) / data.degree previous := by
      rw [← Finset.sum_div]
      push_cast
      rfl
    _ ≤ (i.val : ℝ) / data.degree previous := by
      apply (div_le_div_iff_of_pos_right hprevious_pos).2
      exact_mod_cast children.frontOrders_le i
    _ ≤ (data.degree (Fin.last n) : ℝ) / data.degree previous := by
      apply (div_le_div_iff_of_pos_right hprevious_pos).2
      have hi_rank : i.val + 1 ≤ lastCoefficientRank polynomial.polynomial := i.isLt
      have hrank_degree := lastCoefficientRank_le_degree_add_one polynomial
      exact_mod_cast (show i.val ≤ data.degree (Fin.last n) by omega)
    _ ≤ data.sigma := by
      apply (div_le_iff₀ hprevious_pos).2
      simpa only [mul_comm] using hratio

theorem StableHasseChildren.front_order_sum_le
    {n : ℕ} [NeZero n] {height : ℝ}
    {data : StableDysonData (n + 1) height}
    {polynomial : StableDysonPolynomial data} (hn : 0 < n)
    (children : StableHasseChildren polynomial hn) :
    (∑ i, weightedOrder (fun v => data.degree v.castSucc)
      (children.frontOrders i)) ≤
      lastCoefficientRank polynomial.polynomial * data.sigma := by
  calc
    (∑ i, weightedOrder (fun v => data.degree v.castSucc)
      (children.frontOrders i)) ≤ ∑ _i, data.sigma := by
        exact Finset.sum_le_sum fun i _ => children.front_order_le_sigma hn i
    _ = lastCoefficientRank polynomial.polynomial * data.sigma := by
      simp

end Submission.Roth

namespace Submission.Roth

open MvPolynomial

private lemma max_zero_sub_le_max_zero_sub_sub (a b : ℝ) (hb : 0 ≤ b) :
    max 0 a - b ≤ max 0 (a - b) := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_right ha]
    exact le_max_right _ _
  · have hab : a - b ≤ 0 := by linarith
    rw [max_eq_left (le_of_not_ge ha), max_eq_left hab]
    linarith

set_option maxHeartbeats 3000000 in
theorem originalMixedHasseDeterminant_hasIndexAtLeast_sharp
    {n : ℕ} (degree : Fin (n + 1) → ℕ)
    (point : Fin (n + 1) → ℚ) (threshold : ℝ)
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (frontOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin 1))
    (hindex : HasIndexAtLeast degree point threshold
      (map (Int.castRingHom ℚ) polynomial)) :
    HasIndexAtLeast degree point
      ((∑ i, max 0 (threshold -
          weightedOrder (fun _ => degree (Fin.last n)) (lastOrders i))) -
        ∑ i, weightedOrder (fun v => degree v.castSucc) (frontOrders i))
      (map (Int.castRingHom ℚ)
        (Matrix.det
          (integralOriginalMixedHasseMatrix polynomial frontOrders lastOrders))) := by
  classical
  rw [RingHom.map_det (map (Int.castRingHom ℚ))
    (integralOriginalMixedHasseMatrix polynomial frontOrders lastOrders)]
  change HasIndexAtLeast degree point _
    (Matrix.det (Matrix.of fun row column => map (Int.castRingHom ℚ)
      (hasseDerivative
        (originalCombinedHasseOrder (frontOrders row) (lastOrders column))
        polynomial)))
  simp_rw [map_hasseDerivative]
  rw [Matrix.det_apply']
  apply HasIndexAtLeast.finset_sum
  intro permutation _
  have hproduct : HasIndexAtLeast degree point
      (∑ i, (max 0 (threshold -
          weightedOrder (fun _ => degree (Fin.last n)) (lastOrders i)) -
        weightedOrder (fun v => degree v.castSucc)
          (frontOrders (permutation i))))
      (∏ i, hasseDerivative
        (originalCombinedHasseOrder
          (frontOrders (permutation i)) (lastOrders i))
        (map (Int.castRingHom ℚ) polynomial)) := by
    apply HasIndexAtLeast.finset_prod
    intro i _
    have hderivative := hindex.hasseDerivative_truncated
      (originalCombinedHasseOrder
        (frontOrders (permutation i)) (lastOrders i))
    apply hderivative.mono
    rw [weightedOrder_originalCombinedHasseOrder]
    have hmax := max_zero_sub_le_max_zero_sub_sub
      (threshold - weightedOrder (fun _ => degree (Fin.last n)) (lastOrders i))
      (weightedOrder (fun v => degree v.castSucc)
        (frontOrders (permutation i)))
      (weightedOrder_nonneg _ (frontOrders (permutation i)))
    calc
      max 0 (threshold - weightedOrder (fun _ => degree (Fin.last n))
          (lastOrders i)) - weightedOrder (fun v => degree v.castSucc)
          (frontOrders (permutation i)) ≤
        max 0 ((threshold - weightedOrder (fun _ => degree (Fin.last n))
          (lastOrders i)) - weightedOrder (fun v => degree v.castSucc)
          (frontOrders (permutation i))) := hmax
      _ = max 0 (threshold -
          (weightedOrder (fun v => degree v.castSucc)
            (frontOrders (permutation i)) +
          weightedOrder (fun _ => degree (Fin.last n)) (lastOrders i))) := by
        rw [show threshold - weightedOrder (fun _ => degree (Fin.last n))
          (lastOrders i) - weightedOrder (fun v => degree v.castSucc)
          (frontOrders (permutation i)) = threshold -
          (weightedOrder (fun v => degree v.castSucc)
            (frontOrders (permutation i)) +
          weightedOrder (fun _ => degree (Fin.last n)) (lastOrders i)) by ring]
  have hterm := (hasIndexAtLeast_C_zero degree point
    ((Equiv.Perm.sign permutation : ℤ) : ℚ)).mul hproduct
  convert hterm using 1
  · rw [Finset.sum_sub_distrib]
    have hsum :
        (∑ i, weightedOrder (fun v => degree v.castSucc)
          (frontOrders (permutation i))) =
        ∑ i, weightedOrder (fun v => degree v.castSucc) (frontOrders i) :=
      Equiv.sum_comp permutation
        (fun i => weightedOrder (fun v => degree v.castSucc) (frontOrders i))
    rw [hsum]
    simp
  · simp

theorem mixedHasseDeterminant_hasIndexAtLeast_sharp
    {n : ℕ} (degree : Fin (n + 1) → ℕ)
    (point : Fin (n + 1) → ℚ) (threshold : ℝ)
    (polynomial : MvPolynomial (Fin (n + 1)) ℤ)
    (frontOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin n))
    (lastOrders : Fin (lastCoefficientRank polynomial) → MultiIndex (Fin 1))
    (hindex : HasIndexAtLeast degree point threshold
      (map (Int.castRingHom ℚ) polynomial)) :
    HasIndexAtLeast
      (Sum.elim (fun i => degree i.castSucc) (fun _ => degree (Fin.last n)))
      (Sum.elim (fun i => point i.castSucc) (fun _ => point (Fin.last n)))
      ((∑ i, max 0 (threshold -
          weightedOrder (fun _ => degree (Fin.last n)) (lastOrders i))) -
        ∑ i, weightedOrder (fun v => degree v.castSucc) (frontOrders i))
      (map (Int.castRingHom ℚ)
        (integralMixedHasseDeterminant polynomial frontOrders lastOrders)) := by
  have horiginal := originalMixedHasseDeterminant_hasIndexAtLeast_sharp
    degree point threshold polynomial frontOrders lastOrders hindex
  let blockDegree : Fin n ⊕ Fin 1 → ℕ :=
    Sum.elim (fun i => degree i.castSucc) (fun _ => degree (Fin.last n))
  let blockPoint : Fin n ⊕ Fin 1 → ℚ :=
    Sum.elim (fun i => point i.castSucc) (fun _ => point (Fin.last n))
  have hdegreeEq : (fun v => blockDegree (finSumFinEquiv.symm v)) = degree := by
    funext v
    refine Fin.lastCases ?_ (fun i => ?_) v
    · simp [blockDegree, finSumFinEquiv_symm_last]
    · simp [blockDegree, finSumFinEquiv_symm_apply_castSucc]
  have hpointEq : (fun v => blockPoint (finSumFinEquiv.symm v)) = point := by
    funext v
    refine Fin.lastCases ?_ (fun i => ?_) v
    · simp [blockPoint, finSumFinEquiv_symm_last]
    · simp [blockPoint, finSumFinEquiv_symm_apply_castSucc]
  have hsource : HasIndexAtLeast
      (fun v => blockDegree (finSumFinEquiv.symm v))
      (fun v => blockPoint (finSumFinEquiv.symm v))
      ((∑ i, max 0 (threshold -
          weightedOrder (fun _ => degree (Fin.last n)) (lastOrders i))) -
        ∑ i, weightedOrder (fun v => degree v.castSucc) (frontOrders i))
      (map (Int.castRingHom ℚ)
        (Matrix.det
          (integralOriginalMixedHasseMatrix polynomial frontOrders lastOrders))) := by
    rw [hdegreeEq, hpointEq]
    exact horiginal
  have hrenamed := hsource.renameEquiv finSumFinEquiv.symm blockDegree blockPoint
  simpa only [blockDegree, blockPoint, ← MvPolynomial.map_rename,
    ← integralMixedHasseDeterminant_eq_rename_original] using hrenamed

end Submission.Roth


namespace Submission.Roth

open MvPolynomial

private theorem StableHasseChildren.determinant_weightedIndex_lt
    {n : ℕ} [NeZero n] {height : ℝ}
    {data : StableDysonData (n + 1) height}
    {polynomial : StableDysonPolynomial data} (hn : 0 < n)
    (children : StableHasseChildren polynomial hn)
    (hfront : weightedIndex
      (fun v => lastCoefficientRank polynomial.polynomial * data.degree v.castSucc)
      (fun v => data.point v.castSucc)
      (map (Int.castRingHom ℚ) (integralHasseWronskian children.frontOrders
        (tensorFront polynomial.polynomial))) <
      2 * n * (data.eta ^ 2))
    (hlast : weightedIndex
      (fun _ : Fin 1 => lastCoefficientRank polynomial.polynomial *
        data.degree (Fin.last n))
      (fun _ => data.point (Fin.last n))
      (map (Int.castRingHom ℚ) (integralHasseWronskian children.lastOrders
        (fun j => oneVariableMvPolynomial (tensorLast polynomial.polynomial j)))) <
      data.sigma) :
    weightedIndex
      (Sum.elim (fun i => data.degree i.castSucc)
        (fun _ => data.degree (Fin.last n)))
      (Sum.elim (fun i => data.point i.castSucc)
        (fun _ => data.point (Fin.last n)))
      (map (Int.castRingHom ℚ)
        (integralMixedHasseDeterminant polynomial.polynomial
          children.frontOrders children.lastOrders)) <
      lastCoefficientRank polynomial.polynomial *
        (2 * n * (data.eta ^ 2) + data.sigma) := by
  let rank := lastCoefficientRank polynomial.polynomial
  let front := map (Int.castRingHom ℚ)
    (integralHasseWronskian children.frontOrders
      (tensorFront polynomial.polynomial))
  let last := map (Int.castRingHom ℚ)
    (integralHasseWronskian children.lastOrders
      (fun j => oneVariableMvPolynomial (tensorLast polynomial.polynomial j)))
  have hrank : 0 < rank := lastCoefficientRank_pos polynomial.polynomial_ne
  have hfrontNe : front ≠ 0 :=
    map_ne_zero_of_injective (Int.castRingHom ℚ) Int.cast_injective children.front_ne
  have hlastNe : last ≠ 0 :=
    map_ne_zero_of_injective (Int.castRingHom ℚ) Int.cast_injective children.last_ne
  have hfrontScale := weightedIndex_mul_degree rank
    (fun v => data.degree v.castSucc) (fun v => data.point v.castSucc)
    front hfrontNe hrank (fun v => data.degree_pos v.castSucc)
  have hlastScale := weightedIndex_mul_degree rank
    (fun _ : Fin 1 => data.degree (Fin.last n))
    (fun _ => data.point (Fin.last n)) last hlastNe hrank
    (fun _ => data.degree_pos (Fin.last n))
  have hproduct := weightedIndex_disjoint_mul
    (fun i => data.degree i.castSucc) (fun _ => data.degree (Fin.last n))
    (fun i => data.point i.castSucc) (fun _ => data.point (Fin.last n))
    front last hfrontNe hlastNe
  have hfrontUnscaled : weightedIndex (fun v => data.degree v.castSucc)
      (fun v => data.point v.castSucc) front < rank * (2 * n * data.eta ^ 2) := by
    rw [← hfrontScale]
    exact mul_lt_mul_of_pos_left hfront (by exact_mod_cast hrank)
  have hlastUnscaled : weightedIndex (fun _ : Fin 1 => data.degree (Fin.last n))
      (fun _ => data.point (Fin.last n)) last < rank * data.sigma := by
    rw [← hlastScale]
    exact mul_lt_mul_of_pos_left hlast (by exact_mod_cast hrank)
  rw [integralMixedHasseDeterminant_eq_mul, map_mul, map_rename, map_rename]
  rw [hproduct]
  linarith

private theorem half_mul_le_sum_range_max_sub_div_of_one_le
    (r d : ℕ) (threshold : ℝ) (hr : 0 < r) (hd : 0 < d)
    (hrd : r ≤ d + 1) (hone : 1 ≤ threshold) :
    (r : ℝ) / 2 * threshold ≤
      ∑ i ∈ Finset.range r, max 0 (threshold - (i : ℝ) / d) := by
  have hd_real : (0 : ℝ) < d := by exact_mod_cast hd
  have hr_pred : r - 1 ≤ d := by omega
  have hbound : ∀ i < r, (i : ℝ) / d ≤ threshold := by
    intro i hi
    have hi_d : i ≤ d := (show i ≤ r - 1 by omega).trans hr_pred
    exact ((div_le_one hd_real).2 (by exact_mod_cast hi_d)).trans hone
  have hsum_eq :
      (∑ i ∈ Finset.range r, max 0 (threshold - (i : ℝ) / d)) =
        (r : ℝ) * threshold -
          (∑ i ∈ Finset.range r, (i : ℝ)) / d := by
    calc
      (∑ i ∈ Finset.range r, max 0 (threshold - (i : ℝ) / d)) =
          ∑ i ∈ Finset.range r, (threshold - (i : ℝ) / d) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [max_eq_right]
        exact sub_nonneg.mpr (hbound i (Finset.mem_range.mp hi))
      _ = (r : ℝ) * threshold -
          (∑ i ∈ Finset.range r, (i : ℝ)) / d := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_div]
        simp [mul_comm]
  rw [hsum_eq]
  have hsumNat := Finset.sum_range_id_mul_two r
  have hsum := congrArg (fun value : ℕ => (value : ℝ)) hsumNat
  push_cast at hsum
  have hsum_bound :
      (∑ i ∈ Finset.range r, (i : ℝ)) / d ≤ (r : ℝ) / 2 := by
    apply (div_le_iff₀ hd_real).2
    have hr_pred_real : ((r - 1 : ℕ) : ℝ) ≤ d := by
      exact_mod_cast hr_pred
    nlinarith
  nlinarith

private theorem half_mul_le_last_order_sum_of_one_le
    {n : ℕ} {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data)
    (orders : Fin (lastCoefficientRank polynomial.polynomial) → MultiIndex (Fin 1))
    (horders : ∀ i, ∑ v, orders i v ≤ i.val) (threshold : ℝ)
    (hone : 1 ≤ threshold) :
    (lastCoefficientRank polynomial.polynomial : ℝ) / 2 * threshold ≤
      ∑ i, max 0 (threshold -
        weightedOrder (fun _ => data.degree (Fin.last n)) (orders i)) := by
  let rank := lastCoefficientRank polynomial.polynomial
  let lastDegree := data.degree (Fin.last n)
  have hrank : 0 < rank := lastCoefficientRank_pos polynomial.polynomial_ne
  have hlastDegree : 0 < lastDegree := data.degree_pos (Fin.last n)
  have hrankDegree : rank ≤ lastDegree + 1 := by
    calc
      rank ≤ (lastVariableEquiv ℤ n polynomial.polynomial).natDegree + 1 :=
        lastCoefficientRank_le polynomial.polynomial
      _ = degreeOf (Fin.last n) polynomial.polynomial + 1 := by
        rw [natDegree_lastVariableEquiv]
      _ ≤ lastDegree + 1 :=
        Nat.add_le_add_right (polynomial.degree_le (Fin.last n)) 1
  have harithmetic := half_mul_le_sum_range_max_sub_div_of_one_le
    rank lastDegree threshold hrank hlastDegree hrankDegree hone
  have harithmeticFin : (rank : ℝ) / 2 * threshold ≤
      ∑ i : Fin rank, max 0 (threshold - (i.val : ℝ) / lastDegree) := by
    calc
      (rank : ℝ) / 2 * threshold ≤
          ∑ i ∈ Finset.range rank,
            max 0 (threshold - (i : ℝ) / lastDegree) := harithmetic
      _ = ∑ i : Fin rank,
          max 0 (threshold - (i.val : ℝ) / lastDegree) := by
        symm
        exact Fin.sum_univ_eq_sum_range
          (fun i => max 0 (threshold - (i : ℝ) / lastDegree)) rank
  change (rank : ℝ) / 2 * threshold ≤
    ∑ i : Fin rank, max 0 (threshold -
      weightedOrder (fun _ => lastDegree) (orders i))
  apply harithmeticFin.trans
  apply Finset.sum_le_sum
  intro i _
  apply max_le_max_left
  apply sub_le_sub_left
  rw [weightedOrder_fin_one]
  apply (div_le_div_iff_of_pos_right (by exact_mod_cast hlastDegree)).2
  simpa using horders i

private theorem StableDysonData.sigma_le_eta_sq
    {n : ℕ} {height : ℝ} (data : StableDysonData (n + 1) height)
    (hn : 0 < n) : data.sigma ≤ data.eta ^ 2 := by
  rw [data.sigma_eq]
  have heta_le_one : data.eta ≤ 1 :=
    data.eta_lt_half.le.trans (by norm_num)
  have hexponent : 2 ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) hn
  simpa using pow_le_pow_of_le_one data.eta_pos.le heta_le_one hexponent

theorem StableDysonPolynomial.not_hasIndexAtLeast_two_mul_arity_eta
    {n : ℕ} {height : ℝ} {data : StableDysonData (n + 1) height}
    (polynomial : StableDysonPolynomial data) :
    ¬HasIndexAtLeast data.degree data.point
      (2 * (n + 1) * data.eta)
      (map (Int.castRingHom ℚ) polynomial.polynomial) := by
  induction n using Nat.strong_induction_on generalizing height with
  | h n inductionHypothesis =>
      cases n with
      | zero =>
          intro hindex
          have hmapNe := map_ne_zero_of_injective
            (Int.castRingHom ℚ) Int.cast_injective polynomial.polynomial_ne
          have hlower := (hasIndexAtLeast_iff_le_weightedIndex
            data.degree data.point _
            (map (Int.castRingHom ℚ) polynomial.polynomial) hmapNe).1 hindex
          have hupper := polynomial.weightedIndex_lt_eta_of_arity_one
          norm_num at hlower
          linarith [data.eta_pos]
      | succ k =>
          let frontArity := k + 1
          have hfrontArity : 0 < frontArity := by omega
          let children := polynomial.stableHasseChildren hfrontArity
          let frontPolynomial := polynomial.frontStableDysonPolynomialOfBound
            hfrontArity children.frontOrders children.front_ne children.frontBound
          let lastPolynomial := polynomial.lastStableDysonPolynomialOfBound
            hfrontArity children.lastOrders children.last_ne children.lastBound
          have hfrontNot := inductionHypothesis k (by omega) frontPolynomial
          have hfrontMapNe := map_ne_zero_of_injective
            (Int.castRingHom ℚ) Int.cast_injective frontPolynomial.polynomial_ne
          have hfrontRaw := (not_hasIndexAtLeast_iff_weightedIndex_lt
            _ _ _ _ hfrontMapNe).1 hfrontNot
          have hfront : weightedIndex
              (fun v => lastCoefficientRank polynomial.polynomial *
                data.degree v.castSucc)
              (fun v => data.point v.castSucc)
              (map (Int.castRingHom ℚ)
                (integralHasseWronskian children.frontOrders
                  (tensorFront polynomial.polynomial))) <
              2 * frontArity * data.eta ^ 2 := by
            simpa [frontPolynomial,
              StableDysonPolynomial.frontStableDysonPolynomialOfBound,
              StableDysonPolynomial.frontStableDysonDataOfBound,
              frontArity] using hfrontRaw
          have hlastRaw := lastPolynomial.weightedIndex_lt_eta_of_arity_one
          have hlast : weightedIndex
              (fun _ : Fin 1 => lastCoefficientRank polynomial.polynomial *
                data.degree (Fin.last frontArity))
              (fun _ => data.point (Fin.last frontArity))
              (map (Int.castRingHom ℚ)
                (integralHasseWronskian children.lastOrders
                  (fun j => oneVariableMvPolynomial
                    (tensorLast polynomial.polynomial j)))) < data.sigma := by
            simpa [lastPolynomial,
              StableDysonPolynomial.lastStableDysonPolynomialOfBound,
              StableDysonPolynomial.lastStableDysonDataOfBound,
              frontArity] using hlastRaw
          have hdetUpper := children.determinant_weightedIndex_lt
            hfrontArity hfront hlast
          let threshold : ℝ := 2 * (frontArity + 1) * data.eta
          intro hindex
          have hdetIndex := mixedHasseDeterminant_hasIndexAtLeast_sharp
            data.degree data.point threshold polynomial.polynomial
            children.frontOrders children.lastOrders (by
              simpa [threshold, frontArity] using hindex)
          have hdetIntNe : integralMixedHasseDeterminant polynomial.polynomial
              children.frontOrders children.lastOrders ≠ 0 := by
            rw [integralMixedHasseDeterminant_eq_mul]
            exact mul_ne_zero
              ((rename_injective Sum.inl Sum.inl_injective).ne children.front_ne)
              ((rename_injective Sum.inr Sum.inr_injective).ne children.last_ne)
          have hdetMapNe := map_ne_zero_of_injective
            (Int.castRingHom ℚ) Int.cast_injective hdetIntNe
          have hdetLower := (hasIndexAtLeast_iff_le_weightedIndex _ _ _ _
            hdetMapNe).1 hdetIndex
          let rank : ℕ := lastCoefficientRank polynomial.polynomial
          have hrank : (0 : ℝ) < rank := by
            exact_mod_cast lastCoefficientRank_pos polynomial.polynomial_ne
          have hfrontLoss := children.front_order_sum_le hfrontArity
          have hsigma : data.sigma ≤ data.eta ^ 2 :=
            data.sigma_le_eta_sq hfrontArity
          by_cases hsmall : threshold < 1
          · have hthreshold_pos : 0 < threshold := by
              dsimp only [threshold]
              exact mul_pos (mul_pos (by norm_num)
                (by exact_mod_cast Nat.succ_pos frontArity)) data.eta_pos
            have hmin : min threshold (threshold ^ 2) = threshold ^ 2 := by
              rw [min_eq_right]
              nlinarith [mul_nonneg hthreshold_pos.le (sub_nonneg.mpr hsmall.le)]
            have hlastLoss := quarter_mul_min_le_last_order_sum
              polynomial children.lastOrders children.lastOrders_le threshold
            have hscaled : (rank : ℝ) *
                (threshold ^ 2 / 4 - data.sigma) <
                (rank : ℝ) *
                  (2 * frontArity * data.eta ^ 2 + data.sigma) := by
              have hlowerCombined : (rank : ℝ) / 4 * threshold ^ 2 -
                  rank * data.sigma ≤
                  (∑ i, max 0 (threshold -
                    weightedOrder (fun _ => data.degree (Fin.last frontArity))
                      (children.lastOrders i))) -
                  ∑ i, weightedOrder (fun v => data.degree v.castSucc)
                    (children.frontOrders i) := by
                rw [hmin] at hlastLoss
                linarith
              have hstrict := hlowerCombined.trans_lt (hdetLower.trans_lt hdetUpper)
              calc
                (rank : ℝ) * (threshold ^ 2 / 4 - data.sigma) =
                    (rank : ℝ) / 4 * threshold ^ 2 - rank * data.sigma := by ring
                _ < (rank : ℝ) *
                    (2 * frontArity * data.eta ^ 2 + data.sigma) := hstrict
            have hmain := lt_of_mul_lt_mul_left hscaled hrank.le
            have hfrontArityReal : (0 : ℝ) < frontArity := by exact_mod_cast hfrontArity
            have hmTwo : (2 : ℝ) ≤ frontArity + 1 := by
              exact_mod_cast (show 2 ≤ frontArity + 1 by omega)
            dsimp only [threshold] at hmain
            nlinarith [sq_pos_of_pos data.eta_pos]
          · have hone : 1 ≤ threshold := le_of_not_gt hsmall
            have hlastLoss := half_mul_le_last_order_sum_of_one_le
              polynomial children.lastOrders children.lastOrders_le threshold hone
            have hscaled : (rank : ℝ) *
                (threshold / 2 - data.sigma) <
                (rank : ℝ) *
                  (2 * frontArity * data.eta ^ 2 + data.sigma) := by
              have hlowerCombined : (rank : ℝ) / 2 * threshold -
                  rank * data.sigma ≤
                  (∑ i, max 0 (threshold -
                    weightedOrder (fun _ => data.degree (Fin.last frontArity))
                      (children.lastOrders i))) -
                  ∑ i, weightedOrder (fun v => data.degree v.castSucc)
                    (children.frontOrders i) := by
                linarith
              have hstrict := hlowerCombined.trans_lt (hdetLower.trans_lt hdetUpper)
              calc
                (rank : ℝ) * (threshold / 2 - data.sigma) =
                    (rank : ℝ) / 2 * threshold - rank * data.sigma := by ring
                _ < (rank : ℝ) *
                    (2 * frontArity * data.eta ^ 2 + data.sigma) := hstrict
            have hmain := lt_of_mul_lt_mul_left hscaled hrank.le
            have hfrontArityReal : (0 : ℝ) < frontArity := by exact_mod_cast hfrontArity
            dsimp only [threshold] at hmain
            have hmPos : (0 : ℝ) < frontArity + 1 := by linarith
            have hcompare : ((frontArity : ℝ) + 1) * data.eta <
                ((frontArity : ℝ) + 1) * (2 * data.eta ^ 2) := by
              nlinarith
            have hetaCompare : data.eta < 2 * data.eta ^ 2 :=
              lt_of_mul_lt_mul_left hcompare hmPos.le
            have hproduct : 0 < data.eta * (1 - 2 * data.eta) :=
              mul_pos data.eta_pos (by linarith [data.eta_lt_half])
            nlinarith [hetaCompare, hproduct]

theorem StableDysonPolynomial.not_hasIndexAtLeast_two_mul_arity_eta_any
    {arity : ℕ} [NeZero arity] {height : ℝ}
    {data : StableDysonData arity height}
    (polynomial : StableDysonPolynomial data) :
    ¬HasIndexAtLeast data.degree data.point
      (2 * arity * data.eta)
      (map (Int.castRingHom ℚ) polynomial.polynomial) := by
  cases arity with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      simpa only [Nat.cast_add, Nat.cast_one] using
        polynomial.not_hasIndexAtLeast_two_mul_arity_eta

end Submission.Roth
