import Mathlib

open Polynomial Filter Topology Real Set Nat List

namespace Putnam2016B6

noncomputable def coeffTerm (m n : ℕ) : ℝ :=
  if 2 ^ n ∣ m then
    ((-1 : ℝ) ^ (((m / 2 ^ n : ℕ) : ℤ) - 1)) / (m / 2 ^ n : ℝ)
  else 0

noncomputable def dyadicCoeff (m : ℕ) : ℝ := ∑' n : ℕ, coeffTerm m n

lemma coeffTerm_zero_left (n : ℕ) : coeffTerm 0 n = 0 := by
  simp [coeffTerm]

lemma coeffTerm_zero_of_lt {m n : ℕ} (hm : m ≠ 0) (h : m < 2 ^ n) :
    coeffTerm m n = 0 := by
  unfold coeffTerm
  split_ifs with hd
  · exact (not_le_of_gt h (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd)).elim
  · rfl

lemma coeffTerm_even_succ (l n : ℕ) :
    coeffTerm (2 * l) (n + 1) = coeffTerm l n := by
  rw [coeffTerm, coeffTerm]
  have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := by
    rw [pow_succ, mul_comm]
  by_cases hd : 2 ^ n ∣ l
  · have hd2 : 2 ^ (n + 1) ∣ 2 * l := by
      rcases hd with ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      rw [hpow]
      ring
    have hdiv_eq : (2 * l) / 2 ^ (n + 1) = l / 2 ^ n := by
      rcases hd with ⟨a, rfl⟩
      rw [hpow]
      simp [mul_left_comm, mul_comm]
    have hden : (2 * (l : ℝ) / (2 : ℝ) ^ (n + 1)) = (l : ℝ) / (2 : ℝ) ^ n := by
      rw [pow_succ]
      field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [hd, hd2, if_pos]
    simp [hdiv_eq, hden]
  · have hd2 : ¬ 2 ^ (n + 1) ∣ 2 * l := by
      intro h
      rw [hpow] at h
      exact hd (Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2) (by simpa [mul_comm, mul_left_comm, mul_assoc] using h))
    simp [hd, hd2]

lemma coeffTerm_even_zero (l : ℕ) :
    coeffTerm (2 * l) 0 = - (1 : ℝ) / (2 * l : ℝ) := by
  have hpow : ((-1 : ℝ) ^ (((2 * l : ℕ) : ℤ) - 1)) = -1 := by
    have hodd : Odd (((2 * l : ℕ) : ℤ) - 1) := by
      use (l : ℤ) - 1
      norm_num [Nat.cast_mul]
      ring
    simpa using hodd.neg_one_zpow
  unfold coeffTerm
  simp only [pow_zero, Nat.div_one]
  have hdiv1 : 1 ∣ 2 * l := by simp
  rw [if_pos hdiv1, hpow]
  norm_num [Nat.cast_mul]

lemma coeffTerm_support_finite (m : ℕ) : Set.Finite {n : ℕ | coeffTerm m n ≠ 0} := by
  by_cases hm : m = 0
  · simp [hm, coeffTerm_zero_left]
  · refine (Finset.finite_toSet (Finset.range (m + 1))).subset ?_
    intro n hn
    simp only [Set.mem_setOf_eq] at hn
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hlt
    have hmn : m < n := by omega
    exact hn (coeffTerm_zero_of_lt hm (hmn.trans n.lt_two_pow_self))

lemma coeff_summable (m : ℕ) : Summable (coeffTerm m) :=
  summable_of_hasFiniteSupport (coeffTerm_support_finite m)

lemma coeff_even (l : ℕ) :
    dyadicCoeff (2 * l) = - (1 : ℝ) / (2 * l : ℝ) + dyadicCoeff l := by
  unfold dyadicCoeff
  rw [← (coeff_summable (2 * l)).sum_add_tsum_nat_add 1]
  simp [coeffTerm_even_zero, coeffTerm_even_succ]

lemma coeffTerm_odd_zero {m : ℕ} (hm : Odd m) : coeffTerm m 0 = (1 : ℝ) / (m : ℝ) := by
  unfold coeffTerm
  have hpow : ((-1 : ℝ) ^ (((m / 2 ^ 0 : ℕ) : ℤ) - 1)) = 1 := by
    have heven : Even (((m / 2 ^ 0 : ℕ) : ℤ) - 1) := by
      rw [pow_zero, Nat.div_one]
      rcases hm with ⟨a, rfl⟩
      use (a : ℤ)
      norm_num [Nat.cast_add, Nat.cast_mul]
      ring
    simpa using (Even.neg_one_zpow (α := ℝ) heven)
  simp only [pow_zero, Nat.div_one]
  have hdiv1 : 1 ∣ m := by simp
  have hpow' : ((-1 : ℝ) ^ (((m : ℕ) : ℤ) - 1)) = 1 := by
    simpa [pow_zero, Nat.div_one] using hpow
  rw [if_pos hdiv1, hpow', one_div]
  simp

lemma coeffTerm_odd_ne_zero {m n : ℕ} (hm : Odd m) (hn : n ≠ 0) :
    coeffTerm m n = 0 := by
  rw [coeffTerm]
  have hndvd : ¬ 2 ^ n ∣ m := by
    intro hd
    have htwo : 2 ∣ 2 ^ n := by
      cases n with
      | zero => exact (hn rfl).elim
      | succ n => exact dvd_pow_self 2 (Nat.succ_ne_zero n)
    exact hm.not_two_dvd_nat (htwo.trans hd)
  simp [hndvd]

lemma coeff_odd {m : ℕ} (hm : Odd m) :
    dyadicCoeff m = (1 : ℝ) / (m : ℝ) := by
  unfold dyadicCoeff
  rw [tsum_eq_single 0]
  · exact coeffTerm_odd_zero hm
  · intro n hn
    exact coeffTerm_odd_ne_zero hm hn

lemma dyadicCoeff_eq_inv {m : ℕ} (hm : m ≠ 0) :
    dyadicCoeff m = (1 : ℝ) / (m : ℝ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      by_cases hodd : Odd m
      · exact coeff_odd hodd
      · have heven : Even m := Nat.not_odd_iff_even.mp hodd
        rcases heven with ⟨l, rfl⟩
        have hl : l ≠ 0 := by
          intro h0
          apply hm
          simp [h0]
        have hlt : l < l + l := by omega
        rw [← Nat.two_mul l]
        rw [coeff_even l, ih l hlt hl]
        field_simp [hl]
        all_goals norm_num [Nat.cast_mul]

noncomputable def rowTerm (n k : ℕ) : ℝ :=
  ((-1 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 1) / (k + 1 : ℝ)) *
    ((1 : ℝ) / (((k + 1) * 2 ^ n + 1 : ℕ) : ℝ))

noncomputable def groupedTerm (n m : ℕ) : ℝ :=
  coeffTerm m n * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))

lemma groupedTerm_image (n k : ℕ) :
    groupedTerm n ((k + 1) * 2 ^ n) = rowTerm n k := by
  unfold groupedTerm rowTerm coeffTerm
  have hdvd : 2 ^ n ∣ (k + 1) * 2 ^ n := dvd_mul_left _ _
  rw [if_pos hdvd]
  have hdiv : ((k + 1) * 2 ^ n) / 2 ^ n = k + 1 := by
    rw [mul_comm]
    exact Nat.mul_div_right (k + 1) (pow_pos (by decide : 0 < 2) n)
  simp [hdiv]

lemma groupedTerm_eq_zero_of_not_mem_range {n m : ℕ}
    (hm : m ∉ Set.range (fun k : ℕ => (k + 1) * 2 ^ n)) :
    groupedTerm n m = 0 := by
  unfold groupedTerm coeffTerm
  by_cases hd : 2 ^ n ∣ m
  · by_cases hq : m / 2 ^ n = 0
    · have hm0 : m = 0 := by
        have hcancel := Nat.div_mul_cancel hd
        rw [hq, zero_mul] at hcancel
        exact hcancel.symm
      simp [hm0]
    · exfalso
      apply hm
      refine ⟨m / 2 ^ n - 1, ?_⟩
      have hqpos : 0 < m / 2 ^ n := Nat.pos_of_ne_zero hq
      have hqeq : m / 2 ^ n - 1 + 1 = m / 2 ^ n := by omega
      calc
        (m / 2 ^ n - 1 + 1) * 2 ^ n = (m / 2 ^ n) * 2 ^ n := by rw [hqeq]
        _ = m := Nat.div_mul_cancel hd
  · simp [hd]

lemma rowTerm_norm (n k : ℕ) :
    ‖rowTerm n k‖ =
      (1 : ℝ) / ((k + 1 : ℕ) : ℝ) *
        ((1 : ℝ) / (((k + 1) * 2 ^ n + 1 : ℕ) : ℝ)) := by
  have hkpos : 0 < (k : ℝ) + 1 := by positivity
  have hdenpos : 0 < (((k + 1) * 2 ^ n + 1 : ℕ) : ℝ) := by positivity
  unfold rowTerm
  rw [norm_mul, norm_div, norm_zpow, norm_neg, norm_one, one_zpow, norm_div, norm_one]
  rw [Real.norm_of_nonneg hkpos.le, Real.norm_of_nonneg hdenpos.le]
  norm_num [Nat.cast_add]

lemma rowTerm_bound (n k : ℕ) :
    ‖rowTerm n k‖ ≤
      (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ n) := by
  rw [rowTerm_norm]
  have hkpos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hpowpos : 0 < ((2 : ℝ) ^ n) := pow_pos (by norm_num) n
  calc
    (1 : ℝ) / ((k + 1 : ℕ) : ℝ) *
        (1 / (((k + 1) * 2 ^ n + 1 : ℕ) : ℝ))
        ≤ 1 / ((k + 1 : ℕ) : ℝ) *
            (1 / (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n)) := by
          gcongr
          norm_num [Nat.cast_mul, Nat.cast_pow]
    _ = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ n) := by
          rw [show (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n by
            simp [one_div, inv_pow]]
          field_simp [ne_of_gt hkpos, ne_of_gt hpowpos]

lemma summable_shifted_inv_sq :
    Summable fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
  simpa [Nat.cast_add, add_comm] using
    ((summable_nat_add_iff (G := ℝ) 1).mpr
      ((Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)))

lemma summable_geometric_half : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma rowTerm_summable (n : ℕ) : Summable fun k : ℕ => rowTerm n k := by
  refine Summable.of_norm_bounded
      (g := fun k : ℕ =>
        ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ n)) ?_ ?_
  · exact summable_shifted_inv_sq.mul_right ((1 / 2 : ℝ) ^ n)
  · intro k
    exact rowTerm_bound n k

lemma rowPair_summable : Summable fun p : ℕ × ℕ => rowTerm p.2 p.1 := by
  refine Summable.of_norm_bounded
      (g := fun p : ℕ × ℕ =>
        ((1 : ℝ) / ((p.1 + 1 : ℕ) : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ p.2)) ?_ ?_
  · have h1 : (0 : ℕ → ℝ) ≤ fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 :=
      fun k => by positivity
    have h2 : (0 : ℕ → ℝ) ≤ fun n : ℕ => (1 / 2 : ℝ) ^ n := fun n => by positivity
    have hs := Summable.mul_of_nonneg summable_shifted_inv_sq summable_geometric_half h1 h2
    exact hs
  · intro p
    exact rowTerm_bound p.2 p.1

lemma rowPair_summable_nk : Summable fun p : ℕ × ℕ => rowTerm p.1 p.2 := by
  simpa [Function.comp_def] using
    rowPair_summable.comp_injective (Equiv.prodComm ℕ ℕ).injective

lemma rowMap_injective (n : ℕ) :
    Function.Injective (fun k : ℕ => (k + 1) * 2 ^ n) := by
  intro a b h
  have h' := Nat.mul_right_cancel (pow_pos (by decide : 0 < 2) n) h
  exact Nat.succ.inj h'

lemma row_reindex_tsum (n : ℕ) :
    (∑' k : ℕ, rowTerm n k) = ∑' m : ℕ, groupedTerm n m := by
  let g : ℕ → ℕ := fun k => (k + 1) * 2 ^ n
  let f : ℕ → ℝ := fun m => groupedTerm n m
  have hg : Function.Injective g := rowMap_injective n
  have hzero : ∀ m ∉ Set.range g, f m = 0 := by
    intro m hm
    exact groupedTerm_eq_zero_of_not_mem_range (n := n) (m := m) hm
  have hcomp : f ∘ g = fun k : ℕ => rowTerm n k := by
    funext k
    exact groupedTerm_image n k
  have hf : Summable f := by
    rw [← hg.summable_iff hzero]
    simpa [hcomp] using rowTerm_summable n
  simpa [f, g, groupedTerm_image] using
    ((hg.hasSum_iff hzero).mpr hf.hasSum).tsum_eq

def dyadicPairMap (p : ℕ × ℕ) : ℕ × ℕ := (p.1, (p.2 + 1) * 2 ^ p.1)

lemma dyadicPairMap_injective : Function.Injective dyadicPairMap := by
  intro p q h
  cases p with
  | mk pn pk =>
  cases q with
  | mk qn qk =>
      have hn : pn = qn := congrArg Prod.fst h
      have hm : (pk + 1) * 2 ^ pn = (qk + 1) * 2 ^ qn := congrArg Prod.snd h
      subst qn
      have hs := Nat.mul_right_cancel (pow_pos (by decide : 0 < 2) pn) hm
      have hk : pk = qk := Nat.succ.inj hs
      subst qk
      rfl

lemma groupedPair_summable : Summable fun p : ℕ × ℕ => groupedTerm p.1 p.2 := by
  let g : ℕ × ℕ → ℕ × ℕ := dyadicPairMap
  let f : ℕ × ℕ → ℝ := fun p => groupedTerm p.1 p.2
  have hg : Function.Injective g := dyadicPairMap_injective
  have hzero : ∀ p ∉ Set.range g, f p = 0 := by
    intro p hp
    apply groupedTerm_eq_zero_of_not_mem_range (n := p.1) (m := p.2)
    intro hm
    rcases hm with ⟨k, hk⟩
    apply hp
    refine ⟨(p.1, k), ?_⟩
    cases p
    simp [g, dyadicPairMap, hk]
  have hcomp : f ∘ g = fun p : ℕ × ℕ => rowTerm p.1 p.2 := by
    funext p
    cases p
    simp [f, g, dyadicPairMap, groupedTerm_image]
  rw [← hg.summable_iff hzero]
  simpa [hcomp] using rowPair_summable_nk

lemma grouped_column_tsum (m : ℕ) :
    (∑' n : ℕ, groupedTerm n m) =
      dyadicCoeff m * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
  simpa [groupedTerm, dyadicCoeff] using
    (tsum_mul_right (f := fun n : ℕ => coeffTerm m n)
      (a := (1 : ℝ) / ((m + 1 : ℕ) : ℝ)))

lemma dyadicCoeff_zero : dyadicCoeff 0 = 0 := by
  unfold dyadicCoeff
  simp [coeffTerm_zero_left]

lemma dyadicTerm_succ (j : ℕ) :
    dyadicCoeff (j + 1) * (((j : ℝ) + 1 + 1)⁻¹) =
      ((j : ℝ) + 2)⁻¹ * ((j : ℝ) + 1)⁻¹ := by
  have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
  rw [dyadicCoeff_eq_inv hne]
  have hcast : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hcast, h1, h2]; norm_num [Nat.cast_succ]; try ring_nf
  all_goals simp

lemma telescoping_sum_inv (N : ℕ) :
    (∑ i ∈ Finset.range N,
      (((i : ℝ) + 1)⁻¹ * (((i : ℝ) + 2)⁻¹))) =
    1 - (((N : ℝ) + 1)⁻¹) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hN1, hN2]
      norm_num [Nat.cast_succ]
      ring

lemma telescoping_hasSum :
    HasSum
      (fun n : ℕ =>
        (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) 1 := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) 1).mpr ?_
  have hz : Tendsto (fun N : ℕ => (((N : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim : Tendsto (fun N : ℕ => 1 - (((N : ℝ) + 1)⁻¹)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hz
  simpa [telescoping_sum_inv, one_div, Nat.cast_add, mul_comm, mul_left_comm, mul_assoc] using hlim

lemma dyadic_series_hasSum :
    HasSum
      (fun m : ℕ =>
        dyadicCoeff m * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) 1 := by
  let f : ℕ → ℝ := fun m =>
    dyadicCoeff m * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
  have hshift : HasSum (fun j : ℕ => f (j + 1)) 1 := by
    simpa [f, dyadicTerm_succ] using telescoping_hasSum
  have hfull := (hasSum_nat_add_iff (f := f) 1).mp hshift
  have hf0 : f 0 = 0 := by simp [f, dyadicCoeff_zero]
  simpa [f, hf0, dyadicCoeff_zero] using hfull

lemma dyadic_series_tsum :
    (∑' m : ℕ, dyadicCoeff m * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) = 1 :=
  dyadic_series_hasSum.tsum_eq

lemma rowTerm_tsum_eq_original (k : ℕ) :
    (∑' n : ℕ, rowTerm n k) =
      ((-1 : ℝ) ^ ((k + 1 : ℤ) - 1) / (k + 1 : ℝ)) *
        ∑' n : ℕ, (1 : ℝ) / ((k + 1) * (2 ^ n) + 1) := by
  rw [← tsum_mul_left]
  simp [rowTerm]

lemma putnam_2016_b6_value :
    ∑' k : ℕ,
      ((-1 : ℝ) ^ ((k + 1 : ℤ) - 1) / (k + 1 : ℝ)) *
        ∑' n : ℕ, (1 : ℝ) / ((k + 1) * (2 ^ n) + 1) = 1 := by
  calc
    (∑' k : ℕ,
      ((-1 : ℝ) ^ ((k + 1 : ℤ) - 1) / (k + 1 : ℝ)) *
        ∑' n : ℕ, (1 : ℝ) / ((k + 1) * (2 ^ n) + 1))
        = ∑' k : ℕ, ∑' n : ℕ, rowTerm n k := by
          apply tsum_congr
          intro k
          exact (rowTerm_tsum_eq_original k).symm
    _ = ∑' n : ℕ, ∑' k : ℕ, rowTerm n k := by
          exact (Summable.tsum_comm (f := fun k n => rowTerm n k) rowPair_summable).symm
    _ = ∑' n : ℕ, ∑' m : ℕ, groupedTerm n m := by
          apply tsum_congr
          intro n
          exact row_reindex_tsum n
    _ = ∑' m : ℕ, ∑' n : ℕ, groupedTerm n m := by
          exact (Summable.tsum_comm (f := fun n m => groupedTerm n m) groupedPair_summable).symm
    _ = ∑' m : ℕ, dyadicCoeff m * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          apply tsum_congr
          intro m
          exact grouped_column_tsum m
    _ = 1 := dyadic_series_tsum

end Putnam2016B6

abbrev putnam_2016_b6_solution : ℝ := 1
-- 1
/--
Evaluate $\sum_{k=1}^\infty \frac{(-1)^{k-1}}{k} \sum_{n=0}^\infty \frac{1}{k2^n+1}$.
-/
theorem putnam_2016_b6 :
  ∑' k : ℕ, ((-1 : ℝ) ^ ((k + 1 : ℤ) - 1) / (k + 1 : ℝ)) * ∑' n : ℕ, (1 : ℝ) / ((k + 1) * (2 ^ n) + 1) = putnam_2016_b6_solution := by
  simpa [putnam_2016_b6_solution] using Putnam2016B6.putnam_2016_b6_value
