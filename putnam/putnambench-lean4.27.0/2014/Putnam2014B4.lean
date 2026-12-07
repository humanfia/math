import Mathlib

open Topology Filter Nat
open Polynomial Finset

private noncomputable def invPowSq (m : ℕ) : ℝ := ((2 : ℝ) ^ (m * m))⁻¹

private noncomputable def altTerm (m : ℕ) : ℝ :=
  if Even m then invPowSq m else -invPowSq m

private noncomputable def endpoint (n j : ℕ) : ℝ :=
  -((2 : ℝ) ^ ((2 * (j : ℤ)) - (n : ℤ)))

private lemma exp_identity {n j k : ℕ} (hk : k ≤ n) :
    -((j * j : ℕ) : ℤ) + ((k * (n - k) : ℕ) : ℤ) + ((2 * (j : ℤ) - (n : ℤ)) * (k : ℤ)) =
      -(((Nat.dist k j) * (Nat.dist k j) : ℕ) : ℤ) := by
  rcases le_total k j with hkj | hjk
  · have hdist : Nat.dist k j = j - k := Nat.dist_eq_sub_of_le hkj
    rw [hdist]
    have hcast1 : ((k * (n - k) : ℕ) : ℤ) = (k : ℤ) * ((n : ℤ) - (k : ℤ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hk]
    have hsub : ((j - k : ℕ) : ℤ) = (j : ℤ) - (k : ℤ) := Nat.cast_sub hkj
    have hcast2 : (((j - k) * (j - k) : ℕ) : ℤ) = ((j : ℤ) - (k : ℤ)) * ((j : ℤ) - (k : ℤ)) := by
      rw [Nat.cast_mul, hsub]
    rw [hcast1, hcast2]
    norm_num [pow_two]
    ring_nf
  · have hdist : Nat.dist k j = k - j := Nat.dist_eq_sub_of_le_right hjk
    rw [hdist]
    have hcast1 : ((k * (n - k) : ℕ) : ℤ) = (k : ℤ) * ((n : ℤ) - (k : ℤ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hk]
    have hsub : ((k - j : ℕ) : ℤ) = (k : ℤ) - (j : ℤ) := Nat.cast_sub hjk
    have hcast2 : (((k - j) * (k - j) : ℕ) : ℤ) = ((k : ℤ) - (j : ℤ)) * ((k : ℤ) - (j : ℤ)) := by
      rw [Nat.cast_mul, hsub]
    rw [hcast1, hcast2]
    norm_num [pow_two]
    ring_nf

private lemma parity_dist {j k : ℕ} : Even (j + k) ↔ Even (Nat.dist k j) := by
  rcases le_total k j with hkj | hjk
  · rw [Nat.dist_eq_sub_of_le hkj]
    have hEq : j + k = (j - k) + 2 * k := by omega
    rw [hEq, Nat.even_add]
    simp
  · rw [Nat.dist_eq_sub_of_le_right hjk]
    have hEq : j + k = (k - j) + 2 * j := by omega
    rw [hEq, Nat.even_add]
    simp

private lemma term_scaled {n j k : ℕ} (hk : k ≤ n) :
    (-1 : ℝ) ^ j * (2 : ℝ) ^ (-((j * j : ℕ) : ℤ)) *
      ((2 : ℝ) ^ (k * (n - k)) * (endpoint n j) ^ k) = altTerm (Nat.dist k j) := by
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hneg : (-((2 : ℝ) ^ ((2 * (j : ℤ)) - (n : ℤ)))) ^ k =
      (-1 : ℝ) ^ k * ((2 : ℝ) ^ (((2 * (j : ℤ)) - (n : ℤ)) * (k : ℤ))) := by
    rw [neg_eq_neg_one_mul, mul_pow]
    rw [← zpow_natCast ((2 : ℝ) ^ ((2 * (j : ℤ)) - (n : ℤ))) k]
    rw [← zpow_mul]
  have hpowNat : ((2 : ℝ) ^ (k * (n - k)) : ℝ) = (2 : ℝ) ^ (((k * (n - k) : ℕ) : ℤ)) := by
    rw [zpow_natCast]
  rw [endpoint, hneg, hpowNat]
  calc
    (-1 : ℝ) ^ j * (2 : ℝ) ^ (-((j * j : ℕ) : ℤ)) *
        ((2 : ℝ) ^ (((k * (n - k) : ℕ) : ℤ)) *
          ((-1 : ℝ) ^ k * (2 : ℝ) ^ ((2 * (j : ℤ) - (n : ℤ)) * (k : ℤ))))
        = ((-1 : ℝ) ^ (j + k)) *
          (2 : ℝ) ^ (-((j * j : ℕ) : ℤ) + ((k * (n - k) : ℕ) : ℤ) + ((2 * (j : ℤ) - (n : ℤ)) * (k : ℤ))) := by
            rw [pow_add]
            rw [zpow_add₀ htwo, zpow_add₀ htwo]
            ring_nf
    _ = ((-1 : ℝ) ^ (j + k)) * (2 : ℝ) ^ (-(((Nat.dist k j) * (Nat.dist k j) : ℕ) : ℤ)) := by
            rw [exp_identity (n := n) (j := j) (k := k) hk]
    _ = altTerm (Nat.dist k j) := by
            unfold altTerm invPowSq
            have hz : (2 : ℝ) ^ (-(((Nat.dist k j) * (Nat.dist k j) : ℕ) : ℤ)) = ((2 : ℝ) ^ ((Nat.dist k j) * (Nat.dist k j)))⁻¹ := by
              rw [zpow_neg, zpow_natCast]
            rw [hz]
            by_cases hE : Even (Nat.dist k j)
            · have hE' : Even (j + k) := (parity_dist (j := j) (k := k)).2 hE
              simp [hE, hE'.neg_one_pow]
            · have hO' : Odd (j + k) := Nat.not_even_iff_odd.mp ((parity_dist (j := j) (k := k)).not.mpr hE)
              simp [hE, hO'.neg_one_pow]

private lemma sum_dist_split {n j : ℕ} (hj : j ≤ n) :
    (∑ k ∈ Finset.range (n + 1), altTerm (Nat.dist k j)) =
      (∑ m ∈ Finset.Ico 1 (j + 1), altTerm m) +
        (∑ m ∈ Finset.Ico 0 (n + 1 - j), altTerm m) := by
  have hjn1 : j ≤ n + 1 := le_trans hj (Nat.le_succ n)
  calc
    (∑ k ∈ Finset.range (n + 1), altTerm (Nat.dist k j)) =
        (∑ k ∈ Finset.Ico 0 j, altTerm (Nat.dist k j)) +
          (∑ k ∈ Finset.Ico j (n + 1), altTerm (Nat.dist k j)) := by
            rw [Finset.range_eq_Ico]
            exact (Finset.sum_Ico_consecutive (fun k => altTerm (Nat.dist k j)) (Nat.zero_le j) hjn1).symm
    _ = (∑ k ∈ Finset.Ico 0 j, altTerm (j - k)) +
          (∑ k ∈ Finset.Ico j (n + 1), altTerm (k - j)) := by
            have hleft : (∑ k ∈ Finset.Ico 0 j, altTerm (Nat.dist k j)) =
                ∑ k ∈ Finset.Ico 0 j, altTerm (j - k) := by
              apply Finset.sum_congr rfl
              intro k hk
              exact congrArg altTerm (Nat.dist_eq_sub_of_le (Finset.mem_Ico.mp hk).2.le)
            have hright : (∑ k ∈ Finset.Ico j (n + 1), altTerm (Nat.dist k j)) =
                ∑ k ∈ Finset.Ico j (n + 1), altTerm (k - j) := by
              apply Finset.sum_congr rfl
              intro k hk
              exact congrArg altTerm (Nat.dist_eq_sub_of_le_right (Finset.mem_Ico.mp hk).1)
            rw [hleft, hright]
    _ = (∑ m ∈ Finset.Ico 1 (j + 1), altTerm m) +
          (∑ m ∈ Finset.Ico 0 (n + 1 - j), altTerm m) := by
            congr 1
            · rw [Finset.sum_Ico_reflect (fun m => altTerm m) 0 (m := j) (n := j)]
              · simp
              · exact Nat.le_succ j
            · have hupper : n + 1 - j + j = n + 1 := Nat.sub_add_cancel hjn1
              rw [← hupper]
              simpa [Nat.add_sub_cancel_left] using
                (Finset.sum_Ico_add_right_sub_eq (f := altTerm) 0 (n + 1 - j) j)

private noncomputable def putnamPoly (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k ((2 : ℝ) ^ (k * (n - k)))

private lemma putnamPoly_coeff_le (n m : ℕ) (hm : m ≤ n) :
    (putnamPoly n).coeff m = (2 : ℝ) ^ (m * (n - m)) := by
  classical
  rw [putnamPoly, Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single_of_mem m]
  · simp
  · simp [hm]
  · intro b hb hbm
    simp [Polynomial.coeff_monomial, hbm]

private lemma putnamPoly_coeff_gt (n m : ℕ) (hm : n < m) :
    (putnamPoly n).coeff m = 0 := by
  classical
  rw [putnamPoly, Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro b hb
  have hbne : b ≠ m := by
    intro h
    subst h
    simp at hb
    omega
  simp [Polynomial.coeff_monomial, hbne]

private lemma putnamPoly_natDegree (n : ℕ) : (putnamPoly n).natDegree = n := by
  classical
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    exact putnamPoly_coeff_gt n m hm
  · rw [putnamPoly, Polynomial.finset_sum_coeff]
    rw [Finset.sum_eq_single_of_mem n]
    · simp
    · simp
    · intro b hb hbn
      simp [Polynomial.coeff_monomial, hbn]

private lemma putnamPoly_ne_zero {n : ℕ} (hn : 0 < n) : putnamPoly n ≠ 0 := by
  intro h
  have hdeg := putnamPoly_natDegree n
  rw [h, Polynomial.natDegree_zero] at hdeg
  omega

private lemma scaled_eval_alt {n j : ℕ} :
    (-1 : ℝ) ^ j * (2 : ℝ) ^ (-((j * j : ℕ) : ℤ)) * (putnamPoly n).eval (endpoint n j) =
      ∑ k ∈ Finset.range (n + 1), altTerm (Nat.dist k j) := by
  classical
  rw [putnamPoly, Polynomial.eval_finset_sum]
  simp_rw [Polynomial.eval_monomial]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact term_scaled (n := n) (j := j) (k := k) hk'

private noncomputable def halfAlt (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) + ∑ p ∈ Finset.Ico 1 (m + 1), altTerm p

private lemma altTerm_zero : altTerm 0 = 1 := by
  simp [altTerm, invPowSq]

private lemma scaled_eval_halfAlt {n j : ℕ} (hj : j ≤ n) :
    (-1 : ℝ) ^ j * (2 : ℝ) ^ (-((j * j : ℕ) : ℤ)) * (putnamPoly n).eval (endpoint n j) =
      halfAlt j + halfAlt (n - j) := by
  rw [scaled_eval_alt, sum_dist_split hj]
  unfold halfAlt
  have hupper : n + 1 - j = n - j + 1 := by omega
  rw [hupper]
  rw [← Finset.insert_Ico_succ_left_eq_Ico (show 0 < n - j + 1 by omega)]
  rw [Finset.sum_insert]
  · rw [altTerm_zero]
    simp [Nat.succ_eq_add_one, add_comm, add_left_comm]
    ring_nf
  · simp

private lemma invPowSq_pos (m : ℕ) : 0 < invPowSq m := by
  dsimp [invPowSq]
  positivity

private lemma invPowSq_lt_of_lt {m n : ℕ} (h : m < n) : invPowSq n < invPowSq m := by
  dsimp [invPowSq]
  apply (inv_lt_inv₀ (by positivity : 0 < (2 : ℝ) ^ (n * n)) (by positivity : 0 < (2 : ℝ) ^ (m * m))).2
  apply pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
  nlinarith [Nat.mul_self_lt_mul_self_iff.mpr h]

private lemma halfAlt_zero : halfAlt 0 = (1 / 2 : ℝ) := by
  simp [halfAlt]

private lemma halfAlt_succ (m : ℕ) : halfAlt (m + 1) = halfAlt m + altTerm (m + 1) := by
  unfold halfAlt
  rw [Finset.sum_Ico_succ_top (show 1 ≤ m + 1 by omega)]
  ring

private lemma halfAlt_nonneg_pos_evenBound (m : ℕ) :
    0 ≤ halfAlt m ∧ (m ≠ 1 → 0 < halfAlt m) ∧ (Even m → m ≠ 0 → invPowSq m ≤ halfAlt m) := by
  induction m with
  | zero =>
      simp [halfAlt_zero, invPowSq]
  | succ m ih =>
      have hrec := halfAlt_succ m
      by_cases hEven : Even (m + 1)
      · have hterm : altTerm (m + 1) = invPowSq (m + 1) := by simp [altTerm, hEven]
        have hpos : 0 < halfAlt (m + 1) := by
          rw [hrec, hterm]
          exact add_pos_of_nonneg_of_pos ih.1 (invPowSq_pos _)
        constructor
        · exact le_of_lt hpos
        constructor
        · intro _; exact hpos
        · intro _ _
          rw [hrec, hterm]
          exact le_add_of_nonneg_left ih.1
      · have hOdd : Odd (m + 1) := Nat.not_even_iff_odd.mp hEven
        have hterm : altTerm (m + 1) = -invPowSq (m + 1) := by simp [altTerm, hEven]
        by_cases hm0 : m = 0
        · subst m
          norm_num [halfAlt, altTerm, invPowSq]
        · have hmEven : Even m := by
            rcases hOdd with ⟨k, hk⟩
            exact ⟨k, by omega⟩
          have hbound : invPowSq m ≤ halfAlt m := ih.2.2 hmEven hm0
          have hlt : invPowSq (m + 1) < invPowSq m := invPowSq_lt_of_lt (Nat.lt_succ_self m)
          have hpos : 0 < halfAlt (m + 1) := by
            rw [hrec, hterm]
            linarith
          constructor
          · exact le_of_lt hpos
          constructor
          · intro _; exact hpos
          · intro hev
            exact (hEven hev).elim

private lemma halfAlt_nonneg (m : ℕ) : 0 ≤ halfAlt m :=
  (halfAlt_nonneg_pos_evenBound m).1

private lemma halfAlt_pos_of_ne_one {m : ℕ} (hm : m ≠ 1) : 0 < halfAlt m :=
  (halfAlt_nonneg_pos_evenBound m).2.1 hm

private lemma scaled_eval_pos_of_three {n j : ℕ} (hn : 3 ≤ n) (hj : j ≤ n) :
    0 < (-1 : ℝ) ^ j * (putnamPoly n).eval (endpoint n j) := by
  have hsum : 0 < halfAlt j + halfAlt (n - j) := by
    by_cases hj1 : j = 1
    · have hnj1 : n - j ≠ 1 := by omega
      exact add_pos_of_nonneg_of_pos (halfAlt_nonneg _) (halfAlt_pos_of_ne_one hnj1)
    · exact add_pos_of_pos_of_nonneg (halfAlt_pos_of_ne_one hj1) (halfAlt_nonneg _)
  have hscaled : 0 < (-1 : ℝ) ^ j * (2 : ℝ) ^ (-((j * j : ℕ) : ℤ)) * (putnamPoly n).eval (endpoint n j) := by
    rw [scaled_eval_halfAlt hj]
    exact hsum
  have hpow : 0 < (2 : ℝ) ^ (-((j * j : ℕ) : ℤ)) := zpow_pos (by norm_num) _
  have hrearr : 0 < ((-1 : ℝ) ^ j * (putnamPoly n).eval (endpoint n j)) * (2 : ℝ) ^ (-((j * j : ℕ) : ℤ)) := by
    convert hscaled using 1
    ring
  exact (mul_pos_iff_of_pos_right hpow).mp hrearr

private lemma endpoint_lt_of_lt {n a b : ℕ} (h : a < b) : endpoint n b < endpoint n a := by
  unfold endpoint
  have hpow : (2 : ℝ) ^ ((2 * (a : ℤ)) - (n : ℤ)) <
      (2 : ℝ) ^ ((2 * (b : ℤ)) - (n : ℤ)) := by
    apply zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2)
    omega
  linarith

private lemma endpoint_eval_ne_zero {n j : ℕ} (hn : 3 ≤ n) (hj : j ≤ n) :
    (putnamPoly n).eval (endpoint n j) ≠ 0 := by
  intro hzero
  have hpos := scaled_eval_pos_of_three hn hj
  rw [hzero, mul_zero] at hpos
  exact (lt_irrefl _ hpos).elim

private lemma exists_root_between {n j : ℕ} (hn : 3 ≤ n) (hj : j < n) :
    ∃ x : ℝ, endpoint n (j + 1) < x ∧ x < endpoint n j ∧ (putnamPoly n).eval x = 0 := by
  let f : ℝ → ℝ := fun x => (putnamPoly n).eval x
  have hab : endpoint n (j + 1) ≤ endpoint n j :=
    le_of_lt (endpoint_lt_of_lt (n := n) (a := j) (b := j + 1) (Nat.lt_succ_self j))
  have hcont : ContinuousOn f (Set.Icc (endpoint n (j + 1)) (endpoint n j)) :=
    (putnamPoly n).continuous.continuousOn
  have hsj := scaled_eval_pos_of_three (n := n) (j := j) hn (le_of_lt hj)
  have hsj1 := scaled_eval_pos_of_three (n := n) (j := j + 1) hn hj
  by_cases hEven : Even j
  · have hbpos : 0 < f (endpoint n j) := by
      simpa [f, hEven.neg_one_pow] using hsj
    have ha_neg : f (endpoint n (j + 1)) < 0 := by
      have hOdd : Odd (j + 1) := hEven.add_one
      have : 0 < -f (endpoint n (j + 1)) := by
        simpa [f, hOdd.neg_one_pow] using hsj1
      linarith
    have hzmem : (0 : ℝ) ∈ Set.Icc (f (endpoint n (j + 1))) (f (endpoint n j)) :=
      ⟨le_of_lt ha_neg, le_of_lt hbpos⟩
    rcases intermediate_value_Icc hab hcont hzmem with ⟨x, hx, hxzero⟩
    have hxa : x ≠ endpoint n (j + 1) := by
      intro hxeq
      have hne := endpoint_eval_ne_zero (n := n) (j := j + 1) hn hj
      exact hne (by simpa [f, hxeq] using hxzero)
    have hxb : x ≠ endpoint n j := by
      intro hxeq
      have hne := endpoint_eval_ne_zero (n := n) (j := j) hn (le_of_lt hj)
      exact hne (by simpa [f, hxeq] using hxzero)
    exact ⟨x, lt_of_le_of_ne hx.1 hxa.symm, lt_of_le_of_ne hx.2 hxb, by simpa [f] using hxzero⟩
  · have hbneg : f (endpoint n j) < 0 := by
      have hOdd : Odd j := Nat.not_even_iff_odd.mp hEven
      have : 0 < -f (endpoint n j) := by
        simpa [f, hOdd.neg_one_pow] using hsj
      linarith
    have hapos : 0 < f (endpoint n (j + 1)) := by
      have hEvenSucc : Even (j + 1) := (Nat.not_even_iff_odd.mp hEven).add_one
      simpa [f, hEvenSucc.neg_one_pow] using hsj1
    have hzmem : (0 : ℝ) ∈ Set.Icc (f (endpoint n j)) (f (endpoint n (j + 1))) :=
      ⟨le_of_lt hbneg, le_of_lt hapos⟩
    rcases intermediate_value_Icc' hab hcont hzmem with ⟨x, hx, hxzero⟩
    have hxa : x ≠ endpoint n (j + 1) := by
      intro hxeq
      have hne := endpoint_eval_ne_zero (n := n) (j := j + 1) hn hj
      exact hne (by simpa [f, hxeq] using hxzero)
    have hxb : x ≠ endpoint n j := by
      intro hxeq
      have hne := endpoint_eval_ne_zero (n := n) (j := j) hn (le_of_lt hj)
      exact hne (by simpa [f, hxeq] using hxzero)
    exact ⟨x, lt_of_le_of_ne hx.1 hxa.symm, lt_of_le_of_ne hx.2 hxb, by simpa [f] using hxzero⟩

private noncomputable def intervalRoot (n : ℕ) (hn : 3 ≤ n) (i : Fin n) : ℝ :=
  Classical.choose (exists_root_between (n := n) (j := i.1) hn i.2)

private lemma intervalRoot_spec {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    endpoint n (i.1 + 1) < intervalRoot n hn i ∧
      intervalRoot n hn i < endpoint n i.1 ∧
        (putnamPoly n).eval (intervalRoot n hn i) = 0 :=
  Classical.choose_spec (exists_root_between (n := n) (j := i.1) hn i.2)

private lemma intervalRoot_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (intervalRoot n hn) := by
  intro i j hij
  by_contra hne
  have hvalne : i.1 ≠ j.1 := by
    intro hval
    exact hne (Fin.ext hval)
  rcases lt_or_gt_of_ne hvalne with hlt | hgt
  · have hi := intervalRoot_spec hn i
    have hj := intervalRoot_spec hn j
    have hend : endpoint n j.1 ≤ endpoint n (i.1 + 1) := by
      by_cases hEq : i.1 + 1 = j.1
      · rw [hEq]
      · exact le_of_lt (endpoint_lt_of_lt (n := n) (a := i.1 + 1) (b := j.1) (by omega))
    have hltroots : intervalRoot n hn j < intervalRoot n hn i :=
      lt_trans hj.2.1 (lt_of_le_of_lt hend hi.1)
    have hcontr : intervalRoot n hn i < intervalRoot n hn i := by
      rw [← hij] at hltroots
      exact hltroots
    exact (lt_irrefl (intervalRoot n hn i) hcontr).elim
  · have hi := intervalRoot_spec hn i
    have hj := intervalRoot_spec hn j
    have hend : endpoint n i.1 ≤ endpoint n (j.1 + 1) := by
      by_cases hEq : j.1 + 1 = i.1
      · rw [hEq]
      · exact le_of_lt (endpoint_lt_of_lt (n := n) (a := j.1 + 1) (b := i.1) (by omega))
    have hltroots : intervalRoot n hn i < intervalRoot n hn j :=
      lt_trans hi.2.1 (lt_of_le_of_lt hend hj.1)
    have hcontr : intervalRoot n hn i < intervalRoot n hn i := by
      rw [← hij] at hltroots
      exact hltroots
    exact (lt_irrefl (intervalRoot n hn i) hcontr).elim

private lemma roots_map_real_of_enough_roots
    {p : Polynomial ℝ} {n : ℕ} (hp : p ≠ 0) (hdeg : p.natDegree = n)
    (x : Fin n → ℝ) (hinj : Function.Injective x)
    (hroot : ∀ i, p.eval (x i) = 0) :
    ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, z.im = 0 := by
  classical
  let S : Set ℂ := Set.range fun i : Fin n => ((x i : ℝ) : ℂ)
  have hSsubset : S ⊆ p.rootSet ℂ := by
    intro z hz
    rcases hz with ⟨i, rfl⟩
    rw [Polynomial.mem_rootSet_of_ne hp]
    rw [Polynomial.aeval_def]
    change Polynomial.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ (x i)) p = 0
    rw [Polynomial.eval₂_at_apply]
    simp [hroot i]
  have hSinj : Function.Injective (fun i : Fin n => ((x i : ℝ) : ℂ)) := by
    intro i j hij
    apply hinj
    exact Complex.ofReal_injective hij
  have hSncard : S.ncard = n := by
    simpa [S] using Set.ncard_range_of_injective hSinj
  have hrootcardle : (p.rootSet ℂ).ncard ≤ n := by
    simpa [hdeg] using Polynomial.ncard_rootSet_le p ℂ
  have hEq : S = p.rootSet ℂ := by
    exact Set.eq_of_subset_of_ncard_le hSsubset (by simpa [hSncard] using hrootcardle)
  intro z hz
  have hzroot : z ∈ p.rootSet ℂ := by
    rw [Polynomial.mem_rootSet_of_ne hp]
    have h := Polynomial.isRoot_of_mem_roots hz
    simpa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] using h
  rw [← hEq] at hzroot
  rcases hzroot with ⟨i, rfl⟩
  simp

private lemma putnamPoly_map_roots_real_of_three {n : ℕ} (hn : 3 ≤ n) :
    ∀ z ∈ ((putnamPoly n).map (algebraMap ℝ ℂ)).roots, z.im = 0 :=
  roots_map_real_of_enough_roots (putnamPoly_ne_zero (by omega : 0 < n)) (putnamPoly_natDegree n)
    (intervalRoot n hn) (intervalRoot_injective hn) fun i => (intervalRoot_spec hn i).2.2

private lemma eq_map_putnamPoly {n : ℕ} {P : Polynomial ℂ}
    (Px : P.degree = n ∧ ∀ k ∈ Set.Icc 0 n, P.coeff k = 2 ^ (k * (n - k))) :
    P = (putnamPoly n).map (algebraMap ℝ ℂ) := by
  ext m
  by_cases hm : m ≤ n
  · have hP := Px.2 m (Set.mem_Icc.mpr ⟨Nat.zero_le m, hm⟩)
    rw [hP]
    simp [putnamPoly_coeff_le n m hm]
  · have hmn : n < m := Nat.lt_of_not_ge hm
    have hdeglt : P.degree < (m : WithBot ℕ) := by
      rw [Px.1]
      exact_mod_cast hmn
    rw [Polynomial.coeff_eq_zero_of_degree_lt hdeglt]
    simp [putnamPoly_coeff_gt n m hmn]

private lemma putnamPoly_one_map :
    (putnamPoly 1).map (algebraMap ℝ ℂ) = (Polynomial.X + 1 : Polynomial ℂ) := by
  ext m
  by_cases h0 : m = 0
  · subst m
    norm_num [putnamPoly_coeff_le, Polynomial.coeff_X, Polynomial.coeff_one]
  · by_cases h1 : m = 1
    · subst m
      norm_num [putnamPoly_coeff_le, Polynomial.coeff_X, Polynomial.coeff_one]
    · have hgt : 1 < m := by omega
      have hne1 : 1 ≠ m := by omega
      rw [Polynomial.coeff_map, putnamPoly_coeff_gt 1 m hgt]
      simp [Polynomial.coeff_X, Polynomial.coeff_one, h0, hne1]

private lemma putnamPoly_two_map :
    (putnamPoly 2).map (algebraMap ℝ ℂ) = ((Polynomial.X + 1 : Polynomial ℂ) ^ 2) := by
  ext m
  by_cases h0 : m = 0
  · subst m
    norm_num [putnamPoly_coeff_le, Polynomial.coeff_X_add_one_pow]
  · by_cases h1 : m = 1
    · subst m
      norm_num [putnamPoly_coeff_le, Polynomial.coeff_X_add_one_pow]
    · by_cases h2 : m = 2
      · subst m
        norm_num [putnamPoly_coeff_le, Polynomial.coeff_X_add_one_pow]
      · have hgt : 2 < m := by omega
        rw [Polynomial.coeff_map, putnamPoly_coeff_gt 2 m hgt]
        rw [Polynomial.coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt hgt]
        norm_num

private lemma putnamPoly_one_map_roots_real :
    ∀ z ∈ ((putnamPoly 1).map (algebraMap ℝ ℂ)).roots, z.im = 0 := by
  intro z hz
  have hroot := Polynomial.isRoot_of_mem_roots hz
  rw [putnamPoly_one_map] at hroot
  have hzlin : z + 1 = 0 := by
    simpa [Polynomial.IsRoot] using hroot
  have hzval : z = -1 := by
    rw [← sub_eq_zero]
    linear_combination hzlin
  rw [hzval]
  simp

private lemma putnamPoly_two_map_roots_real :
    ∀ z ∈ ((putnamPoly 2).map (algebraMap ℝ ℂ)).roots, z.im = 0 := by
  intro z hz
  have hroot := Polynomial.isRoot_of_mem_roots hz
  rw [putnamPoly_two_map] at hroot
  have hsq : (z + 1) * (z + 1) = 0 := by
    simpa [Polynomial.IsRoot, pow_two] using hroot
  have hzlin : z + 1 = 0 := by
    exact (mul_eq_zero.mp hsq).elim id id
  have hzval : z = -1 := by
    rw [← sub_eq_zero]
    linear_combination hzlin
  rw [hzval]
  simp

/--
Show that for each positive integer \( n \), all the roots of the polynomial $ \sum_{k=0}^{n} 2^k(n-k)x^k $ are real numbers.
-/
theorem putnam_2014_b4
(n : ℕ)
(P: Polynomial ℂ)
(npos : n > 0)
(Px : P.degree = n ∧ ∀ k ∈ Set.Icc 0 n, P.coeff k = 2 ^ (k * (n - k)))
: ∀ r ∈ P.roots, r.im = 0 := by
  have hP : P = (putnamPoly n).map (algebraMap ℝ ℂ) := eq_map_putnamPoly Px
  subst P
  rcases lt_or_ge n 3 with hnlt | hn3
  · interval_cases n
    · exact putnamPoly_one_map_roots_real
    · exact putnamPoly_two_map_roots_real
  · exact putnamPoly_map_roots_real_of_three hn3
