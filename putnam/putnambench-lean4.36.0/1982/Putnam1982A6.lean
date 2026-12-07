import Mathlib

open Set Function Filter Topology Polynomial Real

abbrev putnam_1982_a6_solution : Prop := False
-- False

private def putnam_1982_a6_pow2 (n : ℕ) : Prop :=
  ∃ k : ℕ, n = 2 ^ (2 ^ k)

private def putnam_1982_a6_nonpow (n : ℕ) : Prop :=
  1 ≤ n ∧ ¬ putnam_1982_a6_pow2 n

private noncomputable instance putnam_1982_a6_pow2_decidable :
    DecidablePred putnam_1982_a6_pow2 :=
  Classical.decPred _

private noncomputable instance putnam_1982_a6_nonpow_decidable :
    DecidablePred putnam_1982_a6_nonpow :=
  Classical.decPred _

private def putnam_1982_a6_ll (n : ℕ) : ℕ :=
  Nat.log 2 (Nat.log 2 (n + 1) + 1) + 1

private def putnam_1982_a6_d (n : ℕ) : ℕ :=
  (n + 1) * putnam_1982_a6_ll n

private noncomputable def putnam_1982_a6_c (n : ℕ) : ℝ :=
  (putnam_1982_a6_d n : ℝ)⁻¹

private noncomputable def putnam_1982_a6_y (n : ℕ) : ℝ :=
  putnam_1982_a6_c n + putnam_1982_a6_c (n - 1)

private noncomputable def putnam_1982_a6_x (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * putnam_1982_a6_y n

private noncomputable def putnam_1982_a6_rearr (n : ℕ) : ℕ :=
  by
    classical
    exact
      if putnam_1982_a6_pow2 n then
        2 * Nat.count putnam_1982_a6_pow2 (n + 1)
      else
        2 * Nat.count putnam_1982_a6_nonpow (n + 1) - 1

private lemma putnam_1982_a6_pow2_infinite :
    {n : ℕ | putnam_1982_a6_pow2 n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt ?_
  intro a
  refine ⟨2 ^ (2 ^ (a + 1)), ?_, ?_⟩
  · exact ⟨a + 1, rfl⟩
  · have hexp : a < 2 ^ (a + 1) := by
      exact (Nat.lt_succ_self a).trans_le
        (Nat.le_of_lt ((a + 1).lt_two_pow_self))
    exact a.lt_two_pow_self.trans (Nat.pow_lt_pow_right Nat.one_lt_two hexp)

private lemma putnam_1982_a6_nonpow_infinite :
    {n : ℕ | putnam_1982_a6_nonpow n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt ?_
  intro a
  refine ⟨2 * (a + 1) + 1, ?_, ?_⟩
  · constructor
    · omega
    · rintro ⟨k, hk⟩
      have hodd : ¬ 2 ∣ 2 * (a + 1) + 1 := Nat.not_two_dvd_bit1 (a + 1)
      have hdiv : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (pow_pos (by norm_num : (0 : ℕ) < 2) k).ne'
      rw [← hk] at hdiv
      exact hodd hdiv
  · omega

private lemma putnam_1982_a6_rearr_of_pow2 {n : ℕ}
    (hn : putnam_1982_a6_pow2 n) :
    putnam_1982_a6_rearr n = 2 * Nat.count putnam_1982_a6_pow2 (n + 1) := by
  classical
  rw [putnam_1982_a6_rearr]
  simp [hn]

private lemma putnam_1982_a6_rearr_of_nonpow {n : ℕ}
    (hn : putnam_1982_a6_nonpow n) :
    putnam_1982_a6_rearr n = 2 * Nat.count putnam_1982_a6_nonpow (n + 1) - 1 := by
  classical
  rw [putnam_1982_a6_rearr]
  simp [hn.2]

private lemma putnam_1982_a6_rearr_bijOn :
    BijOn putnam_1982_a6_rearr (Ici 1) (Ici 1) := by
  classical
  refine BijOn.mk ?maps ?inj ?surj
  · intro n hn
    simp only [Set.mem_Ici] at hn ⊢
    by_cases hp : putnam_1982_a6_pow2 n
    · rw [putnam_1982_a6_rearr_of_pow2 hp]
      have hcpos : 0 < Nat.count putnam_1982_a6_pow2 (n + 1) := by
        exact lt_of_le_of_lt (Nat.zero_le _) (Nat.count_lt_count_succ_iff.mpr hp)
      omega
    · have hnp : putnam_1982_a6_nonpow n := ⟨hn, hp⟩
      rw [putnam_1982_a6_rearr_of_nonpow hnp]
      have hcpos : 0 < Nat.count putnam_1982_a6_nonpow (n + 1) := by
        exact lt_of_le_of_lt (Nat.zero_le _) (Nat.count_lt_count_succ_iff.mpr hnp)
      omega
  · intro a ha b hb heq
    simp only [Set.mem_Ici] at ha hb
    by_cases hpa : putnam_1982_a6_pow2 a
    · by_cases hpb : putnam_1982_a6_pow2 b
      · rw [putnam_1982_a6_rearr_of_pow2 hpa, putnam_1982_a6_rearr_of_pow2 hpb] at heq
        have hca :
            Nat.count putnam_1982_a6_pow2 (a + 1) =
              Nat.count putnam_1982_a6_pow2 a + 1 :=
          Nat.count_succ_eq_succ_count hpa
        have hcb :
            Nat.count putnam_1982_a6_pow2 (b + 1) =
              Nat.count putnam_1982_a6_pow2 b + 1 :=
          Nat.count_succ_eq_succ_count hpb
        rw [hca, hcb] at heq
        have hcount : Nat.count putnam_1982_a6_pow2 a =
            Nat.count putnam_1982_a6_pow2 b := by omega
        exact Nat.count_injective hpa hpb hcount
      · have hnb : putnam_1982_a6_nonpow b := ⟨hb, hpb⟩
        rw [putnam_1982_a6_rearr_of_pow2 hpa, putnam_1982_a6_rearr_of_nonpow hnb] at heq
        have hcpos : 0 < Nat.count putnam_1982_a6_nonpow (b + 1) := by
          exact lt_of_le_of_lt (Nat.zero_le _) (Nat.count_lt_count_succ_iff.mpr hnb)
        omega
    · have hna : putnam_1982_a6_nonpow a := ⟨ha, hpa⟩
      by_cases hpb : putnam_1982_a6_pow2 b
      · rw [putnam_1982_a6_rearr_of_nonpow hna, putnam_1982_a6_rearr_of_pow2 hpb] at heq
        have hcpos : 0 < Nat.count putnam_1982_a6_nonpow (a + 1) := by
          exact lt_of_le_of_lt (Nat.zero_le _) (Nat.count_lt_count_succ_iff.mpr hna)
        omega
      · have hnb : putnam_1982_a6_nonpow b := ⟨hb, hpb⟩
        rw [putnam_1982_a6_rearr_of_nonpow hna, putnam_1982_a6_rearr_of_nonpow hnb] at heq
        have hca :
            Nat.count putnam_1982_a6_nonpow (a + 1) =
              Nat.count putnam_1982_a6_nonpow a + 1 :=
          Nat.count_succ_eq_succ_count hna
        have hcb :
            Nat.count putnam_1982_a6_nonpow (b + 1) =
              Nat.count putnam_1982_a6_nonpow b + 1 :=
          Nat.count_succ_eq_succ_count hnb
        rw [hca, hcb] at heq
        have hcount : Nat.count putnam_1982_a6_nonpow a =
            Nat.count putnam_1982_a6_nonpow b := by omega
        exact Nat.count_injective hna hnb hcount
  · intro y hy
    simp only [Set.mem_Ici] at hy
    rcases Nat.even_or_odd y with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hrpos : 0 < r := by omega
      let n := Nat.nth putnam_1982_a6_pow2 (r - 1)
      have hn : putnam_1982_a6_pow2 n :=
        Nat.nth_mem_of_infinite putnam_1982_a6_pow2_infinite (r - 1)
      have hnpos : 1 ≤ n := by
        rcases hn with ⟨k, hk⟩
        rw [hk]
        exact Nat.succ_le_iff.mpr (pow_pos (by norm_num : (0 : ℕ) < 2) (2 ^ k))
      refine ⟨n, hnpos, ?_⟩
      rw [putnam_1982_a6_rearr_of_pow2 hn]
      have hc :
          Nat.count putnam_1982_a6_pow2 (n + 1) = r := by
        rw [show n = Nat.nth putnam_1982_a6_pow2 (r - 1) by rfl]
        rw [Nat.count_nth_succ_of_infinite putnam_1982_a6_pow2_infinite]
        omega
      omega
    · let n := Nat.nth putnam_1982_a6_nonpow r
      have hn : putnam_1982_a6_nonpow n :=
        Nat.nth_mem_of_infinite putnam_1982_a6_nonpow_infinite r
      refine ⟨n, hn.1, ?_⟩
      rw [putnam_1982_a6_rearr_of_nonpow hn]
      have hc :
          Nat.count putnam_1982_a6_nonpow (n + 1) = r + 1 := by
        rw [show n = Nat.nth putnam_1982_a6_nonpow r by rfl]
        rw [Nat.count_nth_succ_of_infinite putnam_1982_a6_nonpow_infinite]
      omega

private lemma putnam_1982_a6_c_pos (n : ℕ) : 0 < putnam_1982_a6_c n := by
  unfold putnam_1982_a6_c
  have hd : (0 : ℝ) < (putnam_1982_a6_d n : ℝ) := by
    rw [putnam_1982_a6_d, putnam_1982_a6_ll]
    positivity
  exact inv_pos.mpr hd

private lemma putnam_1982_a6_c_nonneg (n : ℕ) : 0 ≤ putnam_1982_a6_c n :=
  (putnam_1982_a6_c_pos n).le

private lemma putnam_1982_a6_ll_tendsto_atTop :
    Tendsto putnam_1982_a6_ll atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  refine ⟨2 ^ (2 ^ K), ?_⟩
  intro n hn
  rw [putnam_1982_a6_ll]
  have hpow : 2 ^ (2 ^ K) ≤ n + 1 := by omega
  have hlog1 : 2 ^ K ≤ Nat.log 2 (n + 1) :=
    Nat.le_log_of_pow_le Nat.one_lt_two hpow
  have hinner : 2 ^ K ≤ Nat.log 2 (n + 1) + 1 := hlog1.trans (Nat.le_succ _)
  have hlog2 : K ≤ Nat.log 2 (Nat.log 2 (n + 1) + 1) :=
    Nat.le_log_of_pow_le Nat.one_lt_two hinner
  omega

private lemma putnam_1982_a6_ll_inv_tendsto_zero :
    Tendsto (fun n : ℕ => ((putnam_1982_a6_ll n : ℝ)⁻¹)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp putnam_1982_a6_ll_tendsto_atTop)

private lemma putnam_1982_a6_ll_pos (n : ℕ) : 0 < putnam_1982_a6_ll n := by
  rw [putnam_1982_a6_ll]
  omega

private lemma putnam_1982_a6_succ_mul_c (n : ℕ) :
    ((n : ℝ) + 1) * putnam_1982_a6_c n = ((putnam_1982_a6_ll n : ℝ)⁻¹) := by
  rw [putnam_1982_a6_c, putnam_1982_a6_d]
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hll : (putnam_1982_a6_ll n : ℝ) ≠ 0 := by
    exact_mod_cast (putnam_1982_a6_ll_pos n).ne'
  field_simp [hn, hll]

private lemma putnam_1982_a6_pred_tendsto_atTop :
    Tendsto (fun n : ℕ => n - 1) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  refine ⟨K + 1, ?_⟩
  intro n hn
  omega

private lemma putnam_1982_a6_ll_pred_inv_tendsto_zero :
    Tendsto (fun n : ℕ => ((putnam_1982_a6_ll (n - 1) : ℝ)⁻¹)) atTop (𝓝 0) :=
  putnam_1982_a6_ll_inv_tendsto_zero.comp putnam_1982_a6_pred_tendsto_atTop

private lemma putnam_1982_a6_succ_mul_c_pred_le (n : ℕ) :
    ((n : ℝ) + 1) * putnam_1982_a6_c (n - 1) ≤
      2 * ((putnam_1982_a6_ll (n - 1) : ℝ)⁻¹) := by
  by_cases hn : n = 0
  · subst n
    norm_num [putnam_1982_a6_c, putnam_1982_a6_d, putnam_1982_a6_ll]
  · have hnpos_nat : 0 < n := Nat.pos_of_ne_zero hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hnpos_nat
    have hratio : ((n : ℝ) + 1) / n ≤ 2 := by
      rw [div_le_iff₀ hnpos]
      have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hnpos_nat
      nlinarith
    have hll_nonneg : 0 ≤ ((putnam_1982_a6_ll (n - 1) : ℝ)⁻¹) := by
      exact inv_nonneg.mpr (by positivity)
    rw [putnam_1982_a6_c, putnam_1982_a6_d]
    rw [show n - 1 + 1 = n by omega, Nat.cast_mul]
    calc
      ((n : ℝ) + 1) * (((n : ℝ) * putnam_1982_a6_ll (n - 1))⁻¹)
          = (((n : ℝ) + 1) / n) * ((putnam_1982_a6_ll (n - 1) : ℝ)⁻¹) := by
            field_simp [hnpos.ne']
      _ ≤ 2 * ((putnam_1982_a6_ll (n - 1) : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right hratio hll_nonneg


private lemma putnam_1982_a6_y_pos (n : ℕ) : 0 < putnam_1982_a6_y n := by
  unfold putnam_1982_a6_y
  exact add_pos (putnam_1982_a6_c_pos n) (putnam_1982_a6_c_pos (n - 1))

private lemma putnam_1982_a6_abs_x (n : ℕ) :
    |putnam_1982_a6_x n| = putnam_1982_a6_y n := by
  rw [putnam_1982_a6_x, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_of_pos (putnam_1982_a6_y_pos n)

private lemma putnam_1982_a6_succ_mul_abs_x_tendsto_zero :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * |putnam_1982_a6_x n|) atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ,
      ((n : ℝ) + 1) * |putnam_1982_a6_x n| ≤
        ((putnam_1982_a6_ll n : ℝ)⁻¹) +
          2 * ((putnam_1982_a6_ll (n - 1) : ℝ)⁻¹) := by
    intro n
    rw [putnam_1982_a6_abs_x, putnam_1982_a6_y, mul_add,
      putnam_1982_a6_succ_mul_c n]
    exact add_le_add le_rfl (putnam_1982_a6_succ_mul_c_pred_le n)
  have hlim :
      Tendsto (fun n : ℕ =>
        ((putnam_1982_a6_ll n : ℝ)⁻¹) +
          2 * ((putnam_1982_a6_ll (n - 1) : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using
      putnam_1982_a6_ll_inv_tendsto_zero.add
        (tendsto_const_nhds.mul putnam_1982_a6_ll_pred_inv_tendsto_zero)
  refine squeeze_zero ?_ hbound hlim
  intro n
  exact mul_nonneg (by positivity) (abs_nonneg _)

private lemma putnam_1982_a6_rearr_le (n : ℕ) :
    putnam_1982_a6_rearr n ≤ 2 * (n + 1) := by
  classical
  by_cases hp : putnam_1982_a6_pow2 n
  · rw [putnam_1982_a6_rearr_of_pow2 hp]
    exact Nat.mul_le_mul_left 2 (Nat.count_le (p := putnam_1982_a6_pow2))
  · rw [putnam_1982_a6_rearr]
    simp [hp]
    have hle : Nat.count putnam_1982_a6_nonpow (n + 1) ≤ n + 1 :=
      Nat.count_le (p := putnam_1982_a6_nonpow)
    omega

private lemma putnam_1982_a6_displacement_bound (n : ℕ) :
    ((|(putnam_1982_a6_rearr n : ℤ) - (n : ℤ)| : ℤ) : ℝ) ≤
      3 * ((n : ℝ) + 1) := by
  have hint : |(putnam_1982_a6_rearr n : ℤ) - (n : ℤ)| ≤
      (putnam_1982_a6_rearr n : ℤ) + (n : ℤ) := by
    rw [abs_sub_le_iff]
    constructor <;> omega
  have hreal : ((|(putnam_1982_a6_rearr n : ℤ) - (n : ℤ)| : ℤ) : ℝ) ≤
      (putnam_1982_a6_rearr n : ℝ) + (n : ℝ) := by
    exact_mod_cast hint
  have hrearr : (putnam_1982_a6_rearr n : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
    exact_mod_cast putnam_1982_a6_rearr_le n
  nlinarith

private lemma putnam_1982_a6_displacement_tendsto_zero :
    Tendsto
      (fun n : ℕ => |(putnam_1982_a6_rearr n : ℤ) - (n : ℤ)| * |putnam_1982_a6_x n|)
      atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ,
      |(putnam_1982_a6_rearr n : ℤ) - (n : ℤ)| * |putnam_1982_a6_x n| ≤
        3 * (((n : ℝ) + 1) * |putnam_1982_a6_x n|) := by
    intro n
    calc
      |(putnam_1982_a6_rearr n : ℤ) - (n : ℤ)| * |putnam_1982_a6_x n|
          ≤ (3 * ((n : ℝ) + 1)) * |putnam_1982_a6_x n| := by
            exact mul_le_mul_of_nonneg_right (putnam_1982_a6_displacement_bound n) (abs_nonneg _)
      _ = 3 * (((n : ℝ) + 1) * |putnam_1982_a6_x n|) := by ring
  have hlim :
      Tendsto (fun n : ℕ => 3 * (((n : ℝ) + 1) * |putnam_1982_a6_x n|)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul putnam_1982_a6_succ_mul_abs_x_tendsto_zero
  refine squeeze_zero ?_ hbound hlim
  intro n
  exact mul_nonneg (by positivity) (abs_nonneg _)

private lemma putnam_1982_a6_d_succ_lt (n : ℕ) :
    putnam_1982_a6_d n < putnam_1982_a6_d (n + 1) := by
  let a := Nat.log 2 (Nat.log 2 (n + 1) + 1) + 1
  let b := Nat.log 2 (Nat.log 2 (n + 1 + 1) + 1) + 1
  have hab : a ≤ b := by
    dsimp [a, b]
    exact Nat.succ_le_succ <|
      Nat.log_mono_right <|
        Nat.succ_le_succ <|
          Nat.log_mono_right (by omega)
  have hbpos : 0 < b := by dsimp [b]; positivity
  calc
    putnam_1982_a6_d n = (n + 1) * a := by rfl
    _ ≤ (n + 1) * b := Nat.mul_le_mul_left _ hab
    _ < (n + 1 + 1) * b := Nat.mul_lt_mul_of_pos_right (by omega) hbpos
    _ = putnam_1982_a6_d (n + 1) := by rfl

private lemma putnam_1982_a6_c_succ_lt (n : ℕ) :
    putnam_1982_a6_c (n + 1) < putnam_1982_a6_c n := by
  have hdlt : (putnam_1982_a6_d n : ℝ) < putnam_1982_a6_d (n + 1) := by
    exact_mod_cast putnam_1982_a6_d_succ_lt n
  have hdn : (0 : ℝ) < putnam_1982_a6_d n := by
    rw [putnam_1982_a6_d, putnam_1982_a6_ll]
    positivity
  have hdn1 : (0 : ℝ) < putnam_1982_a6_d (n + 1) := by
    rw [putnam_1982_a6_d, putnam_1982_a6_ll]
    positivity
  rw [putnam_1982_a6_c, putnam_1982_a6_c]
  exact (inv_lt_inv₀ hdn1 hdn).2 hdlt

private lemma putnam_1982_a6_c_antitone :
    Antitone putnam_1982_a6_c :=
  (strictAnti_nat_of_succ_lt putnam_1982_a6_c_succ_lt).antitone

private lemma putnam_1982_a6_y_succ_lt (n : ℕ) (hn : 1 ≤ n) :
    putnam_1982_a6_y (n + 1) < putnam_1982_a6_y n := by
  rw [putnam_1982_a6_y, putnam_1982_a6_y]
  have hpred : n + 1 - 1 = n := by omega
  rw [hpred]
  have hsecond : putnam_1982_a6_c n < putnam_1982_a6_c (n - 1) := by
    simpa [show n - 1 + 1 = n by omega] using putnam_1982_a6_c_succ_lt (n - 1)
  exact add_lt_add (putnam_1982_a6_c_succ_lt n) hsecond

private lemma putnam_1982_a6_strictAnti_abs_x :
    StrictAntiOn (fun n : ℕ => |putnam_1982_a6_x n|) (Ici 1) := by
  refine (strictAntiOn_Ici_of_lt_pred (n := 1) (ψ := fun n : ℕ => |putnam_1982_a6_x n|) ?_ )
  intro m hm
  change |putnam_1982_a6_x m| < |putnam_1982_a6_x (m - 1)|
  rw [putnam_1982_a6_abs_x m, putnam_1982_a6_abs_x (m - 1)]
  have hpred : m - 1 + 1 = m := by omega
  rw [← hpred]
  exact putnam_1982_a6_y_succ_lt (m - 1) (by omega)

private lemma putnam_1982_a6_c_le_inv_succ (n : ℕ) :
    putnam_1982_a6_c n ≤ ((n : ℝ) + 1)⁻¹ := by
  have hdle : ((n : ℝ) + 1) ≤ putnam_1982_a6_d n := by
    rw [putnam_1982_a6_d]
    have hnat : n + 1 ≤ (n + 1) * (Nat.log 2 (Nat.log 2 (n + 1) + 1) + 1) := by
      exact Nat.le_mul_of_pos_right (n + 1) (by omega)
    exact_mod_cast hnat
  have hsucc : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdpos : (0 : ℝ) < putnam_1982_a6_d n := hsucc.trans_le hdle
  rw [putnam_1982_a6_c]
  exact (inv_le_inv₀ hdpos hsucc).2 hdle

private lemma putnam_1982_a6_c_tendsto_zero :
    Tendsto putnam_1982_a6_c atTop (𝓝 0) := by
  refine squeeze_zero putnam_1982_a6_c_nonneg putnam_1982_a6_c_le_inv_succ ?_
  simpa [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma putnam_1982_a6_y_le_two (n : ℕ) :
    putnam_1982_a6_y n ≤ 2 := by
  rw [putnam_1982_a6_y]
  have h1 : putnam_1982_a6_c n ≤ 1 := by
    calc
      putnam_1982_a6_c n ≤ ((n : ℝ) + 1)⁻¹ := putnam_1982_a6_c_le_inv_succ n
      _ ≤ 1 := by
        have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by
          exact_mod_cast Nat.le_add_left 1 n
        exact inv_le_one_of_one_le₀ hden
  have h2 : putnam_1982_a6_c (n - 1) ≤ 1 := by
    calc
      putnam_1982_a6_c (n - 1) ≤ (((n - 1 : ℕ) : ℝ) + 1)⁻¹ :=
        putnam_1982_a6_c_le_inv_succ (n - 1)
      _ ≤ 1 := by
        have hden : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast Nat.le_add_left 1 (n - 1)
        exact inv_le_one_of_one_le₀ hden
  linarith

private lemma putnam_1982_a6_x_ge_neg_two (n : ℕ) :
    -2 ≤ putnam_1982_a6_x n := by
  have habs : |putnam_1982_a6_x n| ≤ 2 := by
    rw [putnam_1982_a6_abs_x]
    exact putnam_1982_a6_y_le_two n
  linarith [neg_abs_le (putnam_1982_a6_x n)]

private lemma putnam_1982_a6_pow2_even {n : ℕ}
    (hn : putnam_1982_a6_pow2 n) : Even n := by
  rcases hn with ⟨k, rfl⟩
  exact (even_iff_two_dvd).mpr
    (dvd_pow_self 2 (pow_pos (by norm_num : (0 : ℕ) < 2) k).ne')

private lemma putnam_1982_a6_odd_nonpow {n : ℕ}
    (hnpos : 1 ≤ n) (hodd : Odd n) : putnam_1982_a6_nonpow n := by
  refine ⟨hnpos, ?_⟩
  intro hp
  rcases hodd with ⟨r, hr⟩
  rcases putnam_1982_a6_pow2_even hp with ⟨s, hs⟩
  omega

private lemma putnam_1982_a6_rearr_nonpow_sign {n : ℕ}
    (hn : putnam_1982_a6_nonpow n) :
    (-1 : ℝ) ^ (putnam_1982_a6_rearr n + 1) = 1 := by
  rw [putnam_1982_a6_rearr_of_nonpow hn]
  have hcpos : 0 < Nat.count putnam_1982_a6_nonpow (n + 1) := by
    exact lt_of_le_of_lt (Nat.zero_le _) (Nat.count_lt_count_succ_iff.mpr hn)
  have hsucc :
      2 * Nat.count putnam_1982_a6_nonpow (n + 1) - 1 + 1 =
        2 * Nat.count putnam_1982_a6_nonpow (n + 1) := by omega
  rw [hsucc]
  exact Even.neg_one_pow ⟨Nat.count putnam_1982_a6_nonpow (n + 1), by omega⟩

private lemma putnam_1982_a6_x_rearr_nonpow_pos {n : ℕ}
    (hn : putnam_1982_a6_nonpow n) :
    0 ≤ putnam_1982_a6_x (putnam_1982_a6_rearr n) := by
  rw [putnam_1982_a6_x, putnam_1982_a6_rearr_nonpow_sign hn, one_mul]
  exact (putnam_1982_a6_y_pos _).le

private lemma putnam_1982_a6_x_rearr_odd_lower {n : ℕ}
    (hnpos : 1 ≤ n) (hodd : Odd n) :
    putnam_1982_a6_c (2 * n + 1) ≤
      putnam_1982_a6_x (putnam_1982_a6_rearr n) := by
  have hn : putnam_1982_a6_nonpow n :=
    putnam_1982_a6_odd_nonpow hnpos hodd
  rw [putnam_1982_a6_x, putnam_1982_a6_rearr_nonpow_sign hn, one_mul,
    putnam_1982_a6_y]
  have hrearr_le : putnam_1982_a6_rearr n ≤ 2 * n + 1 := by
    rw [putnam_1982_a6_rearr_of_nonpow hn]
    have hcnt : Nat.count putnam_1982_a6_nonpow (n + 1) ≤ n + 1 :=
      Nat.count_le (p := putnam_1982_a6_nonpow)
    omega
  have hcle : putnam_1982_a6_c (2 * n + 1) ≤
      putnam_1982_a6_c (putnam_1982_a6_rearr n) :=
    putnam_1982_a6_c_antitone hrearr_le
  linarith [putnam_1982_a6_c_nonneg (putnam_1982_a6_rearr n - 1)]

private lemma putnam_1982_a6_rearr_term_lower {n : ℕ} (hnpos : 1 ≤ n) :
    (if Odd n then putnam_1982_a6_c (2 * n + 1)
      else if putnam_1982_a6_pow2 n then (-2 : ℝ) else 0) ≤
      putnam_1982_a6_x (putnam_1982_a6_rearr n) := by
  by_cases hodd : Odd n
  · simp [hodd, putnam_1982_a6_x_rearr_odd_lower hnpos hodd]
  · simp [hodd]
    by_cases hp : putnam_1982_a6_pow2 n
    · simp [hp, putnam_1982_a6_x_ge_neg_two]
    · have hn : putnam_1982_a6_nonpow n := ⟨hnpos, hp⟩
      simp [hp, putnam_1982_a6_x_rearr_nonpow_pos hn]

private noncomputable def putnam_1982_a6_lowerTerm (n : ℕ) : ℝ :=
  if Odd n then putnam_1982_a6_c (2 * n + 1)
  else if putnam_1982_a6_pow2 n then (-2 : ℝ) else 0

private noncomputable def putnam_1982_a6_posTerm (n : ℕ) : ℝ :=
  if Odd n then putnam_1982_a6_c (2 * n + 1) else 0

private noncomputable def putnam_1982_a6_negTerm (n : ℕ) : ℝ :=
  if putnam_1982_a6_pow2 n then (-2 : ℝ) else 0

private lemma putnam_1982_a6_pos_add_neg_le_lower (n : ℕ) :
    putnam_1982_a6_posTerm n + putnam_1982_a6_negTerm n ≤
      putnam_1982_a6_lowerTerm n := by
  rw [putnam_1982_a6_posTerm, putnam_1982_a6_negTerm, putnam_1982_a6_lowerTerm]
  by_cases hodd : Odd n
  · simp [hodd]
    by_cases hp : putnam_1982_a6_pow2 n <;> simp [hp]
  · simp [hodd]

private lemma putnam_1982_a6_sum_rearr_ge_lower (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, putnam_1982_a6_lowerTerm k) ≤
      ∑ k ∈ Finset.Icc 1 N, putnam_1982_a6_x (putnam_1982_a6_rearr k) := by
  refine Finset.sum_le_sum ?_
  intro k hk
  simp only [Finset.mem_Icc] at hk
  rw [putnam_1982_a6_lowerTerm]
  exact putnam_1982_a6_rearr_term_lower hk.1

private lemma putnam_1982_a6_neg_sum_ge (N : ℕ) :
    (-2 : ℝ) * (Nat.count putnam_1982_a6_pow2 (N + 1) : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 N, putnam_1982_a6_negTerm k := by
  classical
  have hsubset :
      (Finset.Icc 1 N).filter putnam_1982_a6_pow2 ⊆
        (Finset.range (N + 1)).filter putnam_1982_a6_pow2 := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
    exact ⟨Nat.lt_succ_of_le hk.1.2, hk.2⟩
  have hcard_nat :
      ((Finset.Icc 1 N).filter putnam_1982_a6_pow2).card ≤
        Nat.count putnam_1982_a6_pow2 (N + 1) := by
    rw [Nat.count_eq_card_filter_range]
    exact Finset.card_le_card hsubset
  have hcard : (((Finset.Icc 1 N).filter putnam_1982_a6_pow2).card : ℝ) ≤
      (Nat.count putnam_1982_a6_pow2 (N + 1) : ℝ) := by
    exact_mod_cast hcard_nat
  have hsum :
      (∑ k ∈ Finset.Icc 1 N, putnam_1982_a6_negTerm k) =
        (-2 : ℝ) * (((Finset.Icc 1 N).filter putnam_1982_a6_pow2).card : ℝ) := by
    change (∑ k ∈ Finset.Icc 1 N,
        if putnam_1982_a6_pow2 k then (-2 : ℝ) else 0) =
      (-2 : ℝ) * (((Finset.Icc 1 N).filter putnam_1982_a6_pow2).card : ℝ)
    rw [← Finset.sum_filter]
    simp
    ring_nf
  rw [hsum]
  nlinarith

private lemma putnam_1982_a6_sum_rearr_ge_pos_minus_count (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, putnam_1982_a6_posTerm k) -
        2 * (Nat.count putnam_1982_a6_pow2 (N + 1) : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 N, putnam_1982_a6_x (putnam_1982_a6_rearr k) := by
  have hdecomp :
      (∑ k ∈ Finset.Icc 1 N,
          (putnam_1982_a6_posTerm k + putnam_1982_a6_negTerm k)) ≤
        ∑ k ∈ Finset.Icc 1 N, putnam_1982_a6_lowerTerm k := by
    exact Finset.sum_le_sum (fun k _ => putnam_1982_a6_pos_add_neg_le_lower k)
  have hparts :
      (∑ k ∈ Finset.Icc 1 N,
          (putnam_1982_a6_posTerm k + putnam_1982_a6_negTerm k)) =
        (∑ k ∈ Finset.Icc 1 N, putnam_1982_a6_posTerm k) +
          ∑ k ∈ Finset.Icc 1 N, putnam_1982_a6_negTerm k := by
    rw [Finset.sum_add_distrib]
  have hneg := putnam_1982_a6_neg_sum_ge N
  have hlow := putnam_1982_a6_sum_rearr_ge_lower N
  rw [hparts] at hdecomp
  linarith

private lemma putnam_1982_a6_pow_add_three (R : ℕ) :
    2 ^ (R + 3) = 8 * 2 ^ R := by
  rw [pow_add]
  norm_num
  ring

private lemma putnam_1982_a6_ll_pow_le {R M : ℕ} (hMR : M ≤ 2 ^ R) :
    putnam_1982_a6_ll (2 ^ (M + 2)) ≤ R + 3 := by
  rw [putnam_1982_a6_ll]
  have hlog1 : Nat.log 2 (2 ^ (M + 2) + 1) ≤ M + 2 := by
    have hlt : 2 ^ (M + 2) + 1 < 2 ^ (M + 3) := by
      have hone : 1 < 2 ^ (M + 2) :=
        Nat.one_lt_pow (by omega) (by norm_num : 1 < 2)
      calc
        2 ^ (M + 2) + 1 < 2 ^ (M + 2) + 2 ^ (M + 2) :=
          Nat.add_lt_add_left hone _
        _ = 2 ^ (M + 3) := by
          conv_rhs => rw [show M + 3 = M + 2 + 1 by omega, pow_succ]
          omega
    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow' (by omega) hlt)
  have hinner_lt :
      Nat.log 2 (2 ^ (M + 2) + 1) + 1 < 2 ^ (R + 3) := by
    have hpowpos : 1 ≤ 2 ^ R := Nat.one_le_two_pow
    have hle4 : M + 3 ≤ 4 * 2 ^ R := by nlinarith
    have hlt8 : 4 * 2 ^ R < 8 * 2 ^ R := by nlinarith
    have hMlt : M + 3 < 2 ^ (R + 3) := by
      rw [putnam_1982_a6_pow_add_three R]
      exact hle4.trans_lt hlt8
    exact lt_of_le_of_lt (Nat.succ_le_succ hlog1) hMlt
  have hlog2 : Nat.log 2 (Nat.log 2 (2 ^ (M + 2) + 1) + 1) < R + 3 :=
    Nat.log_lt_of_lt_pow' (by omega) hinner_lt
  omega

private lemma putnam_1982_a6_c_pow_lower {R M : ℕ}
    (hMR : M ≤ 2 ^ R) :
    (((2 ^ (M + 3) * (R + 3) : ℕ) : ℝ)⁻¹) ≤
      putnam_1982_a6_c (2 ^ (M + 2)) := by
  rw [putnam_1982_a6_c, putnam_1982_a6_d]
  have hll : putnam_1982_a6_ll (2 ^ (M + 2)) ≤ R + 3 :=
    putnam_1982_a6_ll_pow_le hMR
  have hpow : 2 ^ (M + 2) + 1 ≤ 2 ^ (M + 3) := by
    have hlt : 2 ^ (M + 2) + 1 < 2 ^ (M + 3) := by
      have hone : 1 < 2 ^ (M + 2) :=
        Nat.one_lt_pow (by omega) (by norm_num : 1 < 2)
      calc
        2 ^ (M + 2) + 1 < 2 ^ (M + 2) + 2 ^ (M + 2) :=
          Nat.add_lt_add_left hone _
        _ = 2 ^ (M + 3) := by
          conv_rhs => rw [show M + 3 = M + 2 + 1 by omega, pow_succ]
          omega
    exact hlt.le
  have hden_nat :
      (2 ^ (M + 2) + 1) * putnam_1982_a6_ll (2 ^ (M + 2)) ≤
        2 ^ (M + 3) * (R + 3) :=
    Nat.mul_le_mul hpow hll
  have hden :
      (((2 ^ (M + 2) + 1) * putnam_1982_a6_ll (2 ^ (M + 2)) : ℕ) : ℝ) ≤
        ((2 ^ (M + 3) * (R + 3) : ℕ) : ℝ) := by
    exact_mod_cast hden_nat
  have hsmall_pos :
      (0 : ℝ) < (((2 ^ (M + 2) + 1) *
        putnam_1982_a6_ll (2 ^ (M + 2)) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by positivity) (putnam_1982_a6_ll_pos _)
  have hbig_pos : (0 : ℝ) < ((2 ^ (M + 3) * (R + 3) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by positivity) (by omega)
  exact (inv_le_inv₀ hbig_pos hsmall_pos).2 hden

private def putnam_1982_a6_shellPairs (R : ℕ) : Finset (Σ _M : ℕ, ℕ) :=
  (Finset.Icc 2 (2 ^ R)).sigma fun M => Finset.range (2 ^ (M - 2))

private def putnam_1982_a6_shellK (p : Σ _M : ℕ, ℕ) : ℕ :=
  2 ^ p.1 + 2 * p.2 + 1

private lemma putnam_1982_a6_shell_mem {R : ℕ} {p : Σ _M : ℕ, ℕ}
    (hp : p ∈ putnam_1982_a6_shellPairs R) :
    2 ≤ p.1 ∧ p.1 ≤ 2 ^ R ∧ p.2 < 2 ^ (p.1 - 2) := by
  rw [putnam_1982_a6_shellPairs] at hp
  simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2⟩

private lemma putnam_1982_a6_shellK_odd {R : ℕ} {p : Σ _M : ℕ, ℕ}
    (hp : p ∈ putnam_1982_a6_shellPairs R) :
    Odd (putnam_1982_a6_shellK p) := by
  rcases putnam_1982_a6_shell_mem hp with ⟨hM2, _hMR, _hj⟩
  refine ⟨2 ^ (p.1 - 1) + p.2, ?_⟩
  rw [putnam_1982_a6_shellK]
  have hpow : 2 ^ p.1 = 2 * 2 ^ (p.1 - 1) := by
    conv_lhs => rw [show p.1 = p.1 - 1 + 1 by omega, pow_succ]
    omega
  rw [hpow]
  omega

private lemma putnam_1982_a6_shellK_bounds {R : ℕ} {p : Σ _M : ℕ, ℕ}
    (hp : p ∈ putnam_1982_a6_shellPairs R) :
    2 ^ p.1 < putnam_1982_a6_shellK p ∧
      putnam_1982_a6_shellK p < 2 ^ (p.1 + 1) := by
  rcases putnam_1982_a6_shell_mem hp with ⟨hM2, _hMR, hj⟩
  constructor
  · rw [putnam_1982_a6_shellK]
    omega
  · rw [putnam_1982_a6_shellK]
    have hj2 : 2 * p.2 < 2 * 2 ^ (p.1 - 2) := by
      exact Nat.mul_lt_mul_of_pos_left hj (by norm_num)
    have hpow1 : 2 ^ (p.1 - 1) = 2 * 2 ^ (p.1 - 2) := by
      conv_lhs => rw [show p.1 - 1 = p.1 - 2 + 1 by omega, pow_succ]
      omega
    have hpowM : 2 ^ p.1 = 2 * 2 ^ (p.1 - 1) := by
      conv_lhs => rw [show p.1 = p.1 - 1 + 1 by omega, pow_succ]
      omega
    have hpowS : 2 ^ (p.1 + 1) = 2 * 2 ^ p.1 := by
      rw [pow_succ]
      omega
    have hpos : 1 ≤ 2 ^ (p.1 - 1) := Nat.one_le_two_pow
    nlinarith

private lemma putnam_1982_a6_shellK_le_cutoff {R : ℕ} {p : Σ _M : ℕ, ℕ}
    (hp : p ∈ putnam_1982_a6_shellPairs R) :
    putnam_1982_a6_shellK p ≤ 2 ^ (2 ^ R + 1) := by
  rcases putnam_1982_a6_shell_mem hp with ⟨_hM2, hMR, _hj⟩
  have hlt := (putnam_1982_a6_shellK_bounds hp).2
  have hpow_le : 2 ^ (p.1 + 1) ≤ 2 ^ (2 ^ R + 1) :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
  exact hlt.le.trans hpow_le

private lemma putnam_1982_a6_shellK_injOn (R : ℕ) :
    Set.InjOn putnam_1982_a6_shellK (putnam_1982_a6_shellPairs R : Set (Σ _M : ℕ, ℕ)) := by
  intro p hp q hq heq
  have hp_bounds := putnam_1982_a6_shellK_bounds hp
  have hq_bounds := putnam_1982_a6_shellK_bounds hq
  have hM_eq : p.1 = q.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow_le : 2 ^ (p.1 + 1) ≤ 2 ^ q.1 :=
        Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
      have : putnam_1982_a6_shellK p < putnam_1982_a6_shellK q :=
        hp_bounds.2.trans_le (hpow_le.trans hq_bounds.1.le)
      omega
    · have hpow_le : 2 ^ (q.1 + 1) ≤ 2 ^ p.1 :=
        Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
      have : putnam_1982_a6_shellK q < putnam_1982_a6_shellK p :=
        hq_bounds.2.trans_le (hpow_le.trans hp_bounds.1.le)
      omega
  rcases p with ⟨M, j⟩
  rcases q with ⟨M', j'⟩
  simp only at hM_eq
  subst M'
  simp [putnam_1982_a6_shellK] at heq ⊢
  omega

private lemma putnam_1982_a6_shell_pos_lower {R : ℕ} {p : Σ _M : ℕ, ℕ}
    (hp : p ∈ putnam_1982_a6_shellPairs R) :
    (((2 ^ (p.1 + 3) * (R + 3) : ℕ) : ℝ)⁻¹) ≤
      putnam_1982_a6_posTerm (putnam_1982_a6_shellK p) := by
  rcases putnam_1982_a6_shell_mem hp with ⟨_hM2, hMR, _hj⟩
  rw [putnam_1982_a6_posTerm]
  simp [putnam_1982_a6_shellK_odd hp]
  have hidx : 2 * putnam_1982_a6_shellK p + 1 ≤ 2 ^ (p.1 + 2) := by
    have hklt := (putnam_1982_a6_shellK_bounds hp).2
    have hpow : 2 ^ (p.1 + 2) = 2 * 2 ^ (p.1 + 1) := by
      rw [show p.1 + 2 = p.1 + 1 + 1 by omega, pow_succ]
      omega
    rw [hpow]
    omega
  have hcmono :
      putnam_1982_a6_c (2 ^ (p.1 + 2)) ≤
        putnam_1982_a6_c (2 * putnam_1982_a6_shellK p + 1) :=
    putnam_1982_a6_c_antitone hidx
  simpa [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using
    (putnam_1982_a6_c_pow_lower hMR).trans hcmono

private lemma putnam_1982_a6_posTerm_nonneg (n : ℕ) :
    0 ≤ putnam_1982_a6_posTerm n := by
  rw [putnam_1982_a6_posTerm]
  by_cases hodd : Odd n
  · simp [hodd, putnam_1982_a6_c_nonneg]
  · simp [hodd]

private lemma putnam_1982_a6_pos_sum_ge_shell_pairs (R : ℕ) :
    (∑ k ∈ Finset.Icc 1 (2 ^ (2 ^ R + 1)), putnam_1982_a6_posTerm k) ≥
      ∑ p ∈ putnam_1982_a6_shellPairs R,
        putnam_1982_a6_posTerm (putnam_1982_a6_shellK p) := by
  classical
  let img := (putnam_1982_a6_shellPairs R).image putnam_1982_a6_shellK
  have hsub : img ⊆ Finset.Icc 1 (2 ^ (2 ^ R + 1)) := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨p, hp, rfl⟩
    simp only [Finset.mem_Icc]
    exact ⟨by
      rw [putnam_1982_a6_shellK]
      exact Nat.succ_le_succ (Nat.zero_le _), putnam_1982_a6_shellK_le_cutoff hp⟩
  have hnonneg :
      ∀ k ∈ Finset.Icc 1 (2 ^ (2 ^ R + 1)), k ∉ img →
        0 ≤ putnam_1982_a6_posTerm k := by
    intro k _hk _hnot
    exact putnam_1982_a6_posTerm_nonneg k
  have himg_le :
      (∑ k ∈ img, putnam_1982_a6_posTerm k) ≤
        ∑ k ∈ Finset.Icc 1 (2 ^ (2 ^ R + 1)), putnam_1982_a6_posTerm k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hsum_image :
      (∑ k ∈ img, putnam_1982_a6_posTerm k) =
        ∑ p ∈ putnam_1982_a6_shellPairs R,
          putnam_1982_a6_posTerm (putnam_1982_a6_shellK p) := by
    dsimp [img]
    exact Finset.sum_image (putnam_1982_a6_shellK_injOn R)
  linarith

private lemma putnam_1982_a6_shell_inner_sum (R M : ℕ) (hM : 2 ≤ M) :
    (∑ _j ∈ Finset.range (2 ^ (M - 2)),
        (((2 ^ (M + 3) * (R + 3) : ℕ) : ℝ)⁻¹)) =
      (32 * ((R : ℝ) + 3))⁻¹ := by
  have hpow_nat : 2 ^ (M + 3) = 32 * 2 ^ (M - 2) := by
    rw [show M + 3 = (M - 2) + 5 by omega, pow_add]
    norm_num
    ring
  have hpow_real : ((2 ^ (M + 3) : ℕ) : ℝ) =
      32 * ((2 ^ (M - 2) : ℕ) : ℝ) := by
    exact_mod_cast hpow_nat
  have hpow_pos : (0 : ℝ) < ((2 ^ (M - 2) : ℕ) : ℝ) := by
    positivity
  have hRpos : (0 : ℝ) < (R : ℝ) + 3 := by positivity
  simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, hpow_real]
  field_simp [hpow_pos.ne', hRpos.ne']

private lemma putnam_1982_a6_shell_pairs_sum_lower (R : ℕ) :
    ((2 ^ R - 1 : ℕ) : ℝ) * (32 * ((R : ℝ) + 3))⁻¹ ≤
      ∑ p ∈ putnam_1982_a6_shellPairs R,
        putnam_1982_a6_posTerm (putnam_1982_a6_shellK p) := by
  classical
  let lower : (Σ _M : ℕ, ℕ) → ℝ :=
    fun p => (((2 ^ (p.1 + 3) * (R + 3) : ℕ) : ℝ)⁻¹)
  have hlower_le :
      (∑ p ∈ putnam_1982_a6_shellPairs R, lower p) ≤
        ∑ p ∈ putnam_1982_a6_shellPairs R,
          putnam_1982_a6_posTerm (putnam_1982_a6_shellK p) := by
    refine Finset.sum_le_sum ?_
    intro p hp
    exact putnam_1982_a6_shell_pos_lower hp
  have hlower_eval :
      (∑ p ∈ putnam_1982_a6_shellPairs R, lower p) =
        ∑ M ∈ Finset.Icc 2 (2 ^ R), (32 * ((R : ℝ) + 3))⁻¹ := by
    rw [putnam_1982_a6_shellPairs, Finset.sum_sigma]
    refine Finset.sum_congr rfl ?_
    intro M hM
    simp only [Finset.mem_Icc] at hM
    simpa [lower] using putnam_1982_a6_shell_inner_sum R M hM.1
  have hcard : (Finset.Icc 2 (2 ^ R)).card = 2 ^ R - 1 := by
    rw [Nat.card_Icc]
    omega
  have hconst :
      (∑ M ∈ Finset.Icc 2 (2 ^ R), (32 * ((R : ℝ) + 3))⁻¹) =
        ((2 ^ R - 1 : ℕ) : ℝ) * (32 * ((R : ℝ) + 3))⁻¹ := by
    simp [Finset.sum_const, nsmul_eq_mul, hcard]
  linarith

private lemma putnam_1982_a6_pow2_count_cutoff_le (R : ℕ) (hR : 1 ≤ R) :
    Nat.count putnam_1982_a6_pow2 (2 ^ (2 ^ R + 1) + 1) ≤ R + 1 := by
  classical
  let S : Finset ℕ := (Finset.range (R + 1)).image (fun k : ℕ => 2 ^ (2 ^ k))
  have hpq :
      ∀ n < 2 ^ (2 ^ R + 1) + 1,
        putnam_1982_a6_pow2 n → n ∈ S := by
    intro n hnlt hn
    rcases hn with ⟨k, rfl⟩
    have hnle : 2 ^ (2 ^ k) ≤ 2 ^ (2 ^ R + 1) := Nat.lt_succ_iff.mp hnlt
    have hexp_le : 2 ^ k ≤ 2 ^ R + 1 :=
      (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 hnle
    have hk_le : k ≤ R := by
      by_contra hknot
      have hk_ge : R + 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_not_ge hknot)
      have hpow_ge : 2 ^ (R + 1) ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by norm_num : 0 < 2) hk_ge
      have hlt_next : 2 ^ R + 1 < 2 ^ (R + 1) := by
        have hone : 1 < 2 ^ R := Nat.one_lt_pow (by omega) (by norm_num : 1 < 2)
        calc
          2 ^ R + 1 < 2 ^ R + 2 ^ R := Nat.add_lt_add_left hone _
          _ = 2 ^ (R + 1) := by
            conv_rhs => rw [pow_succ]
            omega
      omega
    rw [Finset.mem_image]
    exact ⟨k, by simp [hk_le], rfl⟩
  have hcount_mono :
      Nat.count putnam_1982_a6_pow2 (2 ^ (2 ^ R + 1) + 1) ≤
        Nat.count (fun n => n ∈ S) (2 ^ (2 ^ R + 1) + 1) :=
    Nat.count_mono_left hpq
  have hcount_S :
      Nat.count (fun n => n ∈ S) (2 ^ (2 ^ R + 1) + 1) ≤ S.card := by
    rw [Nat.count_eq_card_filter_range]
    exact Finset.card_le_card (by intro n hn; exact (Finset.mem_filter.mp hn).2)
  have hcard_S : S.card ≤ R + 1 := by
    dsimp [S]
    simpa using
      (Finset.card_image_le
        (s := Finset.range (R + 1))
        (f := fun k : ℕ => 2 ^ (2 ^ k)))
  exact hcount_mono.trans (hcount_S.trans hcard_S)

private lemma putnam_1982_a6_rearr_sum_cutoff_lower (R : ℕ) (hR : 1 ≤ R) :
    ((2 ^ R - 1 : ℕ) : ℝ) * (32 * ((R : ℝ) + 3))⁻¹ -
        2 * ((R : ℝ) + 1) ≤
      ∑ k ∈ Finset.Icc 1 (2 ^ (2 ^ R + 1)),
        putnam_1982_a6_x (putnam_1982_a6_rearr k) := by
  have hmain :=
    putnam_1982_a6_sum_rearr_ge_pos_minus_count (2 ^ (2 ^ R + 1))
  have hpos₁ := putnam_1982_a6_pos_sum_ge_shell_pairs R
  have hpos₂ := putnam_1982_a6_shell_pairs_sum_lower R
  have hcount_nat := putnam_1982_a6_pow2_count_cutoff_le R hR
  have hcount :
      (Nat.count putnam_1982_a6_pow2 (2 ^ (2 ^ R + 1) + 1) : ℝ) ≤
        (R : ℝ) + 1 := by
    exact_mod_cast hcount_nat
  linarith

private lemma putnam_1982_a6_pow_dominates_quadratic {R : ℕ} (hR : 20 ≤ R) :
    128 * (R + 3) * (R + 1) + 1 ≤ 2 ^ R := by
  refine Nat.le_induction ?base ?step R hR
  · norm_num
  · intro n hn ih
    rw [pow_succ]
    have hpoly :
        128 * (n + 1 + 3) * (n + 1 + 1) + 1 ≤
          2 * (128 * (n + 3) * (n + 1) + 1) := by
      nlinarith
    nlinarith

private lemma putnam_1982_a6_cutoff_lower_ge_two {R : ℕ} (hR : 20 ≤ R) :
    2 ≤ ((2 ^ R - 1 : ℕ) : ℝ) * (32 * ((R : ℝ) + 3))⁻¹ -
        2 * ((R : ℝ) + 1) := by
  have hdom_nat := putnam_1982_a6_pow_dominates_quadratic hR
  have hdom :
      (128 : ℝ) * ((R : ℝ) + 3) * ((R : ℝ) + 1) ≤ ((2 ^ R - 1 : ℕ) : ℝ) := by
    have hdom' : 128 * (R + 3) * (R + 1) ≤ 2 ^ R - 1 := Nat.le_sub_of_add_le hdom_nat
    exact_mod_cast hdom'
  have hden_pos : (0 : ℝ) < 32 * ((R : ℝ) + 3) := by positivity
  have hfirst :
      4 * ((R : ℝ) + 1) ≤
        ((2 ^ R - 1 : ℕ) : ℝ) * (32 * ((R : ℝ) + 3))⁻¹ := by
    rw [le_mul_inv_iff₀ hden_pos]
    nlinarith
  have hRnonneg : (0 : ℝ) ≤ R := by positivity
  nlinarith

private lemma putnam_1982_a6_rearr_not_tendsto_one :
    ¬ Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,
        putnam_1982_a6_x (putnam_1982_a6_rearr k)) atTop (𝓝 1) := by
  intro hlim
  have hlt_event :
      ∀ᶠ n : ℕ in atTop,
        (∑ k ∈ Finset.Icc 1 n, putnam_1982_a6_x (putnam_1982_a6_rearr k)) < 2 :=
    hlim.eventually_lt_const (by norm_num : (1 : ℝ) < 2)
  rw [eventually_atTop] at hlt_event
  rcases hlt_event with ⟨N, hN⟩
  let R := max 20 N
  have hR20 : 20 ≤ R := le_max_left _ _
  have hR1 : 1 ≤ R := by omega
  let cutoff := 2 ^ (2 ^ R + 1)
  have hNcut : N ≤ cutoff := by
    have hNR : N ≤ R := le_max_right _ _
    have hRpow : R ≤ 2 ^ R := R.lt_two_pow_self.le
    have hexp : R ≤ 2 ^ R + 1 := hRpow.trans (Nat.le_succ _)
    have hpow_le : 2 ^ R ≤ 2 ^ (2 ^ R + 1) :=
      Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp
    exact hNR.trans (hRpow.trans hpow_le)
  have hupper :
      (∑ k ∈ Finset.Icc 1 cutoff, putnam_1982_a6_x (putnam_1982_a6_rearr k)) < 2 :=
    hN cutoff hNcut
  have hlower_main := putnam_1982_a6_rearr_sum_cutoff_lower R hR1
  have hlower_two := putnam_1982_a6_cutoff_lower_ge_two hR20
  have hlower :
      2 ≤ ∑ k ∈ Finset.Icc 1 cutoff, putnam_1982_a6_x (putnam_1982_a6_rearr k) :=
    hlower_two.trans hlower_main
  linarith

private lemma putnam_1982_a6_sum_x (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, putnam_1982_a6_x k)
      = 1 + (-1 : ℝ) ^ (n + 1) * putnam_1982_a6_c n := by
  induction n with
  | zero =>
      norm_num [putnam_1982_a6_x, putnam_1982_a6_y, putnam_1982_a6_c,
        putnam_1982_a6_d, putnam_1982_a6_ll]
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
      unfold putnam_1982_a6_x putnam_1982_a6_y
      have hpred : n + 1 - 1 = n := by omega
      rw [hpred]
      ring_nf

private lemma putnam_1982_a6_sum_x_tendsto_one :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, putnam_1982_a6_x k) atTop (𝓝 1) := by
  have htail :
      Tendsto (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * putnam_1982_a6_c n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) putnam_1982_a6_c_tendsto_zero
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (putnam_1982_a6_c_nonneg n)]
  simpa [putnam_1982_a6_sum_x] using (tendsto_const_nhds.add htail)
/--
Let $b$ be a bijection from the positive integers to the positive integers. Also, let $x_1, x_2, x_3, \dots$ be an infinite sequence of real numbers with the following properties:
\begin{enumerate}
\item
$|x_n|$ is a strictly decreasing function of $n$;
\item
$\lim_{n \rightarrow \infty} |b(n) - n| \cdot |x_n| = 0$;
\item
$\lim_{n \rightarrow \infty}\sum_{k = 1}^{n} x_k = 1$.
\end{enumerate}
Prove or disprove: these conditions imply that $$\lim_{n \rightarrow \infty} \sum_{k = 1}^{n} x_{b(k)} = 1.$$
-/
theorem putnam_1982_a6 :
  (∀ b : ℕ → ℕ,
    ∀ x : ℕ → ℝ,
      BijOn b (Ici 1) (Ici 1) →
      StrictAntiOn (fun n : ℕ => |x n|) (Ici 1) →
      Tendsto (fun n : ℕ => |b n - (n : ℤ)| * |x n|) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, x k) atTop (𝓝 1) →
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, x (b k)) atTop (𝓝 1))
  ↔ putnam_1982_a6_solution :=
by
  constructor
  · intro h
    exact putnam_1982_a6_rearr_not_tendsto_one
      (h putnam_1982_a6_rearr putnam_1982_a6_x
        putnam_1982_a6_rearr_bijOn
        putnam_1982_a6_strictAnti_abs_x
        putnam_1982_a6_displacement_tendsto_zero
        putnam_1982_a6_sum_x_tendsto_one)
  · intro hfalse
    exact False.elim hfalse
