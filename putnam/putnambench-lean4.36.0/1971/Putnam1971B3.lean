import Mathlib

open Set MvPolynomial

/--
If two cars travel around a track at constant speeds of one lap per hour, starting from the same point but at different times, prove that the total amount of time for which the first car has completed exactly twice as many laps as the second is exactly $1$ hour.
-/
theorem putnam_1971_b3
(T : ℝ)
(hT : T > 0)
: MeasureTheory.volume {t : ℝ | t ≥ T ∧ Nat.floor t = 2 * (Nat.floor (t - T))} = 1 :=
by
  let n : ℕ := Nat.floor T
  have hn_le : (n : ℝ) ≤ T := by
    change ((Nat.floor T : ℕ) : ℝ) ≤ T
    exact Nat.floor_le hT.le
  have hT_lt : T < (n : ℝ) + 1 := by
    change T < ((Nat.floor T : ℕ) : ℝ) + 1
    exact Nat.lt_floor_add_one T
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hT_le_two_np1 : T ≤ (((2 * (n + 1) : ℕ) : ℝ)) := by
    norm_num
    linarith
  have hset :
      {t : ℝ | t ≥ T ∧ Nat.floor t = 2 * (Nat.floor (t - T))} =
        Set.Ico (T + (n : ℝ)) (((2 * n + 1 : ℕ) : ℝ)) ∪
          Set.Ico (((2 * (n + 1) : ℕ) : ℝ)) (T + ((n + 1 : ℕ) : ℝ) + 1) := by
    ext t
    constructor
    · intro ht
      rcases ht with ⟨htT, hfloor⟩
      set m : ℕ := Nat.floor (t - T) with hm
      have ht_sub_nonneg : 0 ≤ t - T := sub_nonneg.mpr htT
      have hm_le : (m : ℝ) ≤ t - T := by
        rw [hm]
        exact Nat.floor_le ht_sub_nonneg
      have hm_lt : t - T < (m : ℝ) + 1 := by
        rw [hm]
        exact Nat.lt_floor_add_one (t - T)
      have ht_lower : T + (m : ℝ) ≤ t := by linarith
      have ht_upper : t < T + (m : ℝ) + 1 := by linarith
      have ht_floor : Nat.floor t = 2 * m := by
        simpa [m, hm] using hfloor
      have ht_nonneg : 0 ≤ t := le_trans hT.le htT
      have ht_floor_bounds :
          (((2 * m : ℕ) : ℝ) ≤ t ∧ t < ((2 * m : ℕ) : ℝ) + 1) := by
        simpa using (Nat.floor_eq_iff ht_nonneg).mp ht_floor
      have hm_lt_T_add_one : (m : ℝ) < T + 1 := by
        have : ((2 * m : ℕ) : ℝ) < T + (m : ℝ) + 1 :=
          lt_of_le_of_lt ht_floor_bounds.1 ht_upper
        norm_num at this
        linarith
      have hT_lt_m_add_one : T < (m : ℝ) + 1 := by
        have : T + (m : ℝ) < ((2 * m : ℕ) : ℝ) + 1 :=
          lt_of_le_of_lt ht_lower ht_floor_bounds.2
        norm_num at this
        linarith
      have hm_le_n_add_one : m ≤ n + 1 := by
        have hm_lt_real : (m : ℝ) < (n : ℝ) + 2 := by linarith
        have hm_lt_nat : m < n + 2 := by exact_mod_cast hm_lt_real
        omega
      have hn_le_m : n ≤ m := by
        have hn_lt_real : (n : ℝ) < (m : ℝ) + 1 := by linarith
        have hn_lt_nat : n < m + 1 := by exact_mod_cast hn_lt_real
        omega
      have hm_cases : m = n ∨ m = n + 1 := by omega
      rcases hm_cases with hm_eq | hm_eq
      · left
        constructor
        · simpa [hm_eq] using ht_lower
        · simpa [hm_eq, Nat.cast_add, Nat.cast_mul] using ht_floor_bounds.2
      · right
        constructor
        · simpa [hm_eq, Nat.cast_add, Nat.cast_mul] using ht_floor_bounds.1
        · simpa [hm_eq, Nat.cast_add, Nat.cast_mul, add_assoc] using ht_upper
    · intro ht
      rcases ht with hleft | hright
      · have hT_le_t : T ≤ t := (le_add_of_nonneg_right hn_nonneg).trans hleft.1
        constructor
        · exact hT_le_t
        ·
          have ht_nonneg : 0 ≤ t := hT.le.trans hT_le_t
          have hfloor_t : Nat.floor t = 2 * n := by
            refine (Nat.floor_eq_iff ht_nonneg).mpr ?_
            constructor
            · have hlow : (((2 * n : ℕ) : ℝ) ≤ T + (n : ℝ)) := by
                norm_num
                linarith
              exact hlow.trans hleft.1
            · simpa [Nat.cast_add, Nat.cast_mul] using hleft.2
          have hsub_nonneg : 0 ≤ t - T := sub_nonneg.mpr hT_le_t
          have hfloor_sub : Nat.floor (t - T) = n := by
            refine (Nat.floor_eq_iff hsub_nonneg).mpr ?_
            constructor
            · linarith [hleft.1]
            · have ht_lt : t < (2 : ℝ) * n + 1 := by
                simpa [Nat.cast_add, Nat.cast_mul] using hleft.2
              linarith
          rw [hfloor_t, hfloor_sub]
      · have hT_le_t : T ≤ t := hT_le_two_np1.trans hright.1
        constructor
        · exact hT_le_t
        ·
          have ht_nonneg : 0 ≤ t := hT.le.trans hT_le_t
          have hfloor_t : Nat.floor t = 2 * (n + 1) := by
            refine (Nat.floor_eq_iff ht_nonneg).mpr ?_
            constructor
            · exact hright.1
            · have ht_lt : t < T + ((n + 1 : ℕ) : ℝ) + 1 := hright.2
              have : T + ((n + 1 : ℕ) : ℝ) + 1 <
                  ((2 * (n + 1) : ℕ) : ℝ) + 1 := by
                norm_num
                linarith
              exact ht_lt.trans this
          have hsub_nonneg : 0 ≤ t - T := sub_nonneg.mpr hT_le_t
          have hfloor_sub : Nat.floor (t - T) = n + 1 := by
            refine (Nat.floor_eq_iff hsub_nonneg).mpr ?_
            constructor
            · have hT_le_np1 : T ≤ (n : ℝ) + 1 := hT_lt.le
              have ht_lower : (2 : ℝ) * ((n : ℝ) + 1) ≤ t := by
                simpa [Nat.cast_add, Nat.cast_mul] using hright.1
              norm_num
              linarith [ht_lower, hT_le_np1]
            · have ht_lt : t < T + ((n + 1 : ℕ) : ℝ) + 1 := hright.2
              have ht_sub_lt : t - T < ((n + 1 : ℕ) : ℝ) + 1 := by linarith
              simpa [Nat.cast_add, Nat.cast_one, add_assoc] using ht_sub_lt
          rw [hfloor_t, hfloor_sub]
  rw [hset]
  have hdisj :
      Disjoint (Set.Ico (T + (n : ℝ)) (((2 * n + 1 : ℕ) : ℝ)))
        (Set.Ico (((2 * (n + 1) : ℕ) : ℝ)) (T + ((n + 1 : ℕ) : ℝ) + 1)) := by
    refine Set.disjoint_left.2 ?_
    intro x hx_left hx_right
    have hx_lt : x < (((2 * n + 1 : ℕ) : ℝ)) := hx_left.2
    have hx_ge : (((2 * (n + 1) : ℕ) : ℝ)) ≤ x := hx_right.1
    norm_num at hx_lt hx_ge
    linarith
  rw [MeasureTheory.measure_union hdisj measurableSet_Ico]
  rw [Real.volume_Ico, Real.volume_Ico]
  have hlen1_nonneg : 0 ≤ (((2 * n + 1 : ℕ) : ℝ) - (T + (n : ℝ))) := by
    norm_num
    linarith
  have hlen2_nonneg :
      0 ≤ (T + ((n + 1 : ℕ) : ℝ) + 1 - ((2 * (n + 1) : ℕ) : ℝ)) := by
    norm_num
    linarith
  rw [← ENNReal.ofReal_add hlen1_nonneg hlen2_nonneg]
  have hsum :
      (((2 * n + 1 : ℕ) : ℝ) - (T + (n : ℝ))) +
        (T + ((n + 1 : ℕ) : ℝ) + 1 - ((2 * (n + 1) : ℕ) : ℝ)) = 1 := by
    norm_num
    ring
  rw [hsum]
  exact ENNReal.ofReal_one
