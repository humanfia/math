import Mathlib

open Set Function Filter Topology Polynomial Real

private lemma putnam_1982_b3_diag_count_low (n k : ℕ) (h2 : 2 ≤ k) (hk : k ≤ n + 1) :
    (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
      (fun x : ℕ × ℕ => x.1 + x.2 = k)).card = k - 1 := by
  classical
  let s : Finset (ℕ × ℕ) := ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
      (fun x : ℕ × ℕ => x.1 + x.2 = k)
  let t : Finset ℕ := Finset.Icc 1 (k - 1)
  have hcard : s.card = t.card := by
    refine Finset.card_bij (fun x hx => x.1) ?_ ?_ ?_
    · intro x hx
      rcases x with ⟨c, d⟩
      simp only [s, t, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx ⊢
      omega
    · intro x hx y hy hxy
      rcases x with ⟨c, d⟩
      rcases y with ⟨e, f⟩
      simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx hy
      simp only at hxy
      ext <;> omega
    · intro c hc
      refine ⟨(c, k - c), ?_, rfl⟩
      simp only [s, t, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc ⊢
      omega
  calc
    (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
      (fun x : ℕ × ℕ => x.1 + x.2 = k)).card = s.card := rfl
    _ = t.card := hcard
    _ = k - 1 := by simp [t]

private lemma putnam_1982_b3_diag_count_high (n k : ℕ) (hklo : n < k) (hkhi : k ≤ 2 * n) :
    (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
      (fun x : ℕ × ℕ => x.1 + x.2 = k)).card = 2 * n + 1 - k := by
  classical
  let s : Finset (ℕ × ℕ) := ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
      (fun x : ℕ × ℕ => x.1 + x.2 = k)
  let t : Finset ℕ := Finset.Icc (k - n) n
  have hcard : s.card = t.card := by
    refine Finset.card_bij (fun x hx => x.1) ?_ ?_ ?_
    · intro x hx
      rcases x with ⟨c, d⟩
      simp only [s, t, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx ⊢
      omega
    · intro x hx y hy hxy
      rcases x with ⟨c, d⟩
      rcases y with ⟨e, f⟩
      simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx hy
      simp only at hxy
      ext <;> omega
    · intro c hc
      refine ⟨(c, k - c), ?_, rfl⟩
      simp only [s, t, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc ⊢
      omega
  calc
    (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
      (fun x : ℕ × ℕ => x.1 + x.2 = k)).card = s.card := rfl
    _ = t.card := hcard
    _ = 2 * n + 1 - k := by
      simp [t]
      omega

private lemma putnam_1982_b3_subtype_ncard_eq_plain (n : ℕ)
    [DecidablePred (fun x : ℕ × ℕ => ∃ m : ℕ, m ^ 2 = x.1 + x.2)] :
    ({x : Finset.Icc 1 n × Finset.Icc 1 n | ∃ m : ℕ, m ^ 2 = x.1 + x.2}.ncard) =
      (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
        (fun x : ℕ × ℕ => ∃ m : ℕ, m ^ 2 = x.1 + x.2)).card := by
  classical
  let S : Finset (Finset.Icc 1 n × Finset.Icc 1 n) :=
    Finset.univ.filter
      (fun x : Finset.Icc 1 n × Finset.Icc 1 n => ∃ m : ℕ, m ^ 2 = x.1 + x.2)
  let T : Finset (ℕ × ℕ) := ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
      (fun x : ℕ × ℕ => ∃ m : ℕ, m ^ 2 = x.1 + x.2)
  have hncard :
      ({x : Finset.Icc 1 n × Finset.Icc 1 n |
          ∃ m : ℕ, m ^ 2 = x.1 + x.2}.ncard) = S.card := by
    rw [Set.ncard_eq_toFinset_card]
    rw [Set.Finite.toFinset_setOf]
  rw [hncard]
  change S.card = T.card
  refine Finset.card_bij (fun x hx => ((x.1 : ℕ), (x.2 : ℕ))) ?_ ?_ ?_
  · intro x hx
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    constructor
    · exact Finset.mem_product.2 ⟨x.1.2, x.2.2⟩
    · simpa using hx
  · intro x hx y hy hxy
    apply Prod.ext
    · exact Subtype.ext (Prod.ext_iff.mp hxy).1
    · exact Subtype.ext (Prod.ext_iff.mp hxy).2
  · intro y hy
    simp only [T, Finset.mem_filter, Finset.mem_product] at hy
    rcases hy with ⟨hyprod, hySquare⟩
    refine ⟨(⟨y.1, hyprod.1⟩, ⟨y.2, hyprod.2⟩), ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using hySquare
    · rfl

private lemma putnam_1982_b3_square_pair_count (n : ℕ)
    [DecidablePred (fun x : ℕ × ℕ => ∃ m : ℕ, m ^ 2 = x.1 + x.2)] :
    (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
      (fun x : ℕ × ℕ => ∃ m : ℕ, m ^ 2 = x.1 + x.2)).card =
      ∑ m ∈ Finset.Icc 2 (Nat.sqrt (2 * n)),
        if m ≤ Nat.sqrt n then m ^ 2 - 1 else 2 * n + 1 - m ^ 2 := by
  classical
  let P : Finset (ℕ × ℕ) := (Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)
  let B : ℕ := Nat.sqrt n
  let C : ℕ := Nat.sqrt (2 * n)
  let T : Finset ℕ := (Finset.Icc 2 C).image (fun m : ℕ => m ^ 2)
  have hfilter : P.filter (fun x : ℕ × ℕ => ∃ m : ℕ, m ^ 2 = x.1 + x.2) =
      P.filter (fun x : ℕ × ℕ => x.1 + x.2 ∈ T) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, m, hm⟩
      have hprod : x.1 ∈ Finset.Icc 1 n ∧ x.2 ∈ Finset.Icc 1 n := by
        simpa [P] using (Finset.mem_product.1 hp)
      rcases hprod with ⟨hc, hd⟩
      have hsum_ge : 2 ≤ x.1 + x.2 := by
        simp only [Finset.mem_Icc] at hc hd
        omega
      have hsum_le : x.1 + x.2 ≤ 2 * n := by
        simp only [Finset.mem_Icc] at hc hd
        omega
      have hm0 : m ≠ 0 := by
        intro h0
        have hzero : m ^ 2 = 0 := by simp [h0]
        rw [hzero] at hm
        omega
      have hm1 : m ≠ 1 := by
        intro h1
        have hone : m ^ 2 = 1 := by simp [h1]
        rw [hone] at hm
        omega
      have hm2 : 2 ≤ m := by omega
      have hmC : m ≤ C := by
        apply (Nat.le_sqrt' (m := m) (n := 2 * n)).2
        rw [hm]
        exact hsum_le
      refine ⟨hp, ?_⟩
      simp only [T, Finset.mem_image, Finset.mem_Icc]
      exact ⟨m, ⟨hm2, hmC⟩, hm⟩
    · rintro ⟨hp, hT⟩
      simp only [T, Finset.mem_image, Finset.mem_Icc] at hT
      rcases hT with ⟨m, hmI, hm⟩
      exact ⟨hp, m, hm⟩
  calc
    (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
      (fun x : ℕ × ℕ => ∃ m : ℕ, m ^ 2 = x.1 + x.2)).card =
        (P.filter (fun x : ℕ × ℕ => ∃ m : ℕ, m ^ 2 = x.1 + x.2)).card := rfl
    _ = (P.filter (fun x : ℕ × ℕ => x.1 + x.2 ∈ T)).card := by rw [hfilter]
    _ = ∑ k ∈ T, (P.filter (fun x : ℕ × ℕ => x.1 + x.2 = k)).card := by
      exact (Finset.sum_card_fiberwise_eq_card_filter P T
        (fun x : ℕ × ℕ => x.1 + x.2)).symm
    _ = ∑ m ∈ Finset.Icc 2 C,
        (P.filter (fun x : ℕ × ℕ => x.1 + x.2 = m ^ 2)).card := by
      dsimp [T]
      rw [Finset.sum_image]
      intro a ha b hb hab
      exact Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) hab
    _ = ∑ m ∈ Finset.Icc 2 C,
        if m ≤ B then m ^ 2 - 1 else 2 * n + 1 - m ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro m hm
      simp only [Finset.mem_Icc] at hm
      by_cases hmB : m ≤ B
      · rw [if_pos hmB]
        have hm2sq : 2 ≤ m ^ 2 :=
          le_trans hm.1 (by simpa [Nat.pow_two] using Nat.le_mul_self m)
        have hsqn : m ^ 2 ≤ n := (Nat.le_sqrt' (m := m) (n := n)).1 hmB
        exact putnam_1982_b3_diag_count_low n (m ^ 2) hm2sq
          (le_trans hsqn (Nat.le_succ n))
      · rw [if_neg hmB]
        have hnlt : n < m ^ 2 :=
          (Nat.sqrt_lt' (m := n) (n := m)).1 (lt_of_not_ge hmB)
        have hsqle : m ^ 2 ≤ 2 * n :=
          (Nat.le_sqrt' (m := m) (n := 2 * n)).1 hm.2
        exact putnam_1982_b3_diag_count_high n (m ^ 2) hnlt hsqle

private lemma putnam_1982_b3_sum_Icc_two_sq_sub_one_real (B : ℕ) :
    (∑ m ∈ Finset.Icc 2 B, ((m : ℝ) ^ 2 - 1)) =
      (B : ℝ) * (B + 1) * (2 * B + 1) / 6 - B := by
  induction B with
  | zero => norm_num
  | succ B ih =>
      by_cases h : 2 ≤ B + 1
      · rw [Finset.sum_Icc_succ_top h]
        rw [ih]
        norm_num
        ring
      · have hB : B = 0 := by omega
        subst B
        norm_num

private lemma putnam_1982_b3_sum_Icc_succ_high_real (B C n : ℕ) (hBC : B ≤ C) :
    (∑ i ∈ Finset.Icc (B + 1) C,
        (((2 * n + 1 : ℕ) : ℝ) - ((i : ℝ) ^ 2))) =
      ((C : ℝ) - (B : ℝ)) * ((2 * n + 1 : ℕ) : ℝ) -
        (((C : ℝ) * ((C : ℝ) + 1) * (2 * (C : ℝ) + 1) / 6) -
          ((B : ℝ) * ((B : ℝ) + 1) * (2 * (B : ℝ) + 1) / 6)) := by
  induction C with
  | zero =>
      have hB : B = 0 := by omega
      subst B
      norm_num
  | succ C ih =>
      by_cases hBCprev : B ≤ C
      · rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ hBCprev)]
        rw [ih hBCprev]
        norm_num
        ring
      · have hB : B = C + 1 := by omega
        subst B
        simp

private lemma putnam_1982_b3_square_count_closed_real (n : ℕ) (hn : 1 ≤ n)
    [DecidablePred (fun x : ℕ × ℕ => ∃ m : ℕ, m ^ 2 = x.1 + x.2)] :
    (({x : Finset.Icc 1 n × Finset.Icc 1 n |
        ∃ m : ℕ, m ^ 2 = x.1 + x.2}.ncard : ℝ)) =
      let B : ℝ := Nat.sqrt n
      let C : ℝ := Nat.sqrt (2 * n)
      (B * (B + 1) * (2 * B + 1) / 6 - B) +
        ((C - B) * ((2 * n + 1 : ℕ) : ℝ) -
          (C * (C + 1) * (2 * C + 1) / 6 -
            B * (B + 1) * (2 * B + 1) / 6)) := by
  classical
  let Bn : ℕ := Nat.sqrt n
  let Cn : ℕ := Nat.sqrt (2 * n)
  have hBC : Bn ≤ Cn := by
    apply Nat.sqrt_le_sqrt
    omega
  have hBpos : 1 ≤ Bn := by
    exact Nat.succ_le_iff.mpr ((Nat.sqrt_pos).2 (by omega))
  have hsplit :
      (∑ m ∈ Finset.Icc 2 Cn,
        if m ≤ Bn then m ^ 2 - 1 else 2 * n + 1 - m ^ 2) =
        (∑ m ∈ Finset.Icc 2 Bn, (m ^ 2 - 1)) +
          ∑ m ∈ Finset.Icc (Bn + 1) Cn, (2 * n + 1 - m ^ 2) := by
    rw [Finset.sum_ite]
    have hfilter₁ : (Finset.Icc 2 Cn).filter (fun m => m ≤ Bn) = Finset.Icc 2 Bn := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    have hfilter₂ : (Finset.Icc 2 Cn).filter (fun m => ¬m ≤ Bn) =
        Finset.Icc (Bn + 1) Cn := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, not_le]
      omega
    rw [hfilter₁, hfilter₂]
  have hcast₁ :
      ((Finset.sum (Finset.Icc 2 Bn) (fun m => m ^ 2 - 1) : ℕ) : ℝ) =
        ∑ m ∈ Finset.Icc 2 Bn, ((m : ℝ) ^ 2 - 1) := by
    calc
      ((Finset.sum (Finset.Icc 2 Bn) (fun m => m ^ 2 - 1) : ℕ) : ℝ) =
          ∑ m ∈ Finset.Icc 2 Bn, ((m ^ 2 - 1 : ℕ) : ℝ) := by
        exact Nat.cast_sum (R := ℝ) (Finset.Icc 2 Bn) (fun m => m ^ 2 - 1)
      _ = ∑ m ∈ Finset.Icc 2 Bn, ((m : ℝ) ^ 2 - 1) := by
        refine Finset.sum_congr rfl ?_
        intro m hm
        have hmge : 2 ≤ m := (Finset.mem_Icc.1 hm).1
        have hle : 1 ≤ m ^ 2 := le_trans (by norm_num : 1 ≤ 2)
          (le_trans hmge (by simpa [Nat.pow_two] using Nat.le_mul_self m))
        rw [Nat.cast_sub hle]
        norm_num
  have hcast₂ :
      ((Finset.sum (Finset.Icc (Bn + 1) Cn)
        (fun m => 2 * n + 1 - m ^ 2) : ℕ) : ℝ) =
        ∑ m ∈ Finset.Icc (Bn + 1) Cn,
          (((2 * n + 1 : ℕ) : ℝ) - ((m : ℝ) ^ 2)) := by
    calc
      ((Finset.sum (Finset.Icc (Bn + 1) Cn)
        (fun m => 2 * n + 1 - m ^ 2) : ℕ) : ℝ) =
          ∑ m ∈ Finset.Icc (Bn + 1) Cn, (((2 * n + 1 - m ^ 2 : ℕ)) : ℝ) := by
        exact Nat.cast_sum (R := ℝ) (Finset.Icc (Bn + 1) Cn)
          (fun m => 2 * n + 1 - m ^ 2)
      _ = ∑ m ∈ Finset.Icc (Bn + 1) Cn,
          (((2 * n + 1 : ℕ) : ℝ) - ((m : ℝ) ^ 2)) := by
        refine Finset.sum_congr rfl ?_
        intro m hm
        have hmC : m ≤ Cn := (Finset.mem_Icc.1 hm).2
        have hsqle : m ^ 2 ≤ 2 * n + 1 :=
          le_trans ((Nat.le_sqrt' (m := m) (n := 2 * n)).1 hmC) (Nat.le_succ _)
        rw [Nat.cast_sub hsqle]
        norm_num
  have hcount := (putnam_1982_b3_subtype_ncard_eq_plain n).trans
    (putnam_1982_b3_square_pair_count n)
  rw [hcount, hsplit, Nat.cast_add]
  change ((Finset.sum (Finset.Icc 2 Bn) (fun m => m ^ 2 - 1) : ℕ) : ℝ) +
      ((Finset.sum (Finset.Icc (Bn + 1) Cn)
        (fun m => 2 * n + 1 - m ^ 2) : ℕ) : ℝ) =
    let B : ℝ := Nat.sqrt n
    let C : ℝ := Nat.sqrt (2 * n)
    (B * (B + 1) * (2 * B + 1) / 6 - B) +
      ((C - B) * ((2 * n + 1 : ℕ) : ℝ) -
        (C * (C + 1) * (2 * C + 1) / 6 -
          B * (B + 1) * (2 * B + 1) / 6))
  rw [hcast₁, hcast₂,
    putnam_1982_b3_sum_Icc_two_sq_sub_one_real,
    putnam_1982_b3_sum_Icc_succ_high_real Bn Cn n hBC]

private lemma putnam_1982_b3_tendsto_nat_sqrt_div_sqrt :
    Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
  have hsqrt_atTop : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlower : Tendsto (fun n : ℕ => (1 : ℝ) - (Real.sqrt (n : ℝ))⁻¹) atTop
      (𝓝 (1 - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp hsqrt_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlower)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [le_div_iff₀ hspos]
    have hsne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hspos
    have hmul : (1 - (Real.sqrt (n : ℝ))⁻¹) * Real.sqrt (n : ℝ) =
        Real.sqrt (n : ℝ) - 1 := by
      field_simp [hsne]
    rw [hmul]
    linarith [Real.real_sqrt_lt_nat_sqrt_succ (a := n)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    exact (div_le_one hspos).2 (Real.nat_sqrt_le_real_sqrt (a := n))

private lemma putnam_1982_b3_tendsto_nat_sqrt_two_mul_div_sqrt :
    Tendsto (fun n : ℕ => (Nat.sqrt (2 * n) : ℝ) / Real.sqrt (n : ℝ)) atTop
      (𝓝 (Real.sqrt 2)) := by
  have hsqrt_atTop : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_atTop
  have hlower : Tendsto (fun n : ℕ => Real.sqrt 2 - (Real.sqrt (n : ℝ))⁻¹) atTop
      (𝓝 (Real.sqrt 2 - 0)) :=
    (tendsto_const_nhds (x := Real.sqrt 2)).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlower)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hsne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hspos
    have hsqrt_mul : Real.sqrt ((2 * n : ℕ) : ℝ) =
        Real.sqrt 2 * Real.sqrt (n : ℝ) := by
      rw [show ((2 * n : ℕ) : ℝ) = (2 : ℝ) * (n : ℝ) by norm_num]
      rw [Real.sqrt_mul (by norm_num) (n : ℝ)]
    rw [le_div_iff₀ hspos]
    have hmul : (Real.sqrt 2 - (Real.sqrt (n : ℝ))⁻¹) * Real.sqrt (n : ℝ) =
        Real.sqrt 2 * Real.sqrt (n : ℝ) - 1 := by
      field_simp [hsne]
    rw [hmul]
    rw [← hsqrt_mul]
    linarith [Real.real_sqrt_lt_nat_sqrt_succ (a := 2 * n)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hsqrt_mul : Real.sqrt ((2 * n : ℕ) : ℝ) =
        Real.sqrt 2 * Real.sqrt (n : ℝ) := by
      rw [show ((2 * n : ℕ) : ℝ) = (2 : ℝ) * (n : ℝ) by norm_num]
      rw [Real.sqrt_mul (by norm_num) (n : ℝ)]
    rw [div_le_iff₀ hspos]
    rw [← hsqrt_mul]
    exact Real.nat_sqrt_le_real_sqrt (a := 2 * n)

private lemma putnam_1982_b3_closed_form_tendsto :
    Tendsto (fun n : ℕ =>
      let B : ℝ := Nat.sqrt n
      let C : ℝ := Nat.sqrt (2 * n)
      let N : ℝ := n
      let R : ℝ := Real.sqrt (n : ℝ)
      ((B * (B + 1) * (2 * B + 1) / 6 - B) +
        ((C - B) * ((2 * n + 1 : ℕ) : ℝ) -
          (C * (C + 1) * (2 * C + 1) / 6 -
            B * (B + 1) * (2 * B + 1) / 6))) / (N * R)) atTop
      (𝓝 (4 / 3 * (Real.sqrt 2 - 1))) := by
  let b : ℕ → ℝ := fun n => (Nat.sqrt n : ℝ) / Real.sqrt (n : ℝ)
  let c : ℕ → ℝ := fun n => (Nat.sqrt (2 * n) : ℝ) / Real.sqrt (n : ℝ)
  let r : ℕ → ℝ := fun n => (Real.sqrt (n : ℝ))⁻¹
  let q : ℕ → ℝ := fun n => ((n : ℝ))⁻¹
  have hb : Tendsto b atTop (𝓝 1) := by
    simpa [b] using putnam_1982_b3_tendsto_nat_sqrt_div_sqrt
  have hc : Tendsto c atTop (𝓝 (Real.sqrt 2)) := by
    simpa [c] using putnam_1982_b3_tendsto_nat_sqrt_two_mul_div_sqrt
  have hsqrt_atTop : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hr : Tendsto r atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp hsqrt_atTop
  have hq : Tendsto q atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hH : Tendsto (fun n : ℕ =>
      (2 / 3 : ℝ) * (b n) ^ 3 - (1 / 3 : ℝ) * (c n) ^ 3 + 2 * (c n - b n) +
        (b n) ^ 2 * r n - (1 / 2 : ℝ) * (c n) ^ 2 * r n -
        (5 / 3 : ℝ) * b n * q n + (5 / 6 : ℝ) * c n * q n) atTop
      (𝓝 (4 / 3 * (Real.sqrt 2 - 1))) := by
    have hlim := (((((hb.pow 3).const_mul (2 / 3 : ℝ)).sub
      ((hc.pow 3).const_mul (1 / 3 : ℝ))).add ((hc.sub hb).const_mul (2 : ℝ))).add
      (((hb.pow 2).mul hr).sub (((hc.pow 2).const_mul (1 / 2 : ℝ)).mul hr))).add
      ((((hb.const_mul (5 / 3 : ℝ)).mul hq).neg).add
        (((hc.const_mul (5 / 6 : ℝ)).mul hq)))
    convert hlim using 1
    · ext n
      simp [b, c]
      ring_nf
    · have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      rw [show (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 by
        rw [pow_succ, hs2]]
      ring_nf
  refine hH.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  have hsne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hspos
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  dsimp [b, c, r, q]
  field_simp [hnne, hsne]
  rw [hsq]
  norm_num
  ring_nf

-- 4/3 * (Real.sqrt 2 - 1)
/--
Let $p_n$ denote the probability that $c + d$ will be a perfect square if $c$ and $d$ are selected independently and uniformly at random from $\{1, 2, 3, \dots, n\}$. Express $\lim_{n \rightarrow \infty} p_n \sqrt{n}$ in the form $r(\sqrt{s} - t)$ for integers $s$ and $t$ and rational $r$.
-/
theorem putnam_1982_b3
(p : ℕ → ℝ)
(hp : p = fun n : ℕ => ({(c, d) : Finset.Icc 1 n × Finset.Icc 1 n | ∃ m : ℕ, m^2 = c + d}.ncard : ℝ) / n^2)
: Tendsto (fun n : ℕ => p n * Real.sqrt n) atTop (𝓝 ((4/3 * (Real.sqrt 2 - 1)) : ℝ )) := by
  classical
  refine putnam_1982_b3_closed_form_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp_n : p n =
      (({(c, d) : Finset.Icc 1 n × Finset.Icc 1 n |
        ∃ m : ℕ, m ^ 2 = c + d}.ncard : ℝ) / (n : ℝ) ^ 2) := by
    simpa using congrFun hp n
  rw [hp_n]
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  have hsne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hspos
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  rw [putnam_1982_b3_square_count_closed_real n hn]
  dsimp
  field_simp [hnne, hsne]
  rw [hsq]
