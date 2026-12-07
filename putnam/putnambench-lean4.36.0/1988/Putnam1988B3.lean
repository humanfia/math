import Mathlib

open Set Filter Topology

noncomputable abbrev putnam_1988_b3_solution : ℝ := (1 + Real.sqrt 3) / 2
-- (1 + Real.sqrt 3) / 2
/--
For every $n$ in the set $N=\{1,2,\dots\}$ of positive integers, let $r_n$ be the minimum value of $|c-d \sqrt{3}|$ for all nonnegative integers $c$ and $d$ with $c+d=n$. Find, with proof, the smallest positive real number $g$ with $r_n \leq g$ for all $n \in N$.
-/
theorem putnam_1988_b3
    (r : ℤ → ℝ)
    (hr : ∀ n ≥ 1,
      (∃ c d : ℤ,
        (c ≥ 0 ∧ d ≥ 0) ∧
        c + d = n ∧ r n = |c - d * Real.sqrt 3|) ∧
        (∀ c d : ℤ, (c ≥ 0 ∧ d ≥ 0 ∧ c + d = n) → |c - d * Real.sqrt 3| ≥ r n))
    : IsLeast {g : ℝ | g > 0 ∧ (∀ n : ℤ, n ≥ 1 → r n ≤ g)} putnam_1988_b3_solution :=
by
  rw [putnam_1988_b3_solution]
  set p : ℝ := 1 + Real.sqrt 3 with hp_def
  change IsLeast {g : ℝ | g > 0 ∧ (∀ n : ℤ, n ≥ 1 → r n ≤ g)} (p / 2)
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos_of_pos (by norm_num)
  have hp_pos : 0 < p := by
    rw [hp_def]
    nlinarith
  have hp_ge_two : 2 ≤ p := by
    have hsqrt_sq : (Real.sqrt 3) ^ 2 = 3 := by
      rw [Real.sq_sqrt (by norm_num)]
    have hsqrt_ge_one : 1 ≤ Real.sqrt 3 := by
      nlinarith
    rw [hp_def]
    nlinarith
  letI : Fact (0 < p) := ⟨hp_pos⟩
  have hsqrt_irr : Irrational (Real.sqrt 3) := by
    simpa using (show Nat.Prime 3 by norm_num).irrational_sqrt
  have hp_irr : Irrational p := by
    rw [hp_def]
    simpa [add_comm] using
      (irrational_natCast_add_iff (n := 1) (x := Real.sqrt 3)).2 hsqrt_irr
  have h_one_div_p : Irrational ((1 : ℝ) / p) := by
    simpa using
      (irrational_ratCast_div_iff (q := (1 : ℚ)) (x := p)).2 ⟨by norm_num, hp_irr⟩
  constructor
  · constructor
    · nlinarith
    · intro n hn
      let x : ℝ := (n : ℝ) / p
      let d : ℤ := round x
      let c : ℤ := n - d
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnR_nonneg : 0 ≤ (n : ℝ) := by nlinarith
      have hx_nonneg : 0 ≤ x := by
        dsimp [x]
        exact div_nonneg hnR_nonneg hp_pos.le
      have hd_nonneg : 0 ≤ d := by
        dsimp [d]
        rw [round_eq x]
        exact Int.floor_nonneg.mpr (by nlinarith)
      have hd_round_le : (d : ℝ) ≤ x + 1 / 2 := by
        dsimp [d]
        exact round_le_add_half x
      have hx_add_le : x + 1 / 2 ≤ (n : ℝ) := by
        dsimp [x]
        have hmul : ((n : ℝ) / p + 1 / 2) * p ≤ (n : ℝ) * p := by
          have hrewrite : ((n : ℝ) / p + 1 / 2) * p = (n : ℝ) + p / 2 := by
            field_simp [hp_pos.ne']
          rw [hrewrite]
          nlinarith
        exact le_of_mul_le_mul_right hmul hp_pos
      have hd_le_real : (d : ℝ) ≤ (n : ℝ) := hd_round_le.trans hx_add_le
      have hd_le : d ≤ n := by exact_mod_cast hd_le_real
      have hc_nonneg : 0 ≤ c := by
        dsimp [c]
        exact sub_nonneg.mpr hd_le
      have hsum : c + d = n := by
        dsimp [c]
        omega
      have hround_abs : |x - (d : ℝ)| ≤ 1 / 2 := by
        dsimp [d]
        simpa using abs_sub_round x
      have hscale : (n : ℝ) - (d : ℝ) * p = p * (x - (d : ℝ)) := by
        dsimp [x]
        field_simp [hp_pos.ne']
      have hdist_le : |(n : ℝ) - (d : ℝ) * p| ≤ p / 2 := by
        rw [hscale, abs_mul, abs_of_pos hp_pos]
        nlinarith [mul_le_mul_of_nonneg_left hround_abs hp_pos.le]
      have hval :
          |(c : ℝ) - (d : ℝ) * Real.sqrt 3| = |(n : ℝ) - (d : ℝ) * p| := by
        have hsumR : (c : ℝ) + (d : ℝ) = (n : ℝ) := by exact_mod_cast hsum
        apply congrArg fun t : ℝ => |t|
        rw [← hsumR, hp_def]
        ring
      have hminle : r n ≤ |(c : ℝ) - (d : ℝ) * Real.sqrt 3| :=
        (hr n hn).2 c d ⟨hc_nonneg, hd_nonneg, hsum⟩
      exact hminle.trans (by
        rw [hval]
        exact hdist_le)
  · intro y hy
    by_contra hnot
    have hy_lt : y < p / 2 := not_le.mp hnot
    have hy_pos : 0 < y := hy.1
    let U : Set (AddCircle p) := ((↑) : ℝ → AddCircle p) '' Ioo y (p - y)
    have hUopen : IsOpen U := by
      dsimp [U]
      exact QuotientAddGroup.isOpenMap_coe (Ioo y (p - y)) isOpen_Ioo
    have hUnonempty : U.Nonempty := by
      refine ⟨((p / 2 : ℝ) : AddCircle p), ?_⟩
      refine ⟨(p / 2 : ℝ), ?_, rfl⟩
      constructor <;> linarith
    have hz_dense : DenseRange (fun z : ℤ => z • ((1 : ℝ) : AddCircle p)) :=
      (AddCircle.denseRange_zsmul_coe_iff (a := (1 : ℝ)) (p := p)).2 h_one_div_p
    have hnat_dense : DenseRange (fun N : ℕ => N • ((1 : ℝ) : AddCircle p)) :=
      (denseRange_zsmul_iff_nsmul (G := AddCircle p)
        (x := ((1 : ℝ) : AddCircle p))).1 hz_dense
    obtain ⟨N, hN_U⟩ := hnat_dense.exists_mem_open hUopen hUnonempty
    rcases hN_U with ⟨x, hxIoo, hx_eq⟩
    have hNsmul : N • ((1 : ℝ) : AddCircle p) = ((N : ℝ) : AddCircle p) := by
      rw [← AddCircle.coe_nsmul (p := p) (n := N) (x := (1 : ℝ))]
      norm_num
    have hcircle : ((N : ℝ) : AddCircle p) = (x : AddCircle p) := by
      rw [← hNsmul]
      exact hx_eq.symm
    have hzero : (((N : ℝ) - x : ℝ) : AddCircle p) = 0 := by
      rw [AddCircle.coe_sub, hcircle, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff p).1 hzero
    have hm_real : (m : ℝ) * p = (N : ℝ) - x := by
      simpa [zsmul_eq_mul] using hm
    have hdist : ∀ d : ℤ, y < |(N : ℝ) - (d : ℝ) * p| := by
      intro d
      let k : ℤ := m - d
      have hdecomp : (N : ℝ) - (d : ℝ) * p = x + (k : ℝ) * p := by
        dsimp [k]
        rw [Int.cast_sub]
        linarith
      by_cases hk : 0 ≤ k
      · have hk_nonneg : 0 ≤ (k : ℝ) * p := by
          exact mul_nonneg (by exact_mod_cast hk) hp_pos.le
        have hgt : y < x + (k : ℝ) * p :=
          lt_of_lt_of_le hxIoo.1 (le_add_of_nonneg_right hk_nonneg)
        have hpos_expr : 0 < x + (k : ℝ) * p := lt_trans hy_pos hgt
        rw [hdecomp, abs_of_pos hpos_expr]
        exact hgt
      · have hk_le : k ≤ -1 := by omega
        have hk_real_le : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le
        have hkp_le : (k : ℝ) * p ≤ -p := by
          nlinarith [mul_le_mul_of_nonneg_right hk_real_le hp_pos.le]
        have hlt : x + (k : ℝ) * p < -y := by
          nlinarith [hxIoo.2, hkp_le]
        have hneg : x + (k : ℝ) * p < 0 := by linarith
        rw [hdecomp, abs_of_neg hneg]
        linarith
    have hN_ne_zero : N ≠ 0 := by
      intro hN0
      have : y < 0 := by
        simpa [hN0] using hdist 0
      linarith
    have hN_ge : (N : ℤ) ≥ 1 := by
      have hNgeNat : 1 ≤ N := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hN_ne_zero)
      exact_mod_cast hNgeNat
    obtain ⟨hwit, _hminimal⟩ := hr (N : ℤ) hN_ge
    rcases hwit with ⟨c, d, _hcd_nonneg, hsum, hrN⟩
    have hval :
        |(c : ℝ) - (d : ℝ) * Real.sqrt 3| = |(N : ℝ) - (d : ℝ) * p| := by
      have hsumR : (c : ℝ) + (d : ℝ) = (N : ℝ) := by exact_mod_cast hsum
      apply congrArg fun t : ℝ => |t|
      rw [← hsumR, hp_def]
      ring
    have hgt_r : y < r (N : ℤ) := by
      rw [hrN, hval]
      exact hdist d
    exact (not_le_of_gt hgt_r) (hy.2 (N : ℤ) hN_ge)
