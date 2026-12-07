import Mathlib

open Nat Set Topology Filter

-- {2}
/--
Fix an integer $b \geq 2$. Let $f(1) = 1$, $f(2) = 2$, and for each
$n \geq 3$, define $f(n) = n f(d)$, where $d$ is the number of
base-$b$ digits of $n$. For which values of $b$ does
\[
\sum_{n=1}^\infty \frac{1}{f(n)}
\]
converge?
-/
theorem putnam_2002_a6
(f : ℕ → ℕ → ℝ)
(hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length)
: {b ∈ Ici 2 | ∃ L : ℝ, Tendsto (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, 1/(f b n)) atTop (𝓝 L)} = (({2}) : Set ℕ ) := by
  classical
  let T : ℕ → ℕ → ℝ := fun b B => ∑ n ∈ Finset.Ico 1 B, 1 / f b n
  have hIcc_eq_Ico : ∀ m : ℕ, Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
    intro m
    ext n
    simp [Finset.mem_Icc, Finset.mem_Ico]
  have hpartial : ∀ b m : ℕ,
      (∑ n ∈ Finset.Icc 1 m, 1 / f b n) = T b (m + 1) := by
    intro b m
    dsimp [T]
    rw [hIcc_eq_Ico m]

  have nat_lt_two_pow_pred : ∀ n : ℕ, 3 ≤ n → n < 2 ^ (n - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
        by_cases hn3 : 3 ≤ n
        · have hih := ih hn3
          have hstep : n + 1 ≤ 2 * n := by omega
          have hlt : 2 * n < 2 * 2 ^ (n - 1) :=
            Nat.mul_lt_mul_of_pos_left hih (by norm_num)
          have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
            cases n with
            | zero => omega
            | succ n =>
                rw [Nat.succ_sub_one, Nat.pow_succ']
          have : n + 1 < 2 ^ n := hstep.trans_lt (hlt.trans_eq hpow)
          simpa [Nat.succ_sub_one] using this
        · have hn_eq : n = 2 := by omega
          subst n
          norm_num

  have f_pos : ∀ {b n : ℕ}, 2 ≤ b → 1 ≤ n → 0 < f b n := by
    intro b n hb hn
    induction n using Nat.strong_induction_on generalizing b with
    | ind n ih =>
        by_cases hn1 : n = 1
        · subst n
          rw [(hf b).1]
          norm_num
        by_cases hn2 : n = 2
        · subst n
          rw [(hf b).2.1]
          norm_num
        have hn3 : 3 ≤ n := by omega
        have hb1 : 1 < b := by omega
        have hn_ne : n ≠ 0 := by omega
        have hpow2 : n < 2 ^ (n - 1) := nat_lt_two_pow_pred n hn3
        have hpowle : 2 ^ (n - 1) ≤ b ^ (n - 1) := Nat.pow_le_pow_left hb (n - 1)
        have hpow : n < b ^ (n - 1) := hpow2.trans_le hpowle
        have hlen_le : (Nat.digits b n).length ≤ n - 1 :=
          (Nat.digits_length_le_iff hb1 n).2 hpow
        have hlen_lt : (Nat.digits b n).length < n := by omega
        have hlen_pos : 0 < (Nat.digits b n).length := by
          rw [List.length_pos_iff]
          exact (Nat.digits_ne_nil_iff_ne_zero).2 hn_ne
        have hrec := (hf b).2.2 n ((Set.mem_Ici).2 hn3)
        rw [hrec]
        exact mul_pos
          (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hn3))
          (ih (Nat.digits b n).length hlen_lt hb (Nat.succ_le_iff.mpr hlen_pos))

  have term_nonneg : ∀ {b n : ℕ}, 2 ≤ b → 1 ≤ n → 0 ≤ 1 / f b n := by
    intro b n hb hn
    exact one_div_nonneg.mpr (le_of_lt (f_pos hb hn))

  have T_mono : ∀ {b : ℕ}, 2 ≤ b → Monotone (T b) := by
    intro b hb B C hBC
    dsimp [T]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hBC) ?_
    intro n hnC _hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hnC).1
    exact term_nonneg hb hn1

  have T_nonneg : ∀ {b B : ℕ}, 2 ≤ b → 0 ≤ T b B := by
    intro b B hb
    dsimp [T]
    refine Finset.sum_nonneg ?_
    intro n hn
    exact term_nonneg hb (Finset.mem_Ico.mp hn).1

  have T_split : ∀ {b B C : ℕ}, 1 ≤ B → B ≤ C →
      T b C = T b B + ∑ n ∈ Finset.Ico B C, 1 / f b n := by
    intro b B C hB hBC
    dsimp [T]
    have hdisj := Finset.Ico_disjoint_Ico_consecutive (1 : ℕ) B C
    have hunion : Finset.Ico 1 B ∪ Finset.Ico B C = Finset.Ico 1 C :=
      Finset.Ico_union_Ico_eq_Ico hB hBC
    rw [← hunion, Finset.sum_union hdisj]

  have T_step : ∀ {b N : ℕ}, 1 ≤ N → T b (N + 1) = T b N + 1 / f b N := by
    intro b N hN
    rw [T_split (b := b) (B := N) (C := N + 1) hN (Nat.le_succ N)]
    simp

  have digit_len_eq : ∀ {b k n : ℕ}, 2 ≤ b → 1 ≤ k →
      n ∈ Finset.Ico (b ^ (k - 1)) (b ^ k) → (Nat.digits b n).length = k := by
    intro b k n hb hk hn
    have hb1 : 1 < b := by omega
    have hle : (Nat.digits b n).length ≤ k :=
      (Nat.digits_length_le_iff hb1 n).2 (Finset.mem_Ico.mp hn).2
    have hgt : k - 1 < (Nat.digits b n).length :=
      (Nat.lt_digits_length_iff hb1 n).2 (Finset.mem_Ico.mp hn).1
    omega

  have block_factor : ∀ {b k : ℕ}, 2 ≤ b → 3 ≤ k →
      (∑ n ∈ Finset.Ico (b ^ (k - 1)) (b ^ k), 1 / f b n)
        = (∑ n ∈ Finset.Ico (b ^ (k - 1)) (b ^ k), (1 : ℝ) / (n : ℝ)) * (1 / f b k) := by
    intro b k hb hk
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hlen := digit_len_eq hb (by omega : 1 ≤ k) hn
    have hkexp : 2 ≤ k - 1 := by omega
    have h2pow : 2 ^ 2 ≤ 2 ^ (k - 1) :=
      Nat.pow_le_pow_right (by norm_num) hkexp
    have hbpow : 2 ^ (k - 1) ≤ b ^ (k - 1) := Nat.pow_le_pow_left hb (k - 1)
    have hn3 : 3 ≤ n := by
      have hnlow : b ^ (k - 1) ≤ n := (Finset.mem_Ico.mp hn).1
      norm_num at h2pow
      omega
    have hrec := (hf b).2.2 n ((Set.mem_Ici).2 hn3)
    rw [hrec, hlen]
    exact (one_div_mul_one_div (n : ℝ) (f b k)).symm

  have interval_upper : ∀ {a c : ℕ}, 0 < a → 0 < c →
      (∑ n ∈ Finset.Ico (c * a) ((c + 1) * a), (1 : ℝ) / (n : ℝ)) ≤ 1 / (c : ℝ) := by
    intro a c ha hc
    calc
      ∑ n ∈ Finset.Ico (c * a) ((c + 1) * a), (1 : ℝ) / (n : ℝ)
          ≤ ∑ n ∈ Finset.Ico (c * a) ((c + 1) * a), (1 : ℝ) / (c * a : ℕ) := by
            refine Finset.sum_le_sum ?_
            intro n hn
            have hnle : c * a ≤ n := (Finset.mem_Ico.mp hn).1
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hnle)
      _ = ((Finset.Ico (c * a) ((c + 1) * a)).card : ℝ) *
            ((1 : ℝ) / (c * a : ℕ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (a : ℝ) * ((1 : ℝ) / (c * a : ℕ)) := by
            have hcard : (Finset.Ico (c * a) ((c + 1) * a)).card = a := by
              rw [Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
            rw [hcard]
      _ = 1 / (c : ℝ) := by
            have haR : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
            have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hc)
            rw [Nat.cast_mul]
            field_simp [haR, hcR]

  have interval_lower : ∀ {a c : ℕ}, 0 < a → 0 < c →
      1 / ((c + 1 : ℕ) : ℝ) ≤
        ∑ n ∈ Finset.Ico (c * a) ((c + 1) * a), (1 : ℝ) / (n : ℝ) := by
    intro a c ha hc
    calc
      1 / ((c + 1 : ℕ) : ℝ)
          = (a : ℝ) * ((1 : ℝ) / ((c + 1) * a : ℕ)) := by
            have haR : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
            have hc1R : ((c + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            rw [Nat.cast_mul]
            field_simp [haR, hc1R]
      _ = ((Finset.Ico (c * a) ((c + 1) * a)).card : ℝ) *
            ((1 : ℝ) / ((c + 1) * a : ℕ)) := by
            have hcard : (Finset.Ico (c * a) ((c + 1) * a)).card = a := by
              rw [Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
            rw [hcard]
      _ = ∑ n ∈ Finset.Ico (c * a) ((c + 1) * a),
            (1 : ℝ) / ((c + 1) * a : ℕ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.Ico (c * a) ((c + 1) * a), (1 : ℝ) / (n : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro n hn
            have hnlt : n < (c + 1) * a := (Finset.mem_Ico.mp hn).2
            have hnposNat : 0 < n := by
              have hclower : 0 < c * a := Nat.mul_pos hc ha
              exact lt_of_lt_of_le hclower (Finset.mem_Ico.mp hn).1
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Nat.le_of_lt hnlt))

  have equal_partition : ∀ (a M N : ℕ) (g : ℕ → ℝ),
      (∑ n ∈ Finset.Ico (M * a) ((M + N) * a), g n)
        = ∑ r ∈ Finset.range N,
            ∑ n ∈ Finset.Ico ((M + r) * a) ((M + r + 1) * a), g n := by
    intro a M N g
    induction N with
    | zero =>
        simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hle₁ : M * a ≤ (M + N) * a := Nat.mul_le_mul_right a (Nat.le.intro rfl)
        have hle₂ : (M + N) * a ≤ (M + (N + 1)) * a :=
          Nat.mul_le_mul_right a (by omega)
        have hlast : (M + N + 1) * a = (M + (N + 1)) * a := by ring
        rw [hlast]
        rw [← Finset.sum_union
          (Finset.Ico_disjoint_Ico_consecutive (M * a) ((M + N) * a) ((M + (N + 1)) * a))]
        rw [Finset.Ico_union_Ico_eq_Ico hle₁ hle₂]

  have harmonic_two : ∀ {k : ℕ}, 3 ≤ k →
      (∑ n ∈ Finset.Ico ((2 : ℕ) ^ (k - 1)) ((2 : ℕ) ^ k), (1 : ℝ) / (n : ℝ)) ≤ 5 / 6 := by
    intro k hk
    let a := 2 ^ (k - 2)
    have ha : 0 < a := by positivity
    have h2 : 2 * a = 2 ^ (k - 1) := by
      dsimp [a]
      have h : k - 1 = (k - 2) + 1 := by omega
      rw [h, Nat.pow_succ']
    have h4 : (2 + 2) * a = 2 ^ k := by
      dsimp [a]
      have h : k = (k - 2) + 2 := by omega
      rw [h, pow_add]
      norm_num
      ring
    calc
      ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (k - 1)) ((2 : ℕ) ^ k), (1 : ℝ) / (n : ℝ)
          = ∑ n ∈ Finset.Ico (2 * a) ((2 + 2) * a), (1 : ℝ) / (n : ℝ) := by
            rw [← h2, ← h4]
      _ = ∑ r ∈ Finset.range 2,
            ∑ n ∈ Finset.Ico ((2 + r) * a) ((2 + r + 1) * a), (1 : ℝ) / (n : ℝ) := by
            exact equal_partition a 2 2 (fun n => (1 : ℝ) / (n : ℝ))
      _ ≤ 5 / 6 := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
            have hA := interval_upper (a := a) (c := 2) ha (by norm_num)
            have hB := interval_upper (a := a) (c := 3) ha (by norm_num)
            norm_num at hA hB ⊢
            linarith

  have harmonic_three : ∀ {k : ℕ}, 3 ≤ k →
      (21 : ℝ) / 20 ≤ ∑ n ∈ Finset.Ico ((3 : ℕ) ^ (k - 1)) ((3 : ℕ) ^ k), (1 : ℝ) / (n : ℝ) := by
    intro k hk
    let a := 3 ^ (k - 3)
    have ha : 0 < a := by positivity
    have h9 : 9 * a = 3 ^ (k - 1) := by
      dsimp [a]
      have h : k - 1 = (k - 3) + 2 := by omega
      rw [h, pow_add]
      norm_num
      ring
    have h27 : (9 + 18) * a = 3 ^ k := by
      dsimp [a]
      have h : k = (k - 3) + 3 := by omega
      rw [h, pow_add]
      norm_num
      ring
    calc
      (21 : ℝ) / 20 ≤ ∑ r ∈ Finset.range 18,
          (1 : ℝ) / ((9 + r + 1 : ℕ) : ℝ) := by
          norm_num [Finset.sum_range_succ]
      _ ≤ ∑ r ∈ Finset.range 18,
          ∑ n ∈ Finset.Ico ((9 + r) * a) ((9 + r + 1) * a), (1 : ℝ) / (n : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro r _hr
          exact interval_lower (a := a) (c := 9 + r) ha (by omega)
      _ = ∑ n ∈ Finset.Ico (9 * a) ((9 + 18) * a), (1 : ℝ) / (n : ℝ) := by
          exact (equal_partition a 9 18 (fun n => (1 : ℝ) / (n : ℝ))).symm
      _ = ∑ n ∈ Finset.Ico ((3 : ℕ) ^ (k - 1)) ((3 : ℕ) ^ k), (1 : ℝ) / (n : ℝ) := by
          simp [h9, h27]

  have harmonic_ge_four : ∀ {b k : ℕ}, 4 ≤ b → 3 ≤ k →
      (21 : ℝ) / 20 ≤ ∑ n ∈ Finset.Ico (b ^ (k - 1)) (b ^ k), (1 : ℝ) / (n : ℝ) := by
    intro b k hb hk
    let a := b ^ (k - 1)
    have ha : 0 < a := by positivity
    have hsub : Finset.Ico a (4 * a) ⊆ Finset.Ico (b ^ (k - 1)) (b ^ k) := by
      intro n hn
      have hleft : b ^ (k - 1) ≤ n := by simpa [a] using (Finset.mem_Ico.mp hn).1
      have hright4 : n < 4 * a := (Finset.mem_Ico.mp hn).2
      have h4a_le : 4 * a ≤ b * a := Nat.mul_le_mul_right a hb
      have hbpow : b * a = b ^ k := by
        dsimp [a]
        have h : k - 1 + 1 = k := by omega
        rw [← h, Nat.pow_succ']
        rw [show k - 1 + 1 - 1 = k - 1 by omega]
      exact Finset.mem_Ico.mpr ⟨hleft, hright4.trans_le (h4a_le.trans_eq hbpow)⟩
    have hsmall : (21 : ℝ) / 20 ≤ ∑ n ∈ Finset.Ico a (4 * a), (1 : ℝ) / (n : ℝ) := by
      calc
        (21 : ℝ) / 20 ≤ (1 : ℝ) / 2 + 1 / 3 + 1 / 4 := by norm_num
        _ ≤ ∑ r ∈ Finset.range 3,
            ∑ n ∈ Finset.Ico ((1 + r) * a) ((1 + r + 1) * a), (1 : ℝ) / (n : ℝ) := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
            have h1 := interval_lower (a := a) (c := 1) ha (by norm_num)
            have h2 := interval_lower (a := a) (c := 2) ha (by norm_num)
            have h3 := interval_lower (a := a) (c := 3) ha (by norm_num)
            norm_num at h1 h2 h3 ⊢
            linarith
        _ = ∑ n ∈ Finset.Ico (1 * a) ((1 + 3) * a), (1 : ℝ) / (n : ℝ) := by
            exact (equal_partition a 1 3 (fun n => (1 : ℝ) / (n : ℝ))).symm
        _ = ∑ n ∈ Finset.Ico a (4 * a), (1 : ℝ) / (n : ℝ) := by norm_num
    exact hsmall.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (by intro x _hx _hxnot; exact one_div_nonneg.mpr (Nat.cast_nonneg x)))

  have harmonic_lower : ∀ {b k : ℕ}, 3 ≤ b → 3 ≤ k →
      (21 : ℝ) / 20 ≤ ∑ n ∈ Finset.Ico (b ^ (k - 1)) (b ^ k), (1 : ℝ) / (n : ℝ) := by
    intro b k hb hk
    by_cases hb3eq : b = 3
    · subst b
      exact harmonic_three hk
    · exact harmonic_ge_four (b := b) (k := k) (by omega) hk

  have block_upper_two : ∀ {k : ℕ}, 3 ≤ k →
      (∑ n ∈ Finset.Ico (2 ^ (k - 1)) (2 ^ k), 1 / f 2 n)
        ≤ (5 / 6) * (1 / f 2 k) := by
    intro k hk
    rw [block_factor (b := 2) (k := k) (by norm_num) hk]
    exact mul_le_mul_of_nonneg_right (harmonic_two hk)
      (term_nonneg (b := 2) (n := k) (by norm_num) (by omega))

  have block_lower : ∀ {b k : ℕ}, 3 ≤ b → 3 ≤ k →
      (21 / 20 : ℝ) * (1 / f b k)
        ≤ ∑ n ∈ Finset.Ico (b ^ (k - 1)) (b ^ k), 1 / f b n := by
    intro b k hb hk
    rw [block_factor (b := b) (k := k) (by omega) hk]
    exact mul_le_mul_of_nonneg_right (harmonic_lower hb hk)
      (term_nonneg (b := b) (n := k) (by omega) (by omega))

  have base_two_converges :
      ∃ L : ℝ, Tendsto (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, 1 / f 2 n) atTop (𝓝 L) := by
    have hpow_bound_aux : ∀ K : ℕ, 2 ≤ K →
        T 2 (2 ^ K) ≤ T 2 4 + (5 / 6 : ℝ) * T 2 (K + 1) := by
      intro K hK
      induction K with
      | zero => omega
      | succ K ih =>
          by_cases hK2 : 2 ≤ K
          · have hprev := ih hK2
            have hsplitP := T_split (b := 2) (B := 2 ^ K) (C := 2 ^ (K + 1))
              (Nat.one_le_two_pow) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ K))
            have hstepT := T_step (b := 2) (N := K + 1) (by omega)
            have hblock := block_upper_two (k := K + 1) (by omega)
            have hblock' :
                (∑ n ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), 1 / f 2 n)
                  ≤ (5 / 6 : ℝ) * (1 / f 2 (K + 1)) := by
              simpa [Nat.add_sub_cancel_right] using hblock
            rw [hsplitP, hstepT]
            nlinarith
          · have hK_eq : K = 1 := by omega
            subst K
            norm_num
            have hnon : 0 ≤ (5 / 6 : ℝ) * T 2 3 := by
              exact mul_nonneg (by norm_num) (T_nonneg (b := 2) (B := 3) (by norm_num))
            nlinarith
    have hpow_solve : ∀ K : ℕ, 2 ≤ K → T 2 (2 ^ K) ≤ 6 * T 2 4 := by
      intro K hK
      have haux := hpow_bound_aux K hK
      have hKpow : K + 1 ≤ 2 ^ K := by
        have hlt : K + 1 < 2 ^ (K + 1 - 1) := nat_lt_two_pow_pred (K + 1) (by omega)
        simpa [Nat.add_sub_cancel_right] using hlt.le
      have hTK : T 2 (K + 1) ≤ T 2 (2 ^ K) := T_mono (b := 2) (by norm_num) hKpow
      have haux' : T 2 (2 ^ K) ≤ T 2 4 + (5 / 6 : ℝ) * T 2 (2 ^ K) := by
        exact haux.trans (add_le_add_right
          (mul_le_mul_of_nonneg_left hTK (by norm_num : 0 ≤ (5 / 6 : ℝ))) (T 2 4))
      nlinarith
    have hbdd : BddAbove (Set.range (T 2)) := by
      refine ⟨6 * T 2 4, ?_⟩
      rintro x ⟨B, rfl⟩
      have hK : 2 ≤ B + 3 := by omega
      have hBpow : B ≤ 2 ^ (B + 3) := by
        have hlt : B + 3 < 2 ^ (B + 3 - 1) := nat_lt_two_pow_pred (B + 3) (by omega)
        have hle1 : B ≤ B + 3 := by omega
        have hpowle : 2 ^ (B + 3 - 1) ≤ 2 ^ (B + 3) :=
          Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
        exact hle1.trans (hlt.le.trans hpowle)
      exact (T_mono (b := 2) (by norm_num) hBpow).trans (hpow_solve (B + 3) hK)
    refine ⟨⨆ B, T 2 B, ?_⟩
    have hlimT : Tendsto (T 2) atTop (𝓝 (⨆ B, T 2 B)) :=
      tendsto_atTop_ciSup (T_mono (b := 2) (by norm_num)) hbdd
    have hshift : Tendsto (fun m : ℕ => T 2 (m + 1)) atTop (𝓝 (⨆ B, T 2 B)) :=
      hlimT.comp (tendsto_add_atTop_nat 1)
    exact Filter.Tendsto.congr (fun m => (hpartial 2 m).symm) hshift

  have no_converge_of_three_le : ∀ {b : ℕ}, 3 ≤ b →
      ¬ ∃ L : ℝ, Tendsto (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, 1 / f b n) atTop (𝓝 L) := by
    intro b hb3 hconv
    rcases hconv with ⟨L, hLorig⟩
    have hb2 : 2 ≤ b := by omega
    have hshift : Tendsto (fun m : ℕ => T b (m + 1)) atTop (𝓝 L) :=
      Filter.Tendsto.congr (fun m => hpartial b m) hLorig
    have hL : Tendsto (T b) atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).1 hshift
    have finite_lower : ∀ K : ℕ, 3 ≤ K →
        (21 / 20 : ℝ) * (T b (K + 1) - T b 3)
          ≤ T b (b ^ K) - T b (b ^ 2) := by
      intro K hK
      induction K with
      | zero => omega
      | succ K ih =>
          by_cases hK3 : 3 ≤ K
          · have hprev := ih hK3
            have hstepU := T_step (b := b) (N := K + 1) (by omega)
            have hsplitV := T_split (b := b) (B := b ^ K) (C := b ^ (K + 1))
              (Nat.one_le_pow K b (by omega)) (Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_succ K))
            have hblock := block_lower (b := b) (k := K + 1) hb3 (by omega)
            have hblock' :
                (21 / 20 : ℝ) * (1 / f b (K + 1))
                  ≤ ∑ n ∈ Finset.Ico (b ^ K) (b ^ (K + 1)), 1 / f b n := by
              simpa [Nat.add_sub_cancel_right] using hblock
            rw [hstepU, hsplitV]
            nlinarith
          · have hK_eq : K = 2 := by omega
            subst K
            have hstepU := T_step (b := b) (N := 3) (by norm_num)
            have hsplitV := T_split (b := b) (B := b ^ 2) (C := b ^ 3)
              (Nat.one_le_pow 2 b (by omega)) (Nat.pow_le_pow_right (by omega : 0 < b) (by norm_num : 2 ≤ 3))
            have hblock := block_lower (b := b) (k := 3) hb3 (by norm_num)
            rw [hstepU, hsplitV]
            nlinarith
    have hlimUtail : Tendsto (fun K : ℕ => T b (K + 1) - T b 3) atTop (𝓝 (L - T b 3)) := by
      have hshiftT : Tendsto (fun K : ℕ => T b (K + 1)) atTop (𝓝 L) :=
        hL.comp (tendsto_add_atTop_nat 1)
      simpa using hshiftT.sub tendsto_const_nhds
    have hlimU : Tendsto (fun K : ℕ => (21 / 20 : ℝ) * (T b (K + 1) - T b 3)) atTop
        (𝓝 ((21 / 20 : ℝ) * (L - T b 3))) := by
      simpa using tendsto_const_nhds.mul hlimUtail
    have hpow : Tendsto (fun K : ℕ => b ^ K) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < b)
    have hlimV : Tendsto (fun K : ℕ => T b (b ^ K) - T b (b ^ 2)) atTop
        (𝓝 (L - T b (b ^ 2))) := by
      have hsubseq : Tendsto (fun K : ℕ => T b (b ^ K)) atTop (𝓝 L) := hL.comp hpow
      simpa using hsubseq.sub tendsto_const_nhds
    have hlimitineq : (21 / 20 : ℝ) * (L - T b 3) ≤ L - T b (b ^ 2) := by
      refine le_of_tendsto_of_tendsto hlimU hlimV ?_
      exact (eventually_atTop.2 ⟨3, fun K hK => finite_lower K hK⟩)
    have h3_le_b2 : 3 ≤ b ^ 2 := by
      have hb_sq : b * b = b ^ 2 := by ring
      rw [← hb_sq]
      nlinarith [hb3]
    have htail_le : L - T b (b ^ 2) ≤ L - T b 3 :=
      sub_le_sub_left (T_mono hb2 h3_le_b2) L
    have hT4_le_L : T b 4 ≤ L := by
      refine ge_of_tendsto hL ?_
      exact eventually_atTop.2 ⟨4, fun m hm => T_mono hb2 hm⟩
    have hT4 : T b 4 = T b 3 + 1 / f b 3 := T_step (b := b) (N := 3) (by norm_num)
    have hterm3 : 0 < 1 / f b 3 := one_div_pos.mpr (f_pos hb2 (by norm_num))
    have htail_pos : 0 < L - T b 3 := by
      nlinarith
    nlinarith

  ext b
  constructor
  · intro hbmem
    rcases hbmem with ⟨hb2, hconv⟩
    by_cases hb_eq : b = 2
    · simp [hb_eq]
    · have hb3 : 3 ≤ b := by
        have : b ≠ 2 := hb_eq
        have hb2' : 2 ≤ b := by simpa [Set.mem_Ici] using hb2
        omega
      exact False.elim (no_converge_of_three_le hb3 hconv)
  · intro hbmem
    have hb_eq : b = 2 := by simpa using hbmem
    subst b
    constructor
    · exact (Set.mem_Ici).2 (by norm_num)
    · exact base_two_converges
