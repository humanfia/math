import Mathlib

open Set Real Filter Topology Polynomial

private lemma putnam_1978_b3_odd_succ (m : ℕ+) :
    (2 * (m + 1) - 1 : ℕ+) = 2 * m + 1 := by
  apply PNat.eq
  rw [PNat.sub_coe]
  have hlt : (1 : ℕ+) < 2 * (m + 1) := by
    rw [← PNat.coe_lt_coe]
    simp [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat]
    have hm : 1 ≤ (m : ℕ) := PNat.pos m
    omega
  rw [if_pos hlt]
  simp [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat]
  omega

private lemma putnam_1978_b3_even_succ (m : ℕ+) :
    (2 * (m + 1) : ℕ+) = 2 * m + 2 := by
  apply PNat.eq
  simp [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat]
  omega

private lemma putnam_1978_b3_two_sub_one : (2 - 1 : ℕ+) = 1 := by decide

private lemma putnam_1978_b3_even2_sub_one (m : ℕ+) : (2 * m + 2 - 1 : ℕ+) = 2 * m + 1 := by
  apply PNat.eq
  rw [PNat.sub_coe]
  have hlt : (1 : ℕ+) < 2 * m + 2 := by
    rw [← PNat.coe_lt_coe]
    simp [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat]
  rw [if_pos hlt]
  simp [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat]

private lemma putnam_1978_b3_even2_add_one (m : ℕ+) : (2 * m + 2 + 1 : ℕ+) = 2 * m + 3 := by
  apply PNat.eq
  simp [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat]

private lemma putnam_1978_b3_nat_even_index (r : ℕ) :
    Nat.succPNat (2 * r) = (2 * Nat.succPNat r - 1 : ℕ+) := by
  apply PNat.eq
  rw [Nat.succPNat_coe, PNat.sub_coe]
  have hlt : (1 : ℕ+) < 2 * Nat.succPNat r := by
    rw [← PNat.coe_lt_coe]
    simp [Nat.succPNat_coe, PNat.mul_coe, PNat.val_ofNat]
    omega
  rw [if_pos hlt]
  simp [Nat.succPNat_coe, PNat.mul_coe, PNat.val_ofNat]
  omega

private lemma putnam_1978_b3_nat_odd_index (r : ℕ) :
    Nat.succPNat (2 * r + 1) = (2 * Nat.succPNat r : ℕ+) := by
  apply PNat.eq
  simp [Nat.succPNat_coe, PNat.mul_coe, PNat.val_ofNat]
  omega

private lemma putnam_1978_b3_nat_odd_succ_index (r : ℕ) :
    Nat.succPNat (2 * r + 2) = (2 * Nat.succPNat r + 1 : ℕ+) := by
  apply PNat.eq
  simp [Nat.succPNat_coe, PNat.mul_coe, PNat.add_coe, PNat.val_ofNat]
  omega

private lemma putnam_1978_b3_pnat_lt_succ (n : ℕ+) : n < n + 1 := by
  exact (PNat.coe_lt_coe n (n + 1)).mp (by simp [PNat.add_coe])

private lemma putnam_1978_b3_pnat_cast_add_one_pos (m : ℕ+) :
    0 < ((m : ℝ) + 1) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast PNat.pos m
  linarith

private lemma putnam_1978_b3_succPNat_natPred (n : ℕ+) :
    Nat.succPNat n.natPred = n := by
  apply PNat.eq
  rw [Nat.succPNat_coe]
  simp

private lemma putnam_1978_b3_pnat_odd_or_even (n : ℕ+) :
    ∃ m : ℕ+, n = 2 * m - 1 ∨ n = 2 * m := by
  rcases Nat.even_or_odd n.natPred with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine ⟨Nat.succPNat r, Or.inl ?_⟩
    apply PNat.eq
    rw [PNat.sub_coe]
    have hlt : (1 : ℕ+) < 2 * Nat.succPNat r := by
      rw [← PNat.coe_lt_coe]
      simp [Nat.succPNat_coe, PNat.mul_coe, PNat.val_ofNat]
      omega
    rw [if_pos hlt]
    have hnval := PNat.natPred_add_one n
    simp [Nat.succPNat_coe, PNat.mul_coe, PNat.val_ofNat]
    omega
  · refine ⟨Nat.succPNat r, Or.inr ?_⟩
    apply PNat.eq
    have hnval := PNat.natPred_add_one n
    simp [Nat.succPNat_coe, PNat.mul_coe, PNat.val_ofNat]
    omega

private lemma putnam_1978_b3_exists_large_factor {y : ℝ} (hy : y < 0) :
    ∃ m : ℕ+, 1 < (((m : ℕ+) : ℝ) + 1) * (-y) := by
  have ypos : 0 < -y := by linarith
  rcases exists_nat_gt (1 / (-y)) with ⟨N, hN⟩
  refine ⟨Nat.succPNat N, ?_⟩
  have hNmul : 1 < (N : ℝ) * (-y) := by
    have hmul := mul_lt_mul_of_pos_right hN ypos
    rw [one_div_mul_cancel (ne_of_gt ypos)] at hmul
    exact hmul
  have hle : (N : ℝ) ≤ ((Nat.succPNat N : ℕ+) : ℝ) + 1 := by
    rw [Nat.succPNat_coe]
    norm_num [Nat.cast_add, Nat.cast_one]
    nlinarith
  have hmul_le := mul_le_mul_of_nonneg_right hle (le_of_lt ypos)
  linarith

private lemma putnam_1978_b3_eval_zero_pair
    (P : ℕ+ → Polynomial ℝ)
    (hP1 : P 1 = 1 + X)
    (hP2 : P 2 = 1 + 2 * X)
    (hPodd : ∀ n, P (2 * n + 1) =
      P (2 * n) + C ((n : ℝ) + 1) * X * P (2 * n - 1))
    (hPeven : ∀ n, P (2 * n + 2) =
      P (2 * n + 1) + C ((n : ℝ) + 1) * X * P (2 * n)) :
    ∀ m : ℕ+, (P (2 * m - 1)).eval 0 = 1 ∧ (P (2 * m)).eval 0 = 1 := by
  intro m
  refine PNat.recOn m ?base ?step
  · constructor
    · simpa [putnam_1978_b3_two_sub_one] using congrArg (fun q : Polynomial ℝ => q.eval 0) hP1
    · simpa using congrArg (fun q : Polynomial ℝ => q.eval 0) hP2
  · intro m ih
    constructor
    · have hodd := congrArg (fun q : Polynomial ℝ => q.eval 0) (hPodd m)
      simpa [putnam_1978_b3_odd_succ, PNat.add_coe, PNat.mul_coe, ih.1, ih.2,
        mul_assoc] using hodd
    · have hodd_eval : (P (2 * m + 1)).eval 0 = 1 := by
        have hodd := congrArg (fun q : Polynomial ℝ => q.eval 0) (hPodd m)
        simpa [PNat.add_coe, PNat.mul_coe, ih.1, ih.2, mul_assoc] using hodd
      have heven := congrArg (fun q : Polynomial ℝ => q.eval 0) (hPeven m)
      simpa [putnam_1978_b3_even_succ, PNat.add_coe, PNat.mul_coe, hodd_eval, ih.2,
        mul_assoc] using heven

private lemma putnam_1978_b3_nonneg_pos_pair
    (P : ℕ+ → Polynomial ℝ)
    (hP1 : P 1 = 1 + X)
    (hP2 : P 2 = 1 + 2 * X)
    (hPodd : ∀ n, P (2 * n + 1) =
      P (2 * n) + C ((n : ℝ) + 1) * X * P (2 * n - 1))
    (hPeven : ∀ n, P (2 * n + 2) =
      P (2 * n + 1) + C ((n : ℝ) + 1) * X * P (2 * n)) :
    ∀ m : ℕ+, ∀ x : ℝ, 0 ≤ x →
      0 < (P (2 * m - 1)).eval x ∧ 0 < (P (2 * m)).eval x := by
  intro m
  refine PNat.recOn m ?base ?step
  · intro x hx
    constructor
    · rw [show (2 * (1 : ℕ+) - 1 : ℕ+) = 1 by decide, hP1]
      simp
      linarith
    · rw [show (2 * (1 : ℕ+) : ℕ+) = 2 by decide, hP2]
      simp
      nlinarith
  · intro m ih x hx
    have ihx := ih x hx
    have hcpos := putnam_1978_b3_pnat_cast_add_one_pos m
    have hodd_pos : 0 < (P (2 * m + 1)).eval x := by
      rw [hPodd m]
      simp [mul_assoc]
      have hterm_nonneg : 0 ≤ ((m : ℝ) + 1) * x * (P (2 * m - 1)).eval x := by
        exact mul_nonneg (mul_nonneg hcpos.le hx) ihx.1.le
      linarith
    have heven_pos : 0 < (P (2 * m + 2)).eval x := by
      rw [hPeven m]
      simp [mul_assoc]
      have hterm_nonneg : 0 ≤ ((m : ℝ) + 1) * x * (P (2 * m)).eval x := by
        exact mul_nonneg (mul_nonneg hcpos.le hx) ihx.2.le
      linarith
    constructor
    · simpa [putnam_1978_b3_odd_succ] using hodd_pos
    · simpa [putnam_1978_b3_even_succ] using heven_pos

private lemma putnam_1978_b3_right_of_largest_pos
    (p : Polynomial ℝ) {ar x : ℝ}
    (hub : ∀ y, p.eval y = 0 → y ≤ ar)
    (hzero : p.eval 0 = 1)
    (harx : ar < x) (hx0 : x ≤ 0) :
    0 < p.eval x := by
  by_contra hnot
  have hxle : p.eval x ≤ 0 := le_of_not_gt hnot
  by_cases hxroot : p.eval x = 0
  · have hxle_ar := hub x hxroot
    linarith
  · have hxlt : p.eval x < 0 := lt_of_le_of_ne hxle hxroot
    have hmem : (0 : ℝ) ∈ Set.Icc (p.eval x) (p.eval 0) := by
      constructor <;> linarith
    rcases intermediate_value_Icc hx0 (Polynomial.continuousOn p) hmem with ⟨y, hyIcc, hy⟩
    rw [mem_Icc] at hyIcc
    have hyroot : p.eval y = 0 := by simpa using hy
    have hyle_ar := hub y hyroot
    linarith

private lemma putnam_1978_b3_lt_largest_of_eval_neg
    (p : Polynomial ℝ) {ar x : ℝ}
    (hub : ∀ y, p.eval y = 0 → y ≤ ar)
    (hzero : p.eval 0 = 1)
    (hx0 : x ≤ 0)
    (hxneg : p.eval x < 0) :
    x < ar := by
  have hmem : (0 : ℝ) ∈ Set.Icc (p.eval x) (p.eval 0) := by
    constructor <;> linarith
  rcases intermediate_value_Icc hx0 (Polynomial.continuousOn p) hmem with ⟨y, hyIcc, hy⟩
  rw [mem_Icc] at hyIcc
  have hyroot : p.eval y = 0 := by simpa using hy
  have hyle_ar := hub y hyroot
  have hxy_ne : y ≠ x := by
    intro hyx
    have hxroot : p.eval x = 0 := by simpa [hyx] using hyroot
    rw [hxroot] at hxneg
    exact (lt_irrefl (0 : ℝ)) hxneg
  have hxy : x < y := lt_of_le_of_ne hyIcc.1 (Ne.symm hxy_ne)
  linarith

/--
The polynomials $P_n(x)$ are defined by
\begin{align*}
P_1(x) &= 1 + x, \\
P_2(x) &= 1 + 2x, \\
P_{2n+1}(x) &= P_{2n}(x) + (n + 1) x P_{2n-1}(x), \\
P_{2n+2}(x) &= P_{2n+1}(x) + (n + 1) x P_{2n}(x).
\end{align*}
Let $a_n$ be the largest real root of $P_n(x)$. Prove that $a_n$ is strictly monotonically increasing and tends to zero.
-/
theorem putnam_1978_b3
(P : ℕ+ → Polynomial ℝ)
(hP1 : P 1 = 1 + X)
(hP2 : P 2 = 1 + 2 * X)
(hPodd : ∀ n, P (2 * n + 1) = P (2 * n) + C ((n : ℝ) + 1) * X * P (2 * n - 1))
(hPeven : ∀ n, P (2 * n + 2) = P (2 * n + 1) + C ((n : ℝ) + 1) * X * P (2 * n))
(a : ℕ+ → ℝ)
(haroot : ∀ n, (P n).eval (a n) = 0)
(haub : ∀ n, ∀ x, (P n).eval x = 0 → x ≤ a n)
: (StrictMono a ∧ Tendsto a atTop (𝓝 0)) :=
by
  classical
  have hzero_pair := putnam_1978_b3_eval_zero_pair P hP1 hP2 hPodd hPeven
  have hnonneg_pos := putnam_1978_b3_nonneg_pos_pair P hP1 hP2 hPodd hPeven
  have hzero_odd_succ : ∀ m : ℕ+, (P (2 * m + 1)).eval 0 = 1 := by
    intro m
    simpa [putnam_1978_b3_odd_succ] using (hzero_pair (m + 1)).1
  have hzero_even_succ : ∀ m : ℕ+, (P (2 * m + 2)).eval 0 = 1 := by
    intro m
    simpa [putnam_1978_b3_even_succ] using (hzero_pair (m + 1)).2
  have hneg_pair : ∀ m : ℕ+, a (2 * m - 1) < 0 ∧ a (2 * m) < 0 := by
    intro m
    constructor
    · by_contra hnot
      have hnonneg : 0 ≤ a (2 * m - 1) := le_of_not_gt hnot
      have hpositive := (hnonneg_pos m (a (2 * m - 1)) hnonneg).1
      rw [haroot] at hpositive
      exact (lt_irrefl (0 : ℝ)) hpositive
    · by_contra hnot
      have hnonneg : 0 ≤ a (2 * m) := le_of_not_gt hnot
      have hpositive := (hnonneg_pos m (a (2 * m)) hnonneg).2
      rw [haroot] at hpositive
      exact (lt_irrefl (0 : ℝ)) hpositive
  have hneg_odd_succ : ∀ m : ℕ+, a (2 * m + 1) < 0 := by
    intro m
    simpa [putnam_1978_b3_odd_succ] using (hneg_pair (m + 1)).1
  have hodd_to_even :
      a 1 < a 2 := by
    have ha1 : a 1 = -1 := by
      have h := haroot 1
      rw [hP1] at h
      simp at h
      linarith
    have hxneg : (P 2).eval (a 1) < 0 := by
      rw [hP2, ha1]
      norm_num
    have hx0 : a 1 ≤ 0 := by rw [ha1]; norm_num
    exact putnam_1978_b3_lt_largest_of_eval_neg (P 2) (haub 2) (hzero_pair 1).2 hx0 hxneg
  have heven_to_odd :
      ∀ m : ℕ+, a (2 * m - 1) < a (2 * m) → a (2 * m) < a (2 * m + 1) := by
    intro m hm
    have hprev_pos : 0 < (P (2 * m - 1)).eval (a (2 * m)) :=
      putnam_1978_b3_right_of_largest_pos (P (2 * m - 1)) (haub (2 * m - 1))
        (hzero_pair m).1 hm (hneg_pair m).2.le
    have hcpos := putnam_1978_b3_pnat_cast_add_one_pos m
    have hxneg : (P (2 * m + 1)).eval (a (2 * m)) < 0 := by
      rw [hPodd m]
      simp [haroot (2 * m), mul_assoc]
      have hterm : ((m : ℝ) + 1) * a (2 * m) * (P (2 * m - 1)).eval (a (2 * m)) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcpos (hneg_pair m).2) hprev_pos
      simpa [mul_assoc] using hterm
    exact putnam_1978_b3_lt_largest_of_eval_neg (P (2 * m + 1)) (haub (2 * m + 1))
      (hzero_odd_succ m) (hneg_pair m).2.le hxneg
  have hodd_succ_to_even_succ :
      ∀ m : ℕ+, a (2 * m) < a (2 * m + 1) → a (2 * m + 1) < a (2 * m + 2) := by
    intro m hm
    have hprev_pos : 0 < (P (2 * m)).eval (a (2 * m + 1)) :=
      putnam_1978_b3_right_of_largest_pos (P (2 * m)) (haub (2 * m))
        (hzero_pair m).2 hm (hneg_odd_succ m).le
    have hcpos := putnam_1978_b3_pnat_cast_add_one_pos m
    have hxneg : (P (2 * m + 2)).eval (a (2 * m + 1)) < 0 := by
      rw [hPeven m]
      simp [haroot (2 * m + 1), mul_assoc]
      have hterm : ((m : ℝ) + 1) * a (2 * m + 1) * (P (2 * m)).eval (a (2 * m + 1)) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcpos (hneg_odd_succ m)) hprev_pos
      simpa [mul_assoc] using hterm
    exact putnam_1978_b3_lt_largest_of_eval_neg (P (2 * m + 2)) (haub (2 * m + 2))
      (hzero_even_succ m) (hneg_odd_succ m).le hxneg
  have hadj_pair : ∀ m : ℕ+, a (2 * m - 1) < a (2 * m) ∧ a (2 * m) < a (2 * m + 1) := by
    intro m
    refine PNat.recOn m ?base ?step
    · have h12 : a (2 * (1 : ℕ+) - 1) < a (2 * (1 : ℕ+)) := by
        simpa [putnam_1978_b3_two_sub_one] using hodd_to_even
      exact ⟨h12, heven_to_odd 1 h12⟩
    · intro m ih
      have h_odd_even_next : a (2 * m + 1) < a (2 * m + 2) :=
        hodd_succ_to_even_succ m ih.2
      have h_even_odd_next : a (2 * m + 2) < a (2 * m + 3) := by
        have hnext := heven_to_odd (m + 1) (by
          simpa [putnam_1978_b3_two_sub_one, putnam_1978_b3_even2_sub_one, putnam_1978_b3_even2_add_one, putnam_1978_b3_odd_succ, putnam_1978_b3_even_succ] using h_odd_even_next)
        simpa [putnam_1978_b3_two_sub_one, putnam_1978_b3_even2_sub_one, putnam_1978_b3_even2_add_one, putnam_1978_b3_even_succ, putnam_1978_b3_odd_succ, PNat.add_coe,
          PNat.mul_coe] using hnext
      constructor
      · simpa [putnam_1978_b3_two_sub_one, putnam_1978_b3_even2_sub_one, putnam_1978_b3_even2_add_one, putnam_1978_b3_odd_succ, putnam_1978_b3_even_succ] using h_odd_even_next
      · simpa [putnam_1978_b3_two_sub_one, putnam_1978_b3_even2_sub_one, putnam_1978_b3_even2_add_one, putnam_1978_b3_even_succ, putnam_1978_b3_odd_succ, PNat.add_coe,
          PNat.mul_coe] using h_even_odd_next
  have hadj_nat : ∀ k : ℕ, a (Nat.succPNat k) < a (Nat.succPNat (k + 1)) := by
    intro k
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h := (hadj_pair (Nat.succPNat r)).1
      have hleft : Nat.succPNat (r + r) = (2 * Nat.succPNat r - 1 : ℕ+) := by
        rw [show r + r = 2 * r by omega]
        exact putnam_1978_b3_nat_even_index r
      have hright : Nat.succPNat (r + r + 1) = (2 * Nat.succPNat r : ℕ+) := by
        rw [show r + r + 1 = 2 * r + 1 by omega]
        exact putnam_1978_b3_nat_odd_index r
      simpa [hleft, hright] using h
    · have h := (hadj_pair (Nat.succPNat r)).2
      have hleft : Nat.succPNat (2 * r + 1) = (2 * Nat.succPNat r : ℕ+) := by
        exact putnam_1978_b3_nat_odd_index r
      have hright : Nat.succPNat (2 * r + 1 + 1) = (2 * Nat.succPNat r + 1 : ℕ+) := by
        rw [show 2 * r + 1 + 1 = 2 * r + 2 by omega]
        exact putnam_1978_b3_nat_odd_succ_index r
      simpa [hleft, hright] using h
  have hstrict_nat : StrictMono (fun k : ℕ => a (Nat.succPNat k)) :=
    strictMono_nat_of_lt_succ hadj_nat
  have hstrict : StrictMono a := by
    intro m n hmn
    have hm : Nat.succPNat m.natPred = m := putnam_1978_b3_succPNat_natPred m
    have hn : Nat.succPNat n.natPred = n := putnam_1978_b3_succPNat_natPred n
    rw [← hm, ← hn]
    apply hstrict_nat
    have hmn_nat : (m : ℕ) < (n : ℕ) := (PNat.coe_lt_coe m n).mpr hmn
    have hmval := PNat.natPred_add_one m
    have hnval := PNat.natPred_add_one n
    omega
  have hneg_all : ∀ n : ℕ+, a n < 0 := by
    intro n
    rcases putnam_1978_b3_pnat_odd_or_even n with ⟨m, rfl | rfl⟩
    · exact (hneg_pair m).1
    · exact (hneg_pair m).2
  have hexists_gt : ∀ y < 0, ∃ n : ℕ+, y < a n := by
    intro y hy
    by_contra hno
    push_neg at hno
    have hlt_all : ∀ n : ℕ+, a n < y := by
      intro n
      have hle : a n ≤ y := hno n
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hnext : a n < a (n + 1) :=
        hstrict (putnam_1978_b3_pnat_lt_succ n)
      have hnext_le : a (n + 1) ≤ y := hno (n + 1)
      linarith
    rcases putnam_1978_b3_exists_large_factor hy with ⟨m, hbig⟩
    let d : ℝ := ((m : ℝ) + 1) * (-y)
    have hd_gt : 1 < d := by simpa [d] using hbig
    have hy_nonpos : y ≤ 0 := le_of_lt hy
    have hp_prev : 0 < (P (2 * m - 1)).eval y :=
      putnam_1978_b3_right_of_largest_pos (P (2 * m - 1)) (haub (2 * m - 1))
        (hzero_pair m).1 (hlt_all (2 * m - 1)) hy_nonpos
    have hq : 0 < (P (2 * m)).eval y :=
      putnam_1978_b3_right_of_largest_pos (P (2 * m)) (haub (2 * m))
        (hzero_pair m).2 (hlt_all (2 * m)) hy_nonpos
    have hr : 0 < (P (2 * m + 1)).eval y :=
      putnam_1978_b3_right_of_largest_pos (P (2 * m + 1)) (haub (2 * m + 1))
        (hzero_odd_succ m) (hlt_all (2 * m + 1)) hy_nonpos
    have hs : 0 < (P (2 * m + 2)).eval y :=
      putnam_1978_b3_right_of_largest_pos (P (2 * m + 2)) (haub (2 * m + 2))
        (hzero_even_succ m) (hlt_all (2 * m + 2)) hy_nonpos
    have h_r_lt_q : (P (2 * m + 1)).eval y < (P (2 * m)).eval y := by
      have hcpos := putnam_1978_b3_pnat_cast_add_one_pos m
      have hterm_neg : ((m : ℝ) + 1) * y * (P (2 * m - 1)).eval y < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcpos hy) hp_prev
      have hrec : (P (2 * m + 1)).eval y =
          (P (2 * m)).eval y + ((m : ℝ) + 1) * y * (P (2 * m - 1)).eval y := by
        rw [hPodd m]
        simp [mul_assoc]
      rw [hrec]
      nlinarith
    have h_dq_lt_r : d * (P (2 * m)).eval y < (P (2 * m + 1)).eval y := by
      rw [hPeven m] at hs
      simp [mul_assoc] at hs
      nlinarith [hd_gt]
    have h_dq_lt_q : d * (P (2 * m)).eval y < (P (2 * m)).eval y :=
      lt_trans h_dq_lt_r h_r_lt_q
    nlinarith [hd_gt, hq, h_dq_lt_q]
  have htendsto : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro y hy
      rcases hexists_gt y hy with ⟨N, hN⟩
      exact Filter.eventually_atTop.2
        ⟨N, fun n hn => lt_of_lt_of_le hN (hstrict.monotone hn)⟩
    · intro y hy
      exact Filter.Eventually.of_forall fun n => lt_trans (hneg_all n) hy
  exact ⟨hstrict, htendsto⟩
