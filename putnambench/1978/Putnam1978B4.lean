import Mathlib

open Set Real Filter Topology Polynomial

structure Putnam1978B4Quad where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Putnam1978B4Good (q : Putnam1978B4Quad) : Prop :=
  q.a ^ 2 + q.b ^ 2 + q.c ^ 2 + q.d ^ 2 =
    q.a * q.b * q.c + q.a * q.b * q.d + q.a * q.c * q.d + q.b * q.c * q.d

def Putnam1978B4Sorted (q : Putnam1978B4Quad) : Prop :=
  1 ≤ q.a ∧ q.a ≤ q.b ∧ q.b ≤ q.c ∧ q.c ≤ q.d

def Putnam1978B4Step (q : Putnam1978B4Quad) : Putnam1978B4Quad :=
  ⟨q.b, q.c, q.d, q.b * q.c + q.b * q.d + q.c * q.d - q.a⟩

def Putnam1978B4Start : Putnam1978B4Quad :=
  ⟨1, 1, 1, 1⟩

def Putnam1978B4Block : ℕ → Putnam1978B4Quad
  | 0 => Putnam1978B4Start
  | n + 1 => (Putnam1978B4Step^[4]) (Putnam1978B4Block n)

lemma Putnam1978B4Good_step {q : Putnam1978B4Quad}
    (h : Putnam1978B4Good q) : Putnam1978B4Good (Putnam1978B4Step q) := by
  rcases q with ⟨a, b, c, d⟩
  dsimp [Putnam1978B4Good, Putnam1978B4Step] at h ⊢
  ring_nf at h ⊢
  nlinarith

lemma Putnam1978B4Sorted_step {q : Putnam1978B4Quad}
    (h : Putnam1978B4Sorted q) : Putnam1978B4Sorted (Putnam1978B4Step q) := by
  rcases q with ⟨a, b, c, d⟩
  rcases h with ⟨ha, hab, hbc, hcd⟩
  dsimp [Putnam1978B4Sorted, Putnam1978B4Step] at *
  refine ⟨le_trans ha hab, hbc, hcd, ?_⟩
  have hb_nonneg : 0 ≤ b := by linarith
  have hc_nonneg : 0 ≤ c := by linarith
  have hd_nonneg : 0 ≤ d := by linarith
  have hbc_ge_a : a ≤ b * c := by
    calc
      a ≤ b := hab
      _ = b * 1 := by ring
      _ ≤ b * c := by
        exact mul_le_mul_of_nonneg_left (by linarith : (1 : ℤ) ≤ c) hb_nonneg
  have hbd_ge_d : d ≤ b * d := by
    calc
      d = 1 * d := by ring
      _ ≤ b * d := by
        exact mul_le_mul_of_nonneg_right (by linarith : (1 : ℤ) ≤ b) hd_nonneg
  have hcd_nonneg : 0 ≤ c * d := mul_nonneg hc_nonneg hd_nonneg
  nlinarith

lemma Putnam1978B4Good_iterate (k : ℕ) {q : Putnam1978B4Quad}
    (h : Putnam1978B4Good q) : Putnam1978B4Good ((Putnam1978B4Step^[k]) q) := by
  induction k generalizing q with
  | zero =>
      simpa using h
  | succ k ih =>
      simpa [Function.iterate_succ, Function.comp_apply] using ih (Putnam1978B4Good_step h)

lemma Putnam1978B4Sorted_iterate (k : ℕ) {q : Putnam1978B4Quad}
    (h : Putnam1978B4Sorted q) : Putnam1978B4Sorted ((Putnam1978B4Step^[k]) q) := by
  induction k generalizing q with
  | zero =>
      simpa using h
  | succ k ih =>
      simpa [Function.iterate_succ, Function.comp_apply] using ih (Putnam1978B4Sorted_step h)

lemma Putnam1978B4Start_good : Putnam1978B4Good Putnam1978B4Start := by
  norm_num [Putnam1978B4Good, Putnam1978B4Start]

lemma Putnam1978B4Start_sorted : Putnam1978B4Sorted Putnam1978B4Start := by
  norm_num [Putnam1978B4Sorted, Putnam1978B4Start]

lemma Putnam1978B4Block_good (n : ℕ) : Putnam1978B4Good (Putnam1978B4Block n) := by
  induction n with
  | zero =>
      exact Putnam1978B4Start_good
  | succ n ih =>
      simpa [Putnam1978B4Block] using Putnam1978B4Good_iterate 4 ih

lemma Putnam1978B4Block_sorted (n : ℕ) : Putnam1978B4Sorted (Putnam1978B4Block n) := by
  induction n with
  | zero =>
      exact Putnam1978B4Start_sorted
  | succ n ih =>
      simpa [Putnam1978B4Block] using Putnam1978B4Sorted_iterate 4 ih

lemma Putnam1978B4Step_four_a_bound {q : Putnam1978B4Quad}
    (h : Putnam1978B4Sorted q) : 2 * q.a ≤ ((Putnam1978B4Step^[4]) q).a := by
  rcases q with ⟨a, b, c, d⟩
  rcases h with ⟨ha, hab, hbc, hcd⟩
  simp [Putnam1978B4Step, Function.iterate_succ, Function.comp_apply]
  have hb_nonneg : 0 ≤ b := by linarith
  have hc_nonneg : 0 ≤ c := by linarith
  have hbc_ge_a : a ≤ b * c := by
    calc
      a ≤ b := hab
      _ = b * 1 := by ring
      _ ≤ b * c := by
        exact mul_le_mul_of_nonneg_left (by linarith : (1 : ℤ) ≤ c) hb_nonneg
  have hbd_ge_a : a ≤ b * d := by
    calc
      a ≤ b := hab
      _ = b * 1 := by ring
      _ ≤ b * d := by
        exact mul_le_mul_of_nonneg_left (by linarith : (1 : ℤ) ≤ d) hb_nonneg
  have hcd_ge_a : a ≤ c * d := by
    calc
      a ≤ c := le_trans hab hbc
      _ = c * 1 := by ring
      _ ≤ c * d := by
        exact mul_le_mul_of_nonneg_left (by linarith : (1 : ℤ) ≤ d) hc_nonneg
  nlinarith

lemma Putnam1978B4Block_a_ge (n : ℕ) : (n : ℤ) + 1 ≤ (Putnam1978B4Block n).a := by
  induction n with
  | zero =>
      norm_num [Putnam1978B4Block, Putnam1978B4Start]
  | succ n ih =>
      have hfour := Putnam1978B4Step_four_a_bound (Putnam1978B4Block_sorted n)
      have hfour' : 2 * (Putnam1978B4Block n).a ≤ (Putnam1978B4Block (n + 1)).a := by
        simpa [Putnam1978B4Block] using hfour
      have hn_nonneg : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
      have hdouble : ((Nat.succ n : ℤ) + 1) ≤ 2 * (Putnam1978B4Block n).a := by
        rw [Nat.cast_succ]
        nlinarith
      exact le_trans hdouble hfour'

/--
Show that we can find integers $a, b, c, d$ such that $a^2 + b^2 + c^2 + d^2 = abc + abd + acd + bcd$, and the smallest of $a, b, c, d$ is arbitrarily large.
-/
theorem putnam_1978_b4 :
  ∀ N : ℝ,
    ∃ a b c d : ℤ,
      a > N ∧ b > N ∧ c > N ∧ d > N ∧
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = a * b * c + a * b * d + a * c * d + b * c * d :=
by
  intro N
  obtain ⟨n, hn⟩ := exists_nat_gt N
  let q := Putnam1978B4Block n
  have hsorted := Putnam1978B4Block_sorted n
  have hge := Putnam1978B4Block_a_ge n
  have hqa : N < (q.a : ℝ) := by
    have hgeR : ((n : ℝ) + 1) ≤ (q.a : ℝ) := by
      dsimp [q]
      exact_mod_cast hge
    exact lt_of_lt_of_le (lt_trans hn (by linarith)) hgeR
  have hqab : (q.a : ℝ) ≤ q.b := by
    dsimp [q]
    exact_mod_cast hsorted.2.1
  have hqac : (q.a : ℝ) ≤ q.c := by
    dsimp [q]
    exact_mod_cast (le_trans hsorted.2.1 hsorted.2.2.1)
  have hqad : (q.a : ℝ) ≤ q.d := by
    dsimp [q]
    exact_mod_cast (le_trans (le_trans hsorted.2.1 hsorted.2.2.1) hsorted.2.2.2)
  refine ⟨q.a, q.b, q.c, q.d, hqa, lt_of_lt_of_le hqa hqab,
    lt_of_lt_of_le hqa hqac, lt_of_lt_of_le hqa hqad, ?_⟩
  dsimp [q]
  simpa [Putnam1978B4Good] using Putnam1978B4Block_good n
