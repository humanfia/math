import Mathlib

open Topology Filter

private lemma putnam_2000_a6_eval_sub_dvd (f : Polynomial ℤ) (x y : ℤ) :
    x - y ∣ f.eval x - f.eval y := by
  have hpoly : Polynomial.X - Polynomial.C y ∣ f - Polynomial.C (f.eval y) :=
    Polynomial.X_sub_C_dvd_sub_C_eval (p := f) (a := y)
  have h := Polynomial.eval_dvd (x := x) hpoly
  simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using h

/--
Let $f(x)$ be a polynomial with integer coefficients. Define a sequence $a_0,a_1,\ldots$ of integers such that $a_0=0$ and $a_{n+1}=f(a_n)$ for all $n\geq 0$. Prove that if there exists a positive integer $m$ for which $a_m=0$ then either $a_1=0$ or $a_2=0$.
-/
theorem putnam_2000_a6
(f : Polynomial ℤ)
(a : ℕ → ℤ)
(ha0 : a 0 = 0)
(ha : ∀ n : ℕ, a (n + 1) = f.eval (a n))
: ((∃ m > 0, a m = 0) → (a 1 = 0 ∨ a 2 = 0)) :=
by
  rintro ⟨m₀, hm₀pos, hm₀zero⟩
  classical
  let P : ℕ → Prop := fun n => 0 < n ∧ a n = 0
  have hP : ∃ n, P n := ⟨m₀, hm₀pos, hm₀zero⟩
  let m : ℕ := Nat.find hP
  have hmP : P m := Nat.find_spec hP
  have hmpos : 0 < m := hmP.1
  have hmzero : a m = 0 := hmP.2
  have hmin : ∀ {n : ℕ}, n < m → 0 < n → a n ≠ 0 := by
    intro n hn hnpos hnzero
    exact (Nat.find_min hP hn) ⟨hnpos, hnzero⟩
  by_cases hm2 : m = 2
  · exact Or.inr (by simpa [hm2] using hmzero)
  by_cases ha1zero : a 1 = 0
  · exact Or.inl ha1zero
  right
  let b : ℤ := a 1
  have hb : b ≠ 0 := by simpa [b] using ha1zero
  have hmne1 : m ≠ 1 := by
    intro hm1
    exact ha1zero (by simpa [hm1] using hmzero)
  have hmge3 : 3 ≤ m := by omega
  let d : ℕ → ℤ := fun i => a (i + 1) - a i
  have hd0 : d 0 = b := by
    simp [d, b, ha0]
  have hdvd_step : ∀ i : ℕ, d i ∣ d (i + 1) := by
    intro i
    have h := putnam_2000_a6_eval_sub_dvd f (a (i + 1)) (a i)
    rw [← ha (i + 1), ← ha i] at h
    simpa [d, Nat.add_assoc] using h
  have h_eval0 : f.eval 0 = a 1 := by
    simpa [ha0] using (ha 0).symm
  have hm_succ : a (m + 1) = a 1 := by
    rw [ha m, hmzero, h_eval0]
  have hm_pred : m - 1 + 1 = m := Nat.sub_add_cancel hmpos
  have hdvd_last : d (m - 1) ∣ d 0 := by
    have h := putnam_2000_a6_eval_sub_dvd f (a m) (a (m - 1))
    rw [← ha m, ← ha (m - 1)] at h
    simpa [d, hm_pred, hmzero, hm_succ, ha0] using h
  have hdvd_forward_from : ∀ i j : ℕ, d i ∣ d (i + j) := by
    intro i j
    induction j with
    | zero =>
        simp
    | succ j ih =>
        exact ih.trans (by
          simpa [Nat.add_assoc] using hdvd_step (i + j))
  have hdvd_from_zero : ∀ i : ℕ, d 0 ∣ d i := by
    intro i
    simpa using hdvd_forward_from 0 i
  have hdvd_to_zero : ∀ i : ℕ, i < m → d i ∣ d 0 := by
    intro i hi
    have hi_le : i ≤ m - 1 := by
      simpa using Nat.le_pred_of_lt hi
    have hsum : i + (m - 1 - i) = m - 1 := Nat.add_sub_of_le hi_le
    have hdivlast : d i ∣ d (m - 1) := by
      have h := hdvd_forward_from i (m - 1 - i)
      simpa [hsum] using h
    exact hdivlast.trans hdvd_last
  have hd0ne : d 0 ≠ 0 := by
    simpa [hd0] using hb
  have habs : ∀ i : ℕ, i < m → (d i).natAbs = b.natAbs := by
    intro i hi
    have h0i : d 0 ∣ d i := hdvd_from_zero i
    have hi0 : d i ∣ d 0 := hdvd_to_zero i hi
    have hdine : d i ≠ 0 := by
      intro hdi
      have hzero_dvd : (0 : ℤ) ∣ d 0 := by
        simpa [hdi] using hi0
      have hd0zero : d 0 = 0 := by
        simpa using hzero_dvd
      exact hd0ne hd0zero
    have hle0i : (d 0).natAbs ≤ (d i).natAbs :=
      Int.natAbs_le_of_dvd_ne_zero h0i hdine
    have hlei0 : (d i).natAbs ≤ (d 0).natAbs :=
      Int.natAbs_le_of_dvd_ne_zero hi0 hd0ne
    have heq : (d i).natAbs = (d 0).natAbs := le_antisymm hlei0 hle0i
    simpa [hd0] using heq
  have hdsign : ∀ i : ℕ, i < m → d i = b ∨ d i = -b := by
    intro i hi
    exact Int.natAbs_eq_natAbs_iff.mp (habs i hi)
  have hrepeat_gap_two {i : ℕ} (hi2 : i + 2 ≤ m) (hrep : a (i + 2) = a i) : False := by
    have hshift : ∀ t : ℕ, a (i + 2 + t) = a (i + t) := by
      intro t
      induction t with
      | zero =>
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrep
      | succ t ih =>
          calc
            a (i + 2 + (t + 1)) = f.eval (a (i + 2 + t)) := by
              simpa [Nat.add_assoc] using ha (i + 2 + t)
            _ = f.eval (a (i + t)) := by rw [ih]
            _ = a (i + (t + 1)) := by
              simpa [Nat.add_assoc] using (ha (i + t)).symm
    have hleft : i + 2 + (m - (i + 2)) = m := Nat.add_sub_of_le hi2
    have hright : i + (m - (i + 2)) = m - 2 := by omega
    have hm2zero : a (m - 2) = 0 := by
      have h := hshift (m - (i + 2))
      simpa [hleft, hright, hmzero] using h.symm
    have hm2pos : 0 < m - 2 := by omega
    have hm2lt : m - 2 < m := by omega
    exact hmin hm2lt hm2pos hm2zero
  have hno_opp : ∀ i : ℕ, i + 2 ≤ m → d i + d (i + 1) ≠ 0 := by
    intro i hi2 hsum
    have hrep : a (i + 2) = a i := by
      unfold d at hsum
      have hidx : i + 1 + 1 = i + 2 := by omega
      rw [hidx] at hsum
      have hsub : a (i + 2) - a i = 0 := by
        ring_nf at hsum ⊢
        exact hsum
      exact sub_eq_zero.mp hsub
    exact hrepeat_gap_two hi2 hrep
  have hd_all : ∀ i : ℕ, i < m → d i = b := by
    intro i hi
    induction i with
    | zero =>
        simp [hd0]
    | succ i ih =>
        have hi_prev : i < m := Nat.lt_trans (Nat.lt_succ_self i) hi
        have hprev : d i = b := ih hi_prev
        rcases hdsign (i + 1) hi with hsame | hopp
        · exact hsame
        · exfalso
          have hi2 : i + 2 ≤ m := by omega
          exact hno_opp i hi2 (by rw [hprev, hopp]; ring_nf)
  have hlinear : ∀ n : ℕ, n ≤ m → a n = (n : ℤ) * b := by
    intro n hn
    induction n with
    | zero =>
        simp [ha0]
    | succ n ih =>
        have hnlt : n < m := Nat.lt_of_succ_le hn
        have hdn : d n = b := hd_all n hnlt
        have hprev : a n = (n : ℤ) * b := ih (Nat.le_of_lt hnlt)
        have hnext : a (n + 1) = a n + b := by
          unfold d at hdn
          omega
        calc
          a (n + 1) = a n + b := hnext
          _ = (n : ℤ) * b + b := by rw [hprev]
          _ = ((n : ℤ) + 1) * b := by ring
          _ = ((n + 1 : ℕ) : ℤ) * b := by norm_num
  have hmlinear : a m = (m : ℤ) * b := hlinear m le_rfl
  have hmulzero : (m : ℤ) * b = 0 := by
    simpa [hmzero] using hmlinear.symm
  have hm_int_ne : (m : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hmpos)
  exact False.elim ((mul_ne_zero hm_int_ne hb) hmulzero)
