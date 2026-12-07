import Mathlib

open Nat Real

private def putnam_1983_b4_step (n : ℕ) : ℕ := n + Nat.sqrt n

private lemma putnam_1983_b4_sqrt_sq_add_eq (k r : ℕ) (hr : r ≤ 2 * k) :
    Nat.sqrt (k ^ 2 + r) = k := by
  simpa [two_mul] using Nat.sqrt_add_eq' (n := k) (a := r) (by omega)

private lemma putnam_1983_b4_step_sq_add_eq (k r : ℕ) (hr : r ≤ 2 * k) :
    putnam_1983_b4_step (k ^ 2 + r) = k ^ 2 + r + k := by
  simp [putnam_1983_b4_step, putnam_1983_b4_sqrt_sq_add_eq k r hr]

private lemma putnam_1983_b4_step_sq_add_one_twice (k : ℕ) (hk : 0 < k) :
    putnam_1983_b4_step (putnam_1983_b4_step (k ^ 2 + 1)) = (k + 1) ^ 2 := by
  rw [putnam_1983_b4_step_sq_add_eq k 1 (by omega)]
  have hrewrite : k ^ 2 + 1 + k = k ^ 2 + (k + 1) := by omega
  rw [hrewrite]
  rw [putnam_1983_b4_step_sq_add_eq k (k + 1) (by omega)]
  ring

private lemma putnam_1983_b4_step_sq_add_succ_base (k : ℕ) (hk : 0 < k) :
    putnam_1983_b4_step (k ^ 2 + (k + 1)) = (k + 1) ^ 2 := by
  rw [putnam_1983_b4_step_sq_add_eq k (k + 1) (by omega)]
  ring

private lemma putnam_1983_b4_step_sq_add_two_small (k r : ℕ) (hr0 : r ≠ 0) (hr : r ≤ k) :
    putnam_1983_b4_step (putnam_1983_b4_step (k ^ 2 + r)) =
      (k + 1) ^ 2 + (r - 1) := by
  rw [putnam_1983_b4_step_sq_add_eq k r (by omega)]
  have hrewrite : k ^ 2 + r + k = k ^ 2 + (r + k) := by omega
  rw [hrewrite]
  rw [putnam_1983_b4_step_sq_add_eq k (r + k) (by omega)]
  ring_nf
  omega

private lemma putnam_1983_b4_step_sq_add_large (k r : ℕ) (hrlo : k + 2 ≤ r)
    (hrhi : r ≤ 2 * k) :
    putnam_1983_b4_step (k ^ 2 + r) = (k + 1) ^ 2 + (r - k - 1) := by
  rw [putnam_1983_b4_step_sq_add_eq k r (by omega)]
  ring_nf
  omega

private theorem putnam_1983_b4_eventually_square_sq_add (r : ℕ) :
    ∀ k : ℕ, 0 < k → r ≤ 2 * k →
      ∃ t s : ℕ, (putnam_1983_b4_step^[t]) (k ^ 2 + r) = s ^ 2 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
      intro k hk hr
      by_cases hr0 : r = 0
      · subst r
        exact ⟨0, k, by simp⟩
      by_cases hr1 : r = 1
      · subst r
        exact ⟨2, k + 1, by simpa using putnam_1983_b4_step_sq_add_one_twice k hk⟩
      by_cases hsq : r = k + 1
      · subst r
        exact ⟨1, k + 1, by simpa using putnam_1983_b4_step_sq_add_succ_base k hk⟩
      by_cases hsmall : r ≤ k
      · have hstep :
            putnam_1983_b4_step (putnam_1983_b4_step (k ^ 2 + r)) =
              (k + 1) ^ 2 + (r - 1) :=
          putnam_1983_b4_step_sq_add_two_small k r hr0 hsmall
        have hlt : r - 1 < r := by omega
        have hbound : r - 1 ≤ 2 * (k + 1) := by omega
        obtain ⟨t, s, ht⟩ := ih (r - 1) hlt (k + 1) (by omega) hbound
        refine ⟨t + 2, s, ?_⟩
        rw [Function.iterate_add_apply]
        change (putnam_1983_b4_step^[t])
          (putnam_1983_b4_step (putnam_1983_b4_step (k ^ 2 + r))) = s ^ 2
        rw [hstep, ht]
      · have hlarge : k + 2 ≤ r := by omega
        have hstep :
            putnam_1983_b4_step (k ^ 2 + r) = (k + 1) ^ 2 + (r - k - 1) :=
          putnam_1983_b4_step_sq_add_large k r hlarge hr
        have hlt : r - k - 1 < r := by omega
        have hbound : r - k - 1 ≤ 2 * (k + 1) := by omega
        obtain ⟨t, s, ht⟩ := ih (r - k - 1) hlt (k + 1) (by omega) hbound
        refine ⟨t + 1, s, ?_⟩
        rw [Function.iterate_add_apply]
        change (putnam_1983_b4_step^[t]) (putnam_1983_b4_step (k ^ 2 + r)) = s ^ 2
        rw [hstep, ht]

private theorem putnam_1983_b4_eventually_square (m : ℕ) (hm : 0 < m) :
    ∃ t s : ℕ, (putnam_1983_b4_step^[t]) m = s ^ 2 := by
  let k := Nat.sqrt m
  let r := m - k ^ 2
  have hkpos : 0 < k := by
    simpa [k] using (Nat.sqrt_pos.mpr hm)
  have hle : k ^ 2 ≤ m := by
    simpa [k] using Nat.sqrt_le' m
  have hm_eq : k ^ 2 + r = m := by
    simp [r, Nat.add_sub_of_le hle]
  have hupper : m ≤ k ^ 2 + 2 * k := by
    have h := Nat.sqrt_le_add m
    simpa [k, pow_two, two_mul, add_assoc, add_comm, add_left_comm] using h
  have hrbound : r ≤ 2 * k := by omega
  obtain ⟨t, s, ht⟩ := putnam_1983_b4_eventually_square_sq_add r k hkpos hrbound
  exact ⟨t, s, by simpa [hm_eq] using ht⟩

private lemma putnam_1983_b4_seq_eq_iterate (a : ℕ → ℕ)
    (hstep : ∀ n : ℕ, a (n + 1) = putnam_1983_b4_step (a n)) :
    ∀ n : ℕ, a n = (putnam_1983_b4_step^[n]) (a 0) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [hstep n, ih, Function.iterate_succ_apply']

/--
Let $f(n) = n + [\sqrt n]$, where $[x]$ denotes the greatest integer less than or equal to $x$. Define the sequence $a_i$ by $a_0 = m$, $a_{n+1} = f(a_n)$. Prove that it contains at least one square.
-/
theorem putnam_1983_b4
    (f : ℕ → ℤ)
    (a : ℕ → ℕ)
    (hf : f = fun (n : ℕ) ↦ n + Int.floor (√n))
    (ha0 : a 0 > 0)
    (han : ∀ n : ℕ, a (n + 1) = f (a n)) :
    (∃ i : ℕ, ∃ s : ℤ, a i = s ^ 2) :=
by
  have hstep : ∀ n : ℕ, a (n + 1) = putnam_1983_b4_step (a n) := by
    intro n
    have h_int : ((a (n + 1) : ℤ) = ((putnam_1983_b4_step (a n) : ℕ) : ℤ)) := by
      calc
        (a (n + 1) : ℤ) = f (a n) := han n
        _ = (a n : ℤ) + Int.floor (√(a n : ℝ)) := by
          rw [hf]
        _ = (a n : ℤ) + (Nat.sqrt (a n) : ℤ) := by
          rw [Real.floor_real_sqrt_eq_nat_sqrt]
        _ = ((putnam_1983_b4_step (a n) : ℕ) : ℤ) := by
          simp [putnam_1983_b4_step]
    exact_mod_cast h_int
  obtain ⟨t, s, ht⟩ := putnam_1983_b4_eventually_square (a 0) ha0
  have ha_iter := putnam_1983_b4_seq_eq_iterate a hstep t
  refine ⟨t, (s : ℤ), ?_⟩
  have hs_nat : a t = s ^ 2 := by
    rw [ha_iter, ht]
  exact_mod_cast hs_nat
