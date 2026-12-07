import Submission.Enumeration

open scoped BigOperators

namespace Submission.Helpers

lemma alternating_choose_shift
    (m r q : ℕ) (hmq : m ≤ q) :
    (∑ j ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (m + j) * Nat.choose m j * Nat.choose (r + j) q) =
      Nat.choose r (q - m) := by
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
      have hmq' : m ≤ q := by omega
      let f : ℕ → ℤ := fun j =>
        (-1 : ℤ) ^ (m + j) * Nat.choose m j
      have hpascal (j : ℕ) :
          (Nat.choose (r + j + 1) (q + 1) : ℤ) - Nat.choose (r + j) (q + 1) =
            Nat.choose (r + j) q := by
        rw [Nat.choose_succ_succ]
        push_cast
        ring
      calc
        (∑ j ∈ Finset.range (m + 1 + 1),
            (-1 : ℤ) ^ (m + 1 + j) * Nat.choose (m + 1) j *
              Nat.choose (r + j) (q + 1)) =
            (∑ j ∈ Finset.range (m + 1),
              f j * ((Nat.choose (r + j + 1) (q + 1) : ℤ) -
                Nat.choose (r + j) (q + 1))) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, Nat.cast_one]
          have hshift :
              (∑ j ∈ Finset.range (m + 1),
                  (-1 : ℤ) ^ (m + 1 + (j + 1)) * Nat.choose (m + 1) (j + 1) *
                    Nat.choose (r + (j + 1)) (q + 1)) =
                (∑ j ∈ Finset.range (m + 1),
                    f j * Nat.choose (r + j + 1) (q + 1)) -
                  (∑ j ∈ Finset.range (m + 1),
                    f (j + 1) * Nat.choose (r + j + 1) (q + 1)) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            rw [Nat.choose_succ_succ]
            change
              (-1 : ℤ) ^ (m + 1 + (j + 1)) *
                    (Nat.choose m j + Nat.choose m (j + 1)) *
                    Nat.choose (r + (j + 1)) (q + 1) =
                f j * Nat.choose (r + j + 1) (q + 1) -
                  f (j + 1) * Nat.choose (r + j + 1) (q + 1)
            simp only [f]
            rw [show m + 1 + (j + 1) = m + j + 2 by omega,
              pow_succ, pow_succ]
            ring_nf
          rw [hshift]
          have htail :
              (∑ j ∈ Finset.range (m + 1),
                  f (j + 1) * Nat.choose (r + j + 1) (q + 1)) +
                  f 0 * Nat.choose r (q + 1) =
                ∑ j ∈ Finset.range (m + 1),
                  f j * Nat.choose (r + j) (q + 1) := by
            let g : ℕ → ℤ := fun j => f j * Nat.choose (r + j) (q + 1)
            calc
              (∑ j ∈ Finset.range (m + 1),
                  f (j + 1) * Nat.choose (r + j + 1) (q + 1)) +
                    f 0 * Nat.choose r (q + 1) =
                  ∑ j ∈ Finset.range (m + 2), g j := by
                    rw [Finset.sum_range_succ' g (m + 1)]
                    rfl
              _ = (∑ j ∈ Finset.range (m + 1), g j) + g (m + 1) := by
                    rw [Finset.sum_range_succ]
              _ = ∑ j ∈ Finset.range (m + 1),
                    f j * Nat.choose (r + j) (q + 1) := by
                    simp [g, f]
          have hzero :
              (-1 : ℤ) ^ (m + 1 + 0) * Nat.choose r (q + 1) =
                -f 0 * Nat.choose r (q + 1) := by
            simp [f, pow_succ]
          norm_num only [mul_one, add_zero, zero_add]
          rw [hzero]
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib]
          linear_combination -htail
        _ = ∑ j ∈ Finset.range (m + 1),
              f j * Nat.choose (r + j) q := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hpascal]
        _ = Nat.choose r (q - m) := by
          exact ih q hmq'
        _ = Nat.choose r (q + 1 - (m + 1)) := by
          congr 2
          omega

lemma choose_rectangle (n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n - i) :
    Nat.choose (2 * n - i) j * Nat.choose (2 * n - (i + j)) n =
      Nat.choose (2 * n - i) n * Nat.choose (n - i) j := by
  have hjN : j ≤ 2 * n - i := by omega
  have hnjN : n + j ≤ 2 * n - i := by omega
  have hjnj : j ≤ n + j := Nat.le_add_left j n
  have hnnj : n ≤ n + j := Nat.le_add_right n j
  have hfirst := Nat.choose_mul (n := 2 * n - i) (k := n + j) (s := j) hjnj
  have hsecond := Nat.choose_mul (n := 2 * n - i) (k := n + j) (s := n) hnnj
  rw [show 2 * n - i - j = 2 * n - (i + j) by omega,
    show n + j - j = n by omega] at hfirst
  rw [show 2 * n - i - n = n - i by omega,
    show n + j - n = j by omega] at hsecond
  have hsym : Nat.choose (n + j) j = Nat.choose (n + j) n := by
    simpa [show n + j - n = j by omega] using Nat.choose_symm hnnj
  rw [hsym] at hfirst
  exact hfirst.symm.trans hsecond

def refinedWeight (n k : ℕ) : ℕ :=
  Nat.choose (n + k) n * Nat.choose (2 * n - k) n

lemma refinedWeight_linear_system (n i : ℕ) (hi : i ≤ n) :
    (∑ j ∈ Finset.range (n - i + 1),
        (-1 : ℤ) ^ (n + (i + j)) * Nat.choose (2 * n - i) j *
          refinedWeight n (i + j)) =
      refinedWeight n i := by
  have hfactor (j : ℕ) (hj : j ∈ Finset.range (n - i + 1)) :
      (Nat.choose (2 * n - i) j : ℤ) * refinedWeight n (i + j) =
        Nat.choose (2 * n - i) n *
          (Nat.choose (n - i) j * Nat.choose (n + i + j) n) := by
    have hj' : j ≤ n - i := by simpa using hj
    simp only [refinedWeight]
    rw [show n + (i + j) = n + i + j by omega]
    have hrect := choose_rectangle n i j hi hj'
    calc
      (Nat.choose (2 * n - i) j : ℤ) *
            ((Nat.choose (n + i + j) n : ℤ) * Nat.choose (2 * n - (i + j)) n) =
          (Nat.choose (n + i + j) n : ℤ) *
            (Nat.choose (2 * n - i) j * Nat.choose (2 * n - (i + j)) n) := by ring
      _ = (Nat.choose (n + i + j) n : ℤ) *
            (Nat.choose (2 * n - i) n * Nat.choose (n - i) j) := by
          exact_mod_cast congrArg (fun x => Nat.choose (n + i + j) n * x) hrect
      _ = (Nat.choose (2 * n - i) n : ℤ) *
            (Nat.choose (n - i) j * Nat.choose (n + i + j) n) := by ring
  calc
    (∑ j ∈ Finset.range (n - i + 1),
        (-1 : ℤ) ^ (n + (i + j)) * Nat.choose (2 * n - i) j *
          refinedWeight n (i + j)) =
      (Nat.choose (2 * n - i) n : ℤ) *
        ∑ j ∈ Finset.range (n - i + 1),
          (-1 : ℤ) ^ ((n - i) + j) * Nat.choose (n - i) j *
            Nat.choose (n + i + j) n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hsign : (-1 : ℤ) ^ (n + (i + j)) = (-1 : ℤ) ^ ((n - i) + j) := by
        rw [show n + (i + j) = (n - i + j) + 2 * i by omega, pow_add]
        simp
      calc
        (-1 : ℤ) ^ (n + (i + j)) * Nat.choose (2 * n - i) j *
              refinedWeight n (i + j) =
            (-1 : ℤ) ^ (n + (i + j)) *
              ((Nat.choose (2 * n - i) j : ℤ) * refinedWeight n (i + j)) := by ring
        _ = (-1 : ℤ) ^ (n + (i + j)) *
              (Nat.choose (2 * n - i) n *
                (Nat.choose (n - i) j * Nat.choose (n + i + j) n)) := by
            rw [hfactor j hj]
        _ = (Nat.choose (2 * n - i) n : ℤ) *
              ((-1 : ℤ) ^ ((n - i) + j) * Nat.choose (n - i) j *
                Nat.choose (n + i + j) n) := by
            rw [hsign]
            ring
    _ = (Nat.choose (2 * n - i) n : ℤ) * Nat.choose (n + i) (n - (n - i)) := by
      rw [alternating_choose_shift (n - i) (n + i) n (by omega)]
    _ = refinedWeight n i := by
      rw [show n - (n - i) = i by omega]
      have hsym : Nat.choose (n + i) i = Nat.choose (n + i) n := by
        simpa [show n + i - n = i by omega] using
          Nat.choose_symm (by omega : n ≤ n + i)
      rw [hsym]
      simp [refinedWeight]
      ring

end Submission.Helpers
