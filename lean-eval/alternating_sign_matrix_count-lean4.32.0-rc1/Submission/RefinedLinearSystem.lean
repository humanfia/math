import Submission.EndpointExpansion
import Submission.RefinedPolynomial

open scoped BigOperators

namespace Submission.Helpers

lemma alternating_choose_shift_all
    (m r q : ℕ) :
    (∑ j ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (m + j) * Nat.choose m j *
          Nat.choose (r + j) q) =
      if m ≤ q then Nat.choose r (q - m) else 0 := by
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
      cases q with
      | zero =>
          have halt :=
            Int.alternating_sum_range_choose (n := m + 1)
          calc
            (∑ j ∈ Finset.range (m + 1 + 1),
                (-1 : ℤ) ^ (m + 1 + j) *
                  Nat.choose (m + 1) j *
                  Nat.choose (r + j) 0) =
                (-1 : ℤ) ^ (m + 1) *
                  ∑ j ∈ Finset.range (m + 1 + 1),
                    (-1 : ℤ) ^ j * Nat.choose (m + 1) j := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
              rw [pow_add]
              ring
            _ = 0 := by
              rw [halt]
              simp
            _ = if m + 1 ≤ 0 then
                  Nat.choose r (0 - (m + 1)) else 0 := by
              simp
      | succ q =>
          let f : ℕ → ℤ := fun j =>
            (-1 : ℤ) ^ (m + j) * Nat.choose m j
          have hpascal (j : ℕ) :
              (Nat.choose (r + j + 1) (q + 1) : ℤ) -
                    Nat.choose (r + j) (q + 1) =
                Nat.choose (r + j) q := by
            rw [Nat.choose_succ_succ]
            push_cast
            ring
          have hstep :
              (∑ j ∈ Finset.range (m + 1 + 1),
                  (-1 : ℤ) ^ (m + 1 + j) *
                    Nat.choose (m + 1) j *
                    Nat.choose (r + j) (q + 1)) =
                ∑ j ∈ Finset.range (m + 1),
                  f j * Nat.choose (r + j) q := by
            calc
              (∑ j ∈ Finset.range (m + 1 + 1),
                  (-1 : ℤ) ^ (m + 1 + j) *
                    Nat.choose (m + 1) j *
                    Nat.choose (r + j) (q + 1)) =
                  ∑ j ∈ Finset.range (m + 1),
                    f j *
                      ((Nat.choose (r + j + 1) (q + 1) : ℤ) -
                        Nat.choose (r + j) (q + 1)) := by
                rw [Finset.sum_range_succ']
                simp only [Nat.choose_zero_right, Nat.cast_one]
                have hshift :
                    (∑ j ∈ Finset.range (m + 1),
                        (-1 : ℤ) ^ (m + 1 + (j + 1)) *
                          Nat.choose (m + 1) (j + 1) *
                          Nat.choose (r + (j + 1)) (q + 1)) =
                      (∑ j ∈ Finset.range (m + 1),
                          f j * Nat.choose (r + j + 1) (q + 1)) -
                        ∑ j ∈ Finset.range (m + 1),
                          f (j + 1) *
                            Nat.choose (r + j + 1) (q + 1) := by
                  rw [← Finset.sum_sub_distrib]
                  apply Finset.sum_congr rfl
                  intro j _
                  rw [Nat.choose_succ_succ]
                  change
                    (-1 : ℤ) ^ (m + 1 + (j + 1)) *
                          (Nat.choose m j + Nat.choose m (j + 1)) *
                          Nat.choose (r + (j + 1)) (q + 1) =
                      f j * Nat.choose (r + j + 1) (q + 1) -
                        f (j + 1) *
                          Nat.choose (r + j + 1) (q + 1)
                  simp only [f]
                  rw [show m + 1 + (j + 1) = m + j + 2 by omega,
                    pow_succ, pow_succ]
                  ring_nf
                rw [hshift]
                have htail :
                    (∑ j ∈ Finset.range (m + 1),
                        f (j + 1) *
                          Nat.choose (r + j + 1) (q + 1)) +
                        f 0 * Nat.choose r (q + 1) =
                      ∑ j ∈ Finset.range (m + 1),
                        f j * Nat.choose (r + j) (q + 1) := by
                  let g : ℕ → ℤ := fun j =>
                    f j * Nat.choose (r + j) (q + 1)
                  calc
                    (∑ j ∈ Finset.range (m + 1),
                        f (j + 1) *
                          Nat.choose (r + j + 1) (q + 1)) +
                          f 0 * Nat.choose r (q + 1) =
                        ∑ j ∈ Finset.range (m + 2), g j := by
                          rw [Finset.sum_range_succ' g (m + 1)]
                          rfl
                    _ = (∑ j ∈ Finset.range (m + 1), g j) +
                          g (m + 1) := by
                        rw [Finset.sum_range_succ]
                    _ = ∑ j ∈ Finset.range (m + 1),
                          f j * Nat.choose (r + j) (q + 1) := by
                        simp [g, f]
                have hzero :
                    (-1 : ℤ) ^ (m + 1 + 0) *
                        Nat.choose r (q + 1) =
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
                intro j _
                rw [hpascal]
          rw [hstep]
          change
            (∑ j ∈ Finset.range (m + 1),
                (-1 : ℤ) ^ (m + j) * Nat.choose m j *
                  Nat.choose (r + j) q) = _
          rw [ih q]
          by_cases hmq : m ≤ q
          · simp [hmq]
          · have hsucc : ¬m + 1 ≤ q + 1 := by omega
            simp [hmq, hsucc]

lemma alternating_choose_decreasing
    (n i j : ℕ) (hi : i ≤ n) :
    (∑ r ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ r * Nat.choose i r *
          Nat.choose (2 * n - r) j) =
      if i ≤ j then Nat.choose (2 * n - i) (j - i) else 0 := by
  rw [← Finset.sum_range_reflect
    (fun r =>
      (-1 : ℤ) ^ r * Nat.choose i r *
        Nat.choose (2 * n - r) j) (i + 1)]
  calc
    (∑ r ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i + 1 - 1 - r) *
          Nat.choose i (i + 1 - 1 - r) *
          Nat.choose (2 * n - (i + 1 - 1 - r)) j) =
        ∑ r ∈ Finset.range (i + 1),
          (-1 : ℤ) ^ (i + r) * Nat.choose i r *
            Nat.choose (2 * n - i + r) j := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrle : r ≤ i := by simpa using hr
      have hchoose :
          Nat.choose i (i - r) = Nat.choose i r := by
        simpa [Nat.sub_sub_self hrle] using
          Nat.choose_symm hrle
      have hsign :
          (-1 : ℤ) ^ (i - r) = (-1 : ℤ) ^ (i + r) := by
        rw [show i + r = i - r + 2 * r by omega, pow_add]
        simp
      rw [show i + 1 - 1 - r = i - r by omega,
        hchoose, hsign]
      congr 3
      omega
    _ = if i ≤ j then Nat.choose (2 * n - i) (j - i) else 0 := by
      exact alternating_choose_shift_all i (2 * n - i) j

end Submission.Helpers
