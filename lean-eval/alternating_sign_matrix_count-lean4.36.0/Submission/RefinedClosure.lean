import Submission.RefinedLinearSystem

open scoped BigOperators

namespace Submission.Helpers

lemma refinedEndpointValue_parity_reverse
    (n r : ℕ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        (-1 : ℤ) ^ n *
          generalizedTriangleCount (n + 1) (rotateBottom bottom)) :
    refinedEndpointValue n ((n : ℤ) - r) =
      (-1 : ℤ) ^ n * refinedEndpointValue n ((r : ℤ) - n) := by
  have h := refinedEndpointValue_neg n ((-1 : ℤ) ^ n) hcyclic
    ((n : ℤ) - r)
  have harg : -((n : ℤ) - r) = (r : ℤ) - n := by
    ring
  rw [harg] at h
  have hsquare :
      ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by
    rw [← pow_add]
    simp
  calc
    refinedEndpointValue n ((n : ℤ) - r) =
        (((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n)) *
          refinedEndpointValue n ((n : ℤ) - r) := by
      rw [hsquare, one_mul]
    _ = (-1 : ℤ) ^ n *
        (((-1 : ℤ) ^ n) *
          refinedEndpointValue n ((n : ℤ) - r)) := by ring
    _ = (-1 : ℤ) ^ n *
        refinedEndpointValue n ((r : ℤ) - n) := by rw [← h]

lemma alternating_choose_decreasing_rat
    (n i j : ℕ) (hi : i ≤ n) :
    (∑ r ∈ Finset.range (i + 1),
        (-1 : ℚ) ^ r * Nat.choose i r *
          Nat.choose (2 * n - r) j) =
      if i ≤ j then Nat.choose (2 * n - i) (j - i) else 0 := by
  exact_mod_cast alternating_choose_decreasing n i j hi

lemma topRefinedCount_linear_system_of_cyclic
    (n : ℕ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        (-1 : ℤ) ^ n *
          generalizedTriangleCount (n + 1) (rotateBottom bottom))
    (i : ℕ) (hi : i ≤ n) :
    (∑ k : Fin (n + 1),
        (topRefinedCount n k : ℤ) *
          ((-1 : ℤ) ^ (n + k.1) *
            (if i ≤ k.1 then
              Nat.choose (2 * n - i) (k.1 - i)
            else 0))) =
      (topRefinedCount n ⟨i, by omega⟩ : ℤ) := by
  let ii : Fin (n + 1) := ⟨i, by omega⟩
  have hterm (r : ℕ) (hr : r ∈ Finset.range (i + 1)) :
      (-1 : ℚ) ^ r * Nat.choose i r *
          refinedEndpointValue n ((n : ℤ) - r) =
        ∑ k : Fin (n + 1),
          (topRefinedCount n k : ℚ) *
            ((-1 : ℚ) ^ (n + k.1) *
              ((-1 : ℚ) ^ r * Nat.choose i r *
                Nat.choose (2 * n - r) k.1)) := by
    have hrle : r ≤ i := by simpa using hr
    have hparity :
        (refinedEndpointValue n ((n : ℤ) - r) : ℚ) =
          (-1 : ℚ) ^ n *
            refinedEndpointValue n ((r : ℤ) - n) := by
      exact_mod_cast refinedEndpointValue_parity_reverse n r hcyclic
    have harg :
        (((((r : ℤ) - n : ℤ) : ℚ)) - (n : ℕ)) =
          -(((2 * n - r : ℕ) : ℚ)) := by
      push_cast
      rw [Nat.cast_sub (by omega : r ≤ 2 * n)]
      norm_num
      ring
    rw [hparity, refinedEndpointExpansion n ((r : ℤ) - n), harg]
    calc
      (-1 : ℚ) ^ r * Nat.choose i r *
          ((-1 : ℚ) ^ n *
            ∑ k : Fin (n + 1),
              (topRefinedCount n k : ℚ) *
                Ring.multichoose (-(((2 * n - r : ℕ) : ℚ))) k.1) =
          ((-1 : ℚ) ^ r * Nat.choose i r * (-1 : ℚ) ^ n) *
            ∑ k : Fin (n + 1),
              (topRefinedCount n k : ℚ) *
                Ring.multichoose (-(((2 * n - r : ℕ) : ℚ))) k.1 := by ring
      _ = ∑ k : Fin (n + 1),
          ((-1 : ℚ) ^ r * Nat.choose i r * (-1 : ℚ) ^ n) *
            ((topRefinedCount n k : ℚ) *
              Ring.multichoose (-(((2 * n - r : ℕ) : ℚ))) k.1) := by
        rw [Finset.mul_sum]
      _ = ∑ k : Fin (n + 1),
          (topRefinedCount n k : ℚ) *
            ((-1 : ℚ) ^ (n + k.1) *
              ((-1 : ℚ) ^ r * Nat.choose i r *
                Nat.choose (2 * n - r) k.1)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [multichoose_neg_natCast_eq_choose, pow_add]
        ring
  have hrat :
      (topRefinedCount n ii : ℚ) =
        ∑ k : Fin (n + 1),
          (topRefinedCount n k : ℚ) *
            ((-1 : ℚ) ^ (n + k.1) *
              (if i ≤ k.1 then
                Nat.choose (2 * n - i) (k.1 - i)
              else 0)) := by
    calc
      (topRefinedCount n ii : ℚ) =
          ∑ r ∈ Finset.range (i + 1),
            (-1 : ℚ) ^ r * Nat.choose i r *
              refinedEndpointValue n ((n : ℤ) - r) := by
        simpa [ii] using topRefinedCount_newton_coefficient
          refinedEndpointExpansion n ii
      _ = ∑ r ∈ Finset.range (i + 1),
          ∑ k : Fin (n + 1),
            (topRefinedCount n k : ℚ) *
              ((-1 : ℚ) ^ (n + k.1) *
                ((-1 : ℚ) ^ r * Nat.choose i r *
                  Nat.choose (2 * n - r) k.1)) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact hterm r hr
      _ = ∑ k : Fin (n + 1),
          ∑ r ∈ Finset.range (i + 1),
            (topRefinedCount n k : ℚ) *
              ((-1 : ℚ) ^ (n + k.1) *
                ((-1 : ℚ) ^ r * Nat.choose i r *
                  Nat.choose (2 * n - r) k.1)) := by
        rw [Finset.sum_comm]
      _ = ∑ k : Fin (n + 1),
          (topRefinedCount n k : ℚ) *
            ((-1 : ℚ) ^ (n + k.1) *
              ∑ r ∈ Finset.range (i + 1),
                (-1 : ℚ) ^ r * Nat.choose i r *
                  Nat.choose (2 * n - r) k.1) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ k : Fin (n + 1),
          (topRefinedCount n k : ℚ) *
            ((-1 : ℚ) ^ (n + k.1) *
              (if i ≤ k.1 then
                Nat.choose (2 * n - i) (k.1 - i)
              else 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [alternating_choose_decreasing_rat n i k.1 hi]
  exact_mod_cast hrat.symm

end Submission.Helpers
