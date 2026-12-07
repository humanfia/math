import ChallengeDeps
import Submission.Helpers
import Mathlib
open Imo2021P1

namespace Submission

/-- IMO 2021 Problem 1.

We prove that for `n ≥ 100` the graph on `{n, …, 2n}` joining two numbers whose sum is a
perfect square is not bipartite: it contains a triangle.  Writing `m = ⌊√n⌋` and
`t = m - 3 ≥ 7`, the three numbers
`v₁ = 2t² + 4t`, `v₀ = 2t² + 8t + 9`, `v₂ = 2t² + 12t + 16`
all lie in `[n, 2n]`, are pairwise distinct, and satisfy
`v₀ + v₁ = (2t+3)²`, `v₁ + v₂ = (2t+4)²`, `v₂ + v₀ = (2t+5)²`.
Colouring the numbers of `[n, 2n]` by the pile they belong to, two of the three numbers get
the same colour, which is a pair in one pile with square sum. -/
theorem imo2021_p1 :
    ∀ n : ℕ, 100 ≤ n → ∀ (A) (_ : A ⊆ Finset.Icc n (2 * n)),
    (∃ (a : _) (_ : a ∈ A) (b : _) (_ : b ∈ A), a ≠ b ∧ ∃ k : ℕ, a + b = k ^ 2) ∨
    ∃ (a : _) (_ : a ∈ Finset.Icc n (2 * n) \ A) (b : _) (_ : b ∈ Finset.Icc n (2 * n) \ A),
      a ≠ b ∧ ∃ k : ℕ, a + b = k ^ 2 := by
  intro n hn A _hA
  -- `m = ⌊√n⌋ ≥ 10`, and `t = m - 3 ≥ 7` with `(t+3)² ≤ n < (t+4)²`.
  have h10 : 10 ≤ Nat.sqrt n := by
    have h : Nat.sqrt 100 ≤ Nat.sqrt n := Nat.sqrt_le_sqrt hn
    have h100 : Nat.sqrt 100 = 10 := by norm_num
    omega
  obtain ⟨t, ht3, ht7⟩ : ∃ t : ℕ, t + 3 = Nat.sqrt n ∧ 7 ≤ t :=
    ⟨Nat.sqrt n - 3, by omega, by omega⟩
  have hnlo : (t + 3) ^ 2 ≤ n := by rw [ht3]; exact Nat.sqrt_le' n
  have hnhi : n < (t + 4) ^ 2 := by
    have h4 : t + 4 = Nat.sqrt n + 1 := by omega
    rw [h4]
    simpa using Nat.lt_succ_sqrt' n
  -- the three numbers
  set v0 : ℕ := 2 * t ^ 2 + 8 * t + 9 with hv0
  set v1 : ℕ := 2 * t ^ 2 + 4 * t with hv1
  set v2 : ℕ := 2 * t ^ 2 + 12 * t + 16 with hv2
  have hv1v0 : v1 < v0 := by rw [hv0, hv1]; nlinarith
  have hv0v2 : v0 < v2 := by rw [hv0, hv2]; nlinarith
  have hv1v2 : v1 < v2 := lt_trans hv1v0 hv0v2
  -- pairwise sums are perfect squares
  have h01 : v0 + v1 = (2 * t + 3) ^ 2 := by rw [hv0, hv1]; ring
  have h12 : v1 + v2 = (2 * t + 4) ^ 2 := by rw [hv1, hv2]; ring
  have h20 : v2 + v0 = (2 * t + 5) ^ 2 := by rw [hv2, hv0]; ring
  -- they all lie in `[n, 2n]`
  have hIcc0 : v0 ∈ Finset.Icc n (2 * n) := by
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rw [hv0]; nlinarith
    · rw [hv0]; nlinarith
  have hIcc1 : v1 ∈ Finset.Icc n (2 * n) := by
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rw [hv1]; nlinarith
    · rw [hv1]; nlinarith
  have hIcc2 : v2 ∈ Finset.Icc n (2 * n) := by
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rw [hv2]; nlinarith
    · rw [hv2]; nlinarith
  have hmem : ∀ x ∈ Finset.Icc n (2 * n), x ∉ A → x ∈ Finset.Icc n (2 * n) \ A :=
    fun x hx hx' => Finset.mem_sdiff.mpr ⟨hx, hx'⟩
  -- pigeonhole on the three numbers: two lie in the same pile
  by_cases h0 : v0 ∈ A
  · by_cases h1 : v1 ∈ A
    · exact Or.inl ⟨v0, h0, v1, h1, hv1v0.ne', ⟨2 * t + 3, h01⟩⟩
    · by_cases h2 : v2 ∈ A
      · exact Or.inl ⟨v2, h2, v0, h0, hv0v2.ne', ⟨2 * t + 5, h20⟩⟩
      · exact Or.inr ⟨v1, hmem v1 hIcc1 h1, v2, hmem v2 hIcc2 h2, hv1v2.ne, ⟨2 * t + 4, h12⟩⟩
  · by_cases h1 : v1 ∈ A
    · by_cases h2 : v2 ∈ A
      · exact Or.inl ⟨v1, h1, v2, h2, hv1v2.ne, ⟨2 * t + 4, h12⟩⟩
      · exact Or.inr ⟨v0, hmem v0 hIcc0 h0, v2, hmem v2 hIcc2 h2, hv0v2.ne, ⟨2 * t + 5, by omega⟩⟩
    · exact Or.inr ⟨v0, hmem v0 hIcc0 h0, v1, hmem v1 hIcc1 h1, hv1v0.ne', ⟨2 * t + 3, h01⟩⟩

end Submission
