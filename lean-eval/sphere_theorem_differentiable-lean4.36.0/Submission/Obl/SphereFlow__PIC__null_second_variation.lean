import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC__null_second_variation.Coordinates
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC.null_second_variation`

Proposition 8 of Brendle–Schoen. At a null standard four-frame of an algebraic tensor with
nonnegative isotropic curvature, the second variation form on four vectors in the orthogonal
complement is nonnegative.

The proof (in the submodules) follows the second variation of the isotropic expression along
explicit curves of orthonormal frames. For `w` orthogonal to the frame `e` with Gram matrix
`G`, the Cayley frames `2 (1 + s² G)⁻¹ (e + s w) - e` are orthonormal for every `s`
(`Cayley.lean`). The isotropic expression along them has a second-order expansion with continuous
remainder (`Expansion.lean`). Adding the expansions at `e` and at `(e₁, -e₀, e₃, -e₂)`, the
second-order coefficient is `8 Hform R e w` when the frame is null (`Algebra.lean`). A nonnegative
function vanishing at `0` has a nonnegative second coefficient (`Variation.lean`).
-/

namespace Submission.Obl.SphereFlow__PIC__null_second_variation

/-- Restricting the double sum to the complement is the same as zeroing `w` off the complement. -/
lemma filter_sum_eq {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ) (r : Fin 4 → Fin n)
    (w : Fin 4 → Fin n → ℝ) :
    ∑ p ∈ (Finset.univ.filter (fun p : Fin n => 4 ≤ p.val)),
        ∑ q ∈ (Finset.univ.filter (fun p : Fin n => 4 ≤ p.val)), HS R r w p q =
      ∑ p, ∑ q, HS R r (fun a i => if 4 ≤ i.val then w a i else 0) p q := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_filter]
  split_ifs with hp
  · refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with hq
    · simp [HS, hp, hq]
    · simp [HS, hq]
  · symm
    exact Finset.sum_eq_zero fun q _ => by simp [HS, hp]

theorem main : ∀ (n : ℕ) (hn : 4 ≤ n) (R : Fin n → Fin n → Fin n → Fin n → ℝ), ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) → (∀ e : Fin 4 → Fin n → ℝ, (∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0) → 0 ≤ ((∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l))) → (R (Fin.castLE hn 0) (Fin.castLE hn 2) (Fin.castLE hn 0) (Fin.castLE hn 2) + R (Fin.castLE hn 0) (Fin.castLE hn 3) (Fin.castLE hn 0) (Fin.castLE hn 3) + R (Fin.castLE hn 1) (Fin.castLE hn 2) (Fin.castLE hn 1) (Fin.castLE hn 2) + R (Fin.castLE hn 1) (Fin.castLE hn 3) (Fin.castLE hn 1) (Fin.castLE hn 3) - 2 * R (Fin.castLE hn 0) (Fin.castLE hn 1) (Fin.castLE hn 2) (Fin.castLE hn 3)) = 0 → (∀ w : Fin 4 → Fin n → ℝ, 0 ≤ (∑ p ∈ (Finset.univ.filter (fun p : Fin n => 4 ≤ p.val)), ∑ q ∈ (Finset.univ.filter (fun p : Fin n => 4 ≤ p.val)), ((R (Fin.castLE hn 2) p (Fin.castLE hn 2) q + R (Fin.castLE hn 3) p (Fin.castLE hn 3) q) * (w 0 p * w 0 q + w 1 p * w 1 q) + (R (Fin.castLE hn 0) p (Fin.castLE hn 0) q + R (Fin.castLE hn 1) p (Fin.castLE hn 1) q) * (w 2 p * w 2 q + w 3 p * w 3 q) - 2 * (R (Fin.castLE hn 2) p (Fin.castLE hn 0) q + R (Fin.castLE hn 3) p (Fin.castLE hn 1) q) * (w 0 p * w 2 q + w 1 p * w 3 q) - 2 * (R (Fin.castLE hn 3) p (Fin.castLE hn 0) q - R (Fin.castLE hn 2) p (Fin.castLE hn 1) q) * (w 0 p * w 3 q - w 1 p * w 2 q) - 2 * R (Fin.castLE hn 2) (Fin.castLE hn 3) p q * w 0 p * w 1 q - 2 * R (Fin.castLE hn 0) (Fin.castLE hn 1) p q * w 2 p * w 3 q))) := by
  intro n hn R hR hPIC hnull w
  have hE : ON (fun a => std (Fin.castLE hn a)) := by
    intro c d
    by_cases h : c = d
    · subst h
      simp [std]
    · simp [std, Fin.castLE_inj, h, Ne.symm h]
  have hEnull : isoF R (fun a => std (Fin.castLE hn a)) = 0 := by
    simp only [isoF, Rm_std4]
    exact hnull
  have hw : ∀ a b, ∑ i, (fun a (i : Fin n) => if 4 ≤ i.val then w a i else 0) a i *
      (fun a => std (Fin.castLE hn a)) b i = 0 := by
    intro a b
    simp [std]
  have key := Hform_nonneg hR (fun e he => hPIC e he) hE hEnull hw
  rw [Hform_std, ← filter_sum_eq] at key
  exact key

end Submission.Obl.SphereFlow__PIC__null_second_variation

theorem Submission.SphereFlow.PIC.null_second_variation : ∀ (n : ℕ) (hn : 4 ≤ n) (R : Fin n → Fin n → Fin n → Fin n → ℝ), ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) → (∀ e : Fin 4 → Fin n → ℝ, (∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0) → 0 ≤ ((∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l))) → (R (Fin.castLE hn 0) (Fin.castLE hn 2) (Fin.castLE hn 0) (Fin.castLE hn 2) + R (Fin.castLE hn 0) (Fin.castLE hn 3) (Fin.castLE hn 0) (Fin.castLE hn 3) + R (Fin.castLE hn 1) (Fin.castLE hn 2) (Fin.castLE hn 1) (Fin.castLE hn 2) + R (Fin.castLE hn 1) (Fin.castLE hn 3) (Fin.castLE hn 1) (Fin.castLE hn 3) - 2 * R (Fin.castLE hn 0) (Fin.castLE hn 1) (Fin.castLE hn 2) (Fin.castLE hn 3)) = 0 → (∀ w : Fin 4 → Fin n → ℝ, 0 ≤ (∑ p ∈ (Finset.univ.filter (fun p : Fin n => 4 ≤ p.val)), ∑ q ∈ (Finset.univ.filter (fun p : Fin n => 4 ≤ p.val)), ((R (Fin.castLE hn 2) p (Fin.castLE hn 2) q + R (Fin.castLE hn 3) p (Fin.castLE hn 3) q) * (w 0 p * w 0 q + w 1 p * w 1 q) + (R (Fin.castLE hn 0) p (Fin.castLE hn 0) q + R (Fin.castLE hn 1) p (Fin.castLE hn 1) q) * (w 2 p * w 2 q + w 3 p * w 3 q) - 2 * (R (Fin.castLE hn 2) p (Fin.castLE hn 0) q + R (Fin.castLE hn 3) p (Fin.castLE hn 1) q) * (w 0 p * w 2 q + w 1 p * w 3 q) - 2 * (R (Fin.castLE hn 3) p (Fin.castLE hn 0) q - R (Fin.castLE hn 2) p (Fin.castLE hn 1) q) * (w 0 p * w 3 q - w 1 p * w 2 q) - 2 * R (Fin.castLE hn 2) (Fin.castLE hn 3) p q * w 0 p * w 1 q - 2 * R (Fin.castLE hn 0) (Fin.castLE hn 1) p q * w 2 p * w 3 q))) :=
  Submission.Obl.SphereFlow__PIC__null_second_variation.main
