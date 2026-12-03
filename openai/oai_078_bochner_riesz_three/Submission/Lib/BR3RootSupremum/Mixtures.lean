/-
Adapted from: here:o063
Finite root suprema, conditional compositions, and limiting saturation.
Written in this workspace. No saturated predecessor or coherent path is asserted.
-/

import Submission.Lib.BR3CapRoot

namespace Submission.Lib.BR3RootSupremum

open Finset
open Submission.Lib.BR3Transport

/-- Entropy of a finite mixture when the mixture index is retained. -/
theorem massEntropy_join {I J : Type*} [Fintype I] [Fintype J]
    (π : J → ℝ) (p : J → I → ℝ) (hprob : ∀ j, ∑ i, p j i = 1) :
    massEntropy (fun ji : J × I => π ji.1 * p ji.1 ji.2) =
      massEntropy π + ∑ j, π j * massEntropy (p j) := by
  simp only [massEntropy, Fintype.sum_prod_type, Real.negMulLog_mul,
    sum_add_distrib, ← sum_mul, ← mul_sum, hprob, one_mul]


/-- The same identity allows a different finite alphabet in every part. -/
theorem massEntropy_sigma {J : Type*} [Fintype J] {K : J → Type*} [∀ j, Fintype (K j)]
    (π : J → ℝ) (p : ∀ j, K j → ℝ) (hprob : ∀ j, ∑ k, p j k = 1) :
    massEntropy (fun jk : Sigma K => π jk.1 * p jk.1 jk.2) =
      massEntropy π + ∑ j, π j * massEntropy (p j) := by
  simp only [massEntropy, Fintype.sum_sigma, Real.negMulLog_mul,
    sum_add_distrib, ← sum_mul, ← mul_sum, hprob, one_mul]

/-- Exact information chain rule for a family of normalized finite tables.
The output label keeps both the mixture index and the local root label. -/
theorem tableInformation_join {I J : Type*} [Fintype I] [Fintype J]
    {K : J → Type*} [∀ j, Fintype (K j)]
    (π : J → ℝ) (p : ∀ j, I → K j → ℝ) (hprob : ∀ j, ∑ i, ∑ k, p j i k = 1) :
    tableInformation (fun i (jk : Sigma K) => π jk.1 * p jk.1 i jk.2) =
      tableInformation (fun i j => π j * ∑ k, p j i k) +
        ∑ j, π j * tableInformation (p j) := by
  classical
  have hrows : (fun i => ∑ jk : Sigma K, π jk.1 * p jk.1 i jk.2) =
      (fun i => ∑ j, π j * ∑ k, p j i k) := by
    ext i
    simp only [Fintype.sum_sigma, ← mul_sum]
  have hcols : massEntropy (fun jk : Sigma K => ∑ i, π jk.1 * p jk.1 i jk.2) =
      massEntropy π + ∑ j, π j * massEntropy (fun k => ∑ i, p j i k) := by
    simp_rw [← mul_sum]
    exact massEntropy_sigma π (fun j k => ∑ i, p j i k)
      (fun j => by rw [sum_comm]; exact hprob j)
  have hjoint : massEntropy (Function.uncurry (fun i (jk : Sigma K) => π jk.1 * p jk.1 i jk.2)) =
      massEntropy π + ∑ j, π j * massEntropy (Function.uncurry (p j)) := by
    have hh := massEntropy_sigma π (fun j (ik : I × K j) => p j ik.1 ik.2)
      (fun j => by simpa only [Fintype.sum_prod_type] using hprob j)
    change _ = _ + ∑ j, π j * massEntropy (Function.uncurry (p j)) at hh
    rw [← hh]
    simp only [massEntropy, Fintype.sum_prod_type, Fintype.sum_sigma, Function.uncurry_apply_pair]
    rw [sum_comm]
  have hparentcols : massEntropy (fun j => ∑ i, π j * ∑ k, p j i k) = massEntropy π := by
    simp_rw [← mul_sum, hprob, mul_one]
  have hparentjoint : massEntropy (Function.uncurry (fun i j => π j * ∑ k, p j i k)) =
      massEntropy π + ∑ j, π j * massEntropy (fun i => ∑ k, p j i k) := by
    have hh := massEntropy_join π (fun j i => ∑ k, p j i k) hprob
    rw [← hh]
    simp only [massEntropy, Fintype.sum_prod_type, Function.uncurry_apply_pair]
    rw [sum_comm]
  unfold tableInformation
  rw [hrows, hcols, hjoint, hparentcols, hparentjoint]
  simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  ring

/-- Finite conditional root tests compose with exactly the information cost
of the conditioning label. All tests use the same global particle coordinates. -/
theorem conditional_root_score_le {n : ℕ} {J : Type*} [Fintype J]
    {K : J → Type*} [∀ j, Fintype (K j)]
    {ρ γ L h : ℝ} {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (π : J → ℝ) (q : ∀ j, Fin n → K j → ℝ)
    (b a : ∀ j, K j → ℝ) (r z w : ∀ j, K j → ℂ)
    (hπ : ∀ j, 0 ≤ π j) (hq : ∀ j i k, 0 ≤ q j i k)
    (hprob : ∀ j, ∑ i, ∑ k, q j i k = 1)
    (hrow : ∀ i, ∑ j, π j * ∑ k, q j i k = μ i)
    (hshape : ∀ j k, 0 ≤ b j k ∧ b j k ≤ a j k ∧ a j k ≤ L ∧ ‖r j k‖ = 1)
    (hcompat : ∀ j i k, 0 < q j i k →
      InRectangle (V i) (z j k) (r j k) (ρ ^ b j k) (ρ ^ a j k) ∧
      InRectangle (A₀ i) (w j k) (r j k) (ρ ^ b j k) (ρ ^ a j k))
    (Hroot : RootBound ρ γ L μ V A₀ h) :
    (∑ j, π j * ((∑ i, ∑ k, q j i k * apertureWeight γ (b j k) (a j k)) -
      tableInformation (q j) / Real.log (1 / ρ))) ≤
      h + tableInformation (fun i j => π j * ∑ k, q j i k) / Real.log (1 / ρ) := by
  have hh := Hroot.test
    (fun i (jk : Sigma K) => π jk.1 * q jk.1 i jk.2)
    (fun jk => b jk.1 jk.2) (fun jk => a jk.1 jk.2)
    (fun jk => r jk.1 jk.2) (fun jk => z jk.1 jk.2) (fun jk => w jk.1 jk.2)
    (fun i jk => mul_nonneg (hπ jk.1) (hq jk.1 i jk.2))
    (fun i => by simpa only [Fintype.sum_sigma, ← mul_sum] using hrow i)
    (fun jk => hshape jk.1 jk.2)
    (fun i jk hij => hcompat jk.1 i jk.2
      (pos_of_mul_pos_right hij (hπ jk.1)))
  rw [tableInformation_join π q hprob] at hh
  have hweight : (∑ i, ∑ jk : Sigma K,
      (π jk.1 * q jk.1 i jk.2) * apertureWeight γ (b jk.1 jk.2) (a jk.1 jk.2)) =
      ∑ j, π j * ∑ i, ∑ k, q j i k * apertureWeight γ (b j k) (a j k) := by
    simp only [Fintype.sum_sigma, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum]
  rw [hweight] at hh
  simp only [mul_sub, ← mul_div_assoc, sum_sub_distrib, ← sum_div]
  rw [add_div] at hh
  linarith only [hh]

end Submission.Lib.BR3RootSupremum
