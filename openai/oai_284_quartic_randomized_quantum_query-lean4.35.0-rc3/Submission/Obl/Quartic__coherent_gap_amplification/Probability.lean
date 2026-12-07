import Submission.Obl.Quartic__quantum_list_verification.Probability

set_option autoImplicit false

namespace Submission.Obl.Quartic__coherent_gap_amplification

open Finset
open Submission.Obl.Quartic__randomized_totalization
open Submission.Obl.Quartic__quantum_list_verification

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

/-- Products of functions of independent coordinates factor. -/
theorem expect_pi_product (μ : ι → Law α) (f : ι → α → ℝ) :
    (Law.pi μ).expect (fun u => ∏ i, f i (u i)) = ∏ i, (μ i).expect (f i) := by
  simp only [Law.expect, Law.pi, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : ι) (a : α) => (μ i).weight a * f i a)).symm

/-- Distinct coordinates of a product law are independent. -/
theorem expect_pi_pair (μ : ι → Law α) {i j : ι} (hij : i ≠ j)
    (f g : α → ℝ) :
    (Law.pi μ).expect (fun u => f (u i) * g (u j)) =
      (μ i).expect f * (μ j).expect g := by
  rw [Law.expect_resample μ i]
  simp only [Function.update_self, Function.update_of_ne hij.symm]
  simp_rw [mul_comm (f _) (g _), Law.expect_mul]
  simp_rw [mul_comm (g _) ((μ i).expect f)]
  rw [Law.expect_mul, pi_expect_eval]

/-- A second-moment bound requiring only that each sample lie in [0,1]. -/
theorem second_moment_le (μ : Law α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (r : ℕ) :
    (Law.pi (fun _ : Fin r => μ)).expect
      (fun u => ((∑ i, f (u i)) - (r : ℝ) * μ.expect f) ^ 2) ≤ r := by
  let p := μ.expect f
  have hp0 : 0 ≤ p := Law.expect_nonneg μ (fun a => (hf a).1)
  have hp1 : p ≤ 1 := Law.expect_le_const μ (fun a => (hf a).2)
  have hcenter : μ.expect (fun a => f a - p) = 0 := by simp [p]
  have hdiag : μ.expect (fun a => (f a - p) ^ 2) ≤ 1 := by
    apply Law.expect_le_const
    intro a
    have h₀ : 0 ≤ 1 - (f a - p) := by linarith [(hf a).2]
    have h₁ : 0 ≤ 1 + (f a - p) := by linarith [(hf a).1]
    nlinarith [mul_nonneg h₀ h₁]
  have hsum (u : Fin r → α) :
      (∑ i, f (u i)) - (r : ℝ) * p = ∑ i, (f (u i) - p) := by
    simp [Finset.sum_sub_distrib]
  simp_rw [show μ.expect f = p from rfl, hsum, pow_two, Finset.sum_mul,
    Finset.mul_sum, Law.expect_sum]
  calc
    _ ≤ ∑ i : Fin r, ∑ j : Fin r, if i = j then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i = j
      · subst j
        simp only [ite_true, ← pow_two]
        rw [pi_expect_eval (fun _ : Fin r => μ) i (fun a => (f a - p) ^ 2)]
        exact hdiag
      · rw [if_neg hij, expect_pi_pair (fun _ : Fin r => μ) hij
          (fun a => f a - p) (fun a => f a - p), hcenter, zero_mul]
    _ = r := by simp

/-- The threshold used for one constant-error block. -/
noncomputable def blockTest (f : α → Bool) (ε : ℝ) (r : ℕ)
    (u : Fin r → α) : Bool :=
  decide ((r : ℝ) * ε / 2 ≤ ∑ i, indicator (f (u i) = true))

/-- A block of sufficiently many independent trials distinguishes the promised gap. -/
theorem block_error_le (μ : Law α) (f : α → Bool) (ε : ℝ)
    (hε : 0 < ε) (r : ℕ) (hr : 0 < r) (hlarge : 256 ≤ (r : ℝ) * ε ^ 2)
    (b : Bool)
    (hgap : if b then ε ≤ μ.expect (fun a => indicator (f a = true))
      else μ.expect (fun a => indicator (f a = true)) ≤ ε / 4) :
    (Law.pi (fun _ : Fin r => μ)).expect
      (fun u => indicator (blockTest f ε r u ≠ b)) ≤ 1 / 16 := by
  let p := μ.expect (fun a => indicator (f a = true))
  let ν := Law.pi (fun _ : Fin r => μ)
  let t : ℝ := (r : ℝ) * ε / 4
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have ht : 0 < t := by dsimp [t]; positivity
  have hprod : 0 ≤ (r : ℝ) * ε := mul_nonneg hrpos.le hε.le
  have hmoment := second_moment_le μ (fun a => indicator (f a = true))
    (fun a => ⟨indicator_nonneg _, indicator_le_one _⟩) r
  have hpoint (u : Fin r → α) :
      t ^ 2 * indicator (blockTest f ε r u ≠ b) ≤
        ((∑ i, indicator (f (u i) = true)) - (r : ℝ) * p) ^ 2 := by
    by_cases he : blockTest f ε r u ≠ b
    · rw [indicator_eq_ite, if_pos he, mul_one]
      cases b with
      | false =>
        have hu : (r : ℝ) * ε / 2 ≤ ∑ i, indicator (f (u i) = true) := by
          simpa [blockTest] using he
        have hp : p ≤ ε / 4 := hgap
        have hdev : t ≤ (∑ i, indicator (f (u i) = true)) - (r : ℝ) * p := by
          have := mul_le_mul_of_nonneg_left hp hrpos.le
          dsimp [t]
          linarith
        nlinarith
      | true =>
        have hu : (∑ i, indicator (f (u i) = true)) < (r : ℝ) * ε / 2 := by
          simpa [blockTest, not_le] using he
        have hp : ε ≤ p := hgap
        have hdev : t ≤ (r : ℝ) * p - ∑ i, indicator (f (u i) = true) := by
          have := mul_le_mul_of_nonneg_left hp hrpos.le
          dsimp [t]
          linarith
        nlinarith
    · rw [indicator_eq_ite, if_neg he, mul_zero]
      exact sq_nonneg _
  have hmarkov := ν.expect_mono hpoint
  rw [Law.expect_mul] at hmarkov
  have hbig : 16 * (r : ℝ) ≤ t ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hlarge hrpos.le
    dsimp [t]
    nlinarith
  have he0 : 0 ≤ ν.expect (fun u => indicator (blockTest f ε r u ≠ b)) :=
    ν.expect_nonneg (fun _ => indicator_nonneg _)
  have hh := mul_le_mul_of_nonneg_right hbig he0
  change ν.expect (fun u => indicator (blockTest f ε r u ≠ b)) ≤ _
  change ν.expect (fun u => ((∑ i, indicator (f (u i) = true)) - (r : ℝ) * p)^2) ≤ _ at hmoment
  nlinarith

end Submission.Obl.Quartic__coherent_gap_amplification
