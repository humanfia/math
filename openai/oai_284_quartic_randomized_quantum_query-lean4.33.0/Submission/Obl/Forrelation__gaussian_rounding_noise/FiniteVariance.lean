import Submission.Obl.Quartic__randomized_totalization.FiniteLaw

set_option autoImplicit false

namespace Submission.Obl.Forrelation__gaussian_rounding_noise

open Submission.Obl.Quartic__randomized_totalization

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Variance for a finite real-weighted probability law. -/
def finiteVariance (μ : Law α) (f : α → ℝ) : ℝ :=
  μ.expect (fun a => (f a - μ.expect f) ^ 2)

theorem finiteVariance_eq (μ : Law α) (f : α → ℝ) :
    finiteVariance μ f = μ.expect (fun a => (f a) ^ 2) - (μ.expect f) ^ 2 := by
  unfold finiteVariance
  simp_rw [show ∀ a, (f a - μ.expect f) ^ 2 =
    (f a) ^ 2 - 2 * μ.expect f * f a + (μ.expect f) ^ 2 by intro a; ring]
  simp only [Law.expect_add, Law.expect_sub, Law.expect_mul, Law.expect_const]
  ring

theorem finiteVariance_nonneg (μ : Law α) (f : α → ℝ) :
    0 ≤ finiteVariance μ f := μ.expect_nonneg (fun _ => sq_nonneg _)

theorem sq_expect_le (μ : Law α) (f : α → ℝ) :
    (μ.expect f) ^ 2 ≤ μ.expect (fun a => (f a) ^ 2) := by
  have := finiteVariance_nonneg μ f
  rw [finiteVariance_eq] at this
  linarith

/-- The variance of an average is at most the average variance. -/
theorem finiteVariance_expect_le (μ : Law α) (ν : Law β) (f : α → β → ℝ) :
    finiteVariance μ (fun a => ν.expect (f a)) ≤
      ν.expect (fun b => finiteVariance μ (fun a => f a b)) := by
  unfold finiteVariance
  conv_rhs => rw [Law.expect_comm ν μ]
  rw [Law.expect_comm μ ν f]
  apply Law.expect_mono
  intro a
  simpa only [Law.expect_sub] using
    sq_expect_le ν (fun b => f a b - μ.expect (fun a => f a b))

/-- Total variance, with the second coordinate observed first. -/
theorem finiteVariance_prod (μ : Law α) (ν : Law β) (f : α × β → ℝ) :
    finiteVariance (μ.prod ν) f =
      ν.expect (fun b => finiteVariance μ (fun a => f (a, b))) +
        finiteVariance ν (fun b => μ.expect (fun a => f (a, b))) := by
  simp only [finiteVariance_eq, Law.expect_prod, Law.expect_sub]
  rw [Law.expect_comm μ ν (fun a b => f (a, b) ^ 2),
    Law.expect_comm μ ν (fun a b => f (a, b))]
  ring

/-- Split a product expectation into its head coordinate and tail. -/
theorem expect_pi_fin_succ {n : ℕ} (μ : Fin (n + 1) → Law α)
    (f : (Fin (n + 1) → α) → ℝ) :
    (Law.pi μ).expect f =
      (μ 0).expect (fun a => (Law.pi (fun i : Fin n => μ i.succ)).expect
        (fun b => f (Fin.cons a b))) := by
  classical
  unfold Law.expect
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp
    (fun a => (Law.pi μ).weight a * f a), Fintype.sum_prod_type]
  change (∑ a : α, ∑ b : Fin n → α,
    (Law.pi μ).weight (Fin.cons a b) * f (Fin.cons a b)) = _
  simp only [Law.pi, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Variance tensorization for finitely many independent finite random variables. -/
theorem finiteVariance_pi_fin (n : ℕ) (μ : Fin n → Law α)
    (f : (Fin n → α) → ℝ) :
    finiteVariance (Law.pi μ) f ≤
      ∑ i : Fin n, (Law.pi μ).expect (fun a =>
        finiteVariance (μ i) (fun b => f (Function.update a i b))) := by
  classical
  induction n with
  | zero =>
      have hc : f = fun _ => f (fun i => Fin.elim0 i) :=
        funext (fun a => congrArg f (Subsingleton.elim _ _))
      rw [hc]
      simp [finiteVariance]
  | succ n ih =>
      let ν := Law.pi (fun i : Fin n => μ i.succ)
      let g : (Fin n → α) → ℝ := fun b => (μ 0).expect (fun a => f (Fin.cons a b))
      have hsplit : finiteVariance (Law.pi μ) f =
          ν.expect (fun b => finiteVariance (μ 0) (fun a => f (Fin.cons a b))) +
            finiteVariance ν g := by
        simp only [finiteVariance_eq, expect_pi_fin_succ]
        rw [Law.expect_comm (μ 0) ν (fun a b => f (Fin.cons a b) ^ 2),
          Law.expect_comm (μ 0) ν (fun a b => f (Fin.cons a b))]
        simp only [Law.expect_sub]
        dsimp [g]
        ring
      rw [hsplit, Fin.sum_univ_succ]
      have hh : (Law.pi μ).expect (fun a =>
          finiteVariance (μ 0) (fun b => f (Function.update a 0 b))) =
          ν.expect (fun a => finiteVariance (μ 0) (fun b => f (Fin.cons b a))) := by
        rw [expect_pi_fin_succ]
        simp only [Fin.update_cons_zero, Law.expect_const]
        rfl
      rw [hh]
      apply add_le_add_right
      calc
        finiteVariance ν g ≤ ∑ i : Fin n, ν.expect (fun a =>
            finiteVariance (μ i.succ) (fun b => g (Function.update a i b))) :=
          ih (fun i => μ i.succ) g
        _ ≤ ∑ i : Fin n, (Law.pi μ).expect (fun a =>
            finiteVariance (μ i.succ) (fun b => f (Function.update a i.succ b))) := by
          apply Finset.sum_le_sum
          intro i _
          simp only [g, expect_pi_fin_succ, ← Fin.cons_update]
          rw [Law.expect_comm (μ 0) ν]
          apply Law.expect_mono
          intro a
          exact finiteVariance_expect_le (μ i.succ) (μ 0)
            (fun b c => f (Fin.cons c (Function.update a i b)))

/-- Product expectation is unchanged by relabeling the coordinates. -/
theorem expect_pi_reindex {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (μ : J → Law α)
    (f : (J → α) → ℝ) :
    (Law.pi (fun i => μ (e i))).expect (fun a => f (fun j => a (e.symm j))) =
      (Law.pi μ).expect f := by
  classical
  unfold Law.expect
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl α))
  intro a
  change (∏ i, (μ (e i)).weight (a i)) * f (fun j => a (e.symm j)) =
    (∏ j, (μ j).weight (a (e.symm j))) * f (fun j => a (e.symm j))
  congr 1
  simpa only [Equiv.symm_apply_apply] using
    e.prod_comp (fun j => (μ j).weight (a (e.symm j)))

/-- Variance tensorization, with an arbitrary finite coordinate type. -/
theorem finiteVariance_pi {I : Type*} [Fintype I] [DecidableEq I]
    (μ : I → Law α) (f : (I → α) → ℝ) :
    finiteVariance (Law.pi μ) f ≤
      ∑ i : I, (Law.pi μ).expect (fun a =>
        finiteVariance (μ i) (fun b => f (Function.update a i b))) := by
  classical
  let e := (Fintype.equivFin I).symm
  have hexp (g : (I → α) → ℝ) := expect_pi_reindex e μ g
  have hv : finiteVariance (Law.pi (fun i => μ (e i)))
      (fun a => f (fun i => a (e.symm i))) = finiteVariance (Law.pi μ) f := by
    unfold finiteVariance
    rw [hexp]
    exact hexp (fun a => (f a - (Law.pi μ).expect f) ^ 2)
  rw [← hv]
  calc
    _ ≤ ∑ i : Fin (Fintype.card I), (Law.pi (fun i => μ (e i))).expect (fun a =>
        finiteVariance (μ (e i))
          (fun b => f (fun j => Function.update a i b (e.symm j)))) :=
      finiteVariance_pi_fin (Fintype.card I) (fun i => μ (e i))
        (fun a => f (fun i => a (e.symm i)))
    _ = ∑ i : Fin (Fintype.card I), (Law.pi μ).expect (fun a =>
        finiteVariance (μ (e i)) (fun b => f (Function.update a (e i) b))) := by
      apply Finset.sum_congr rfl
      intro i _
      convert hexp (fun a => finiteVariance (μ (e i))
        (fun b => f (Function.update a (e i) b))) using 1
      apply congrArg (Law.expect _)
      funext a
      congr 2
      funext b
      congr 1
      funext j
      by_cases hj : j = e i
      · subst j
        simp
      · have hji : e.symm j ≠ i := fun h => hj (by simpa using congrArg e h)
        simp [Function.update_of_ne hj, Function.update_of_ne hji]
    _ = _ := e.sum_comp (fun i => (Law.pi μ).expect (fun a =>
      finiteVariance (μ i) (fun b => f (Function.update a i b))))

end Submission.Obl.Forrelation__gaussian_rounding_noise
