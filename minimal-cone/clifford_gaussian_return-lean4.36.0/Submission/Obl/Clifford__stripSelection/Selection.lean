import Mathlib
import Submission.Lib.CliffordStripTrials
import LeanPool.Brouwer.Brouwer

/-! # Selection on a finite grid -/

open Submission.Lib.CliffordStripTrials
open Submission.Lib.CliffordPolynomial (error)
open Submission.Lib.CliffordAngular.Angular (Function2)

namespace Submission.Obl.Clifford__stripSelection

/-- If the mean gain is zero, some point has no positive gain against any vertex.
Otherwise normalize the positive gains to get a continuous simplex self-map.
Its fixed point would have strictly positive mean gain. -/
theorem nonpositive_gains {m : ℕ} (g : simplex m → Weights m)
    (hc : ∀ j, Continuous (fun x => g x j))
    (hzero : ∀ x, ∑ j, x.val j * g x j = 0) :
    ∃ x, ∀ j, g x j ≤ 0 := by
  by_contra! h
  let S (x : simplex m) := ∑ j, max (g x j) 0
  have hS (x : simplex m) : 0 < S x := by
    obtain ⟨j, hj⟩ := h x
    exact Finset.sum_pos' (fun _ _ => le_max_right _ _)
      ⟨j, Finset.mem_univ _, hj.trans_le (le_max_left _ _)⟩
  let f : simplex m → simplex m := fun x =>
    ⟨fun j => max (g x j) 0 / S x,
      fun j => div_nonneg (le_max_right _ _) (hS x).le,
      by rw [← Finset.sum_div]; exact div_self (hS x).ne'⟩
  have hSc : Continuous S := continuous_finsetSum _ fun j _ => (hc j).max continuous_const
  have hf : Continuous f :=
    (continuous_pi fun j => ((hc j).max continuous_const).div hSc
      (fun x => (hS x).ne')).subtype_mk _
  obtain ⟨x, hx⟩ := Brouwer (n := ⟨m+1, Nat.succ_pos m⟩) f hf
  change f x = x at hx
  have hj (j) : x.val j = max (g x j) 0 / S x :=
    congrArg (fun y : simplex m => y.val j) hx.symm
  have hpos : 0 < ∑ j, x.val j * g x j := by
    refine Finset.sum_pos' ?_ ?_
    · intro j _
      rcases le_total (g x j) 0 with hn | hp
      · rw [hj j, max_eq_right hn, zero_div, zero_mul]
      · exact mul_nonneg (x.property.1 j) hp
    · obtain ⟨j, hp⟩ := h x
      refine ⟨j, Finset.mem_univ _, mul_pos ?_ hp⟩
      rw [hj j]
      exact div_pos (hp.trans_le (le_max_left _ _)) (hS x)
  exact (hpos.ne' (hzero x))

theorem small_residual {m n : ℕ} {F : Weights m → Row n → ℝ}
    {D : Fin (m+1) → Row n → ℝ} (hc : ContinuousOn F (simplex m)) (hd : Descent F D) :
    ∃ θ ∈ simplex m, ∀ i, (F θ i)^2 ≤ (error n)^2 := by
  let g (x : simplex m) (j : Fin (m+1)) :=
    ∑ i, F x.val i * ((∑ a, x.val a * D a i) - D j i)
  have hg (j) : Continuous (fun x => g x j) := by
    apply continuous_finsetSum
    intro i _
    refine ((continuous_apply i).comp hc.domRestrict).mul ?_
    have hdj : Continuous (fun x : simplex m => ∑ a, x.val a * D a i) := by
      apply continuous_finsetSum
      intro a _
      exact ((continuous_apply a).comp continuous_subtype_val).mul continuous_const
    exact hdj.sub continuous_const
  have hzero (x : simplex m) : ∑ j, x.val j * g x j = 0 := by
    simp only [g, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp_rw [mul_left_comm (x.val _) (F x.val i), ← Finset.mul_sum, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, x.property.2, one_mul, sub_self, mul_zero]
  obtain ⟨x, hx⟩ := nonpositive_gains g hg hzero
  obtain ⟨j, hj⟩ := hd x.val x.property
  have hle : (∑ i, (F x.val i)^2) ≤ (error n)^2 := by
    apply sub_nonpos.mp
    exact hj.trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hx j))
  exact ⟨x.val, x.property, fun i =>
    le_trans (Finset.single_le_sum (f := fun a => (F x.val a)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hle⟩

/-- One trial controls all rows simultaneously. -/
theorem select_trial {c M l : ℝ} {n : ℕ} (h : Stage c M l n) :
    ∃ A : Function2, ContDiff ℝ 4 A ∧ Margins c A ∧
      (∀ j : ℕ, j ≤ 4 → ∀ p, ‖iteratedFDeriv ℝ j A p‖ ≤ M) ∧
      ∀ i, (residual l n A i)^2 ≤ (error n)^2 := by
  obtain ⟨m, P, D, hP, hc, hd⟩ := h
  obtain ⟨θ, hθ, hs⟩ := small_residual hc hd
  obtain ⟨hr, hm, hb⟩ := hP θ hθ
  exact ⟨mix P θ, hr, hm, hb, hs⟩

end Submission.Obl.Clifford__stripSelection
