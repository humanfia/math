-- Adapted from this LOT tree, o060/x0148 at 4242adb, FamilySelection.lean.
import Submission.Lib.FiniteMorseApproximation.Family
import Submission.Obl.Weinstein__finiteBorelCriticalCrossings.LogPenalty

/-! From the finite-ceiling critical values to the selected physical observations. -/

noncomputable section

namespace Submission.Obl.Weinstein__finiteBorelCriticalCrossings.FamilySelection

open Set MeasureTheory
open Submission.Lib.FiniteMorseApproximation

variable {Q : Type*} [Fintype Q] (P : Family Q)

/-- Extract the physical points and crossings at one logarithmic parameter
from the finite array of bounded critical selectors on successive ceilings. -/
theorem selected {L τ H C : ℝ} {d : ℤ} {J : ℕ} (hL : 0 < L) (hJ : 0 < J)
    (hbudget : (Fintype.card Q:ℝ)*(2*(H+C+1))/J + (Fintype.card Q:ℝ)*(2*(H+C+1))/L < τ)
    (hH : ∀ x, 0 ≤ P.height x) (c : ℕ → Q → ℝ → ℝ)
    (mono : ∀ j ≤ J, ∀ q, MonotoneOn (c j q) (uIcc 0 1))
    (lower : ∀ j ≤ J, ∀ q, -(H+C+1) ≤ c j q 0)
    (upper : ∀ j ≤ J, ∀ q, c j q 1 ≤ H+C+1)
    (order : ∀ j < J, ∀ q t, t ∈ Icc (0:ℝ) 1 → c (j+1) q t ≤ c j q t)
    (branches : ∀ j < J, ∀ᵐ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1,
      let s : unitInterval := ⟨t,ht⟩
      s ∈ P.good ∧ ∀ q, ∃ x, P.FreePoint L d s q x ∧ P.action L (s,P.sample q) x = c j q t ∧
        HasDerivAt (c j q) (L*P.penalty L s x) t)
    (cross : ∀ j < J, ∀ t ∈ P.good, ∀ p q, ∃ y, P.Crosses L t p q (c j p t) (c (j+1) q t) y) :
    P.Selected L H C d τ := by
  let G (j : ℕ) (t : ℝ) := ∃ ht : t ∈ Icc (0:ℝ) 1,
    let s : unitInterval := ⟨t,ht⟩
    s ∈ P.good ∧ ∀ q, ∃ x, P.FreePoint L d s q x ∧ P.action L (s,P.sample q) x = c j q t ∧
      HasDerivAt (c j q) (L*P.penalty L s x) t
  have reg j (hj : j < J) : ∀ᵐ t : ℝ, t ∈ Icc (0:ℝ) 1 → G j t ∧
      ∀ q, DifferentiableAt ℝ (c j q) t ∧ 0 ≤ deriv (c j q) t := by
    filter_upwards [branches j hj] with t hh ht
    refine ⟨⟨ht,hh ht⟩,?_⟩
    intro q
    obtain ⟨x,_,_,hder⟩ := (hh ht).2 q
    refine ⟨hder.differentiableAt,?_⟩
    rw [hder.deriv]
    exact mul_nonneg hL.le (mul_nonneg (Real.exp_pos _).le (hH x))
  have budget : (Fintype.card Q:ℝ)*((H+C+1)-(-(H+C+1)))/J +
      (Fintype.card Q:ℝ)*((H+C+1)-(-(H+C+1)))/L < τ := by
    convert hbudget using 1; ring
  obtain ⟨j,hj,t,ht,⟨hs,hgood,hr⟩,hsel⟩ :=
    LogPenalty.select hL hJ budget c mono lower upper order G reg
  let s : unitInterval := ⟨t,ht⟩
  choose x hfree heq hd using hr
  have hval (q : Q) : P.action L (s,P.sample q) (x q) = c j q t := heq q
  refine ⟨s,hgood,x,?_,?_⟩
  · intro q
    refine ⟨hfree q,?_,?_⟩
    · change |P.action L (s,P.sample q) (x q)| ≤ H+C+1
      rw [hval,abs_le]
      have hm := mono j hj.le q
      have ht' : t ∈ uIcc (0:ℝ) 1 := by simpa using ht
      exact ⟨(lower _ hj.le q).trans (hm (by simp) ht' ht.1),
        (hm ht' (by simp) ht.2).trans (upper _ hj.le q)⟩
    · have hpen := (hsel q).2
      rw [(hd q).deriv,mul_div_cancel_left₀ _ hL.ne'] at hpen
      exact hpen.le
  · intro p q
    obtain ⟨y,hy,hp,hq⟩ := cross j hj s hgood p q
    refine ⟨y,hy,?_,?_⟩
    · intro t ht
      exact (hp t ht).trans_eq (hval p).symm
    · intro u hu
      have h := hq u hu
      have hdrop := (hsel q).1
      change P.action L (s,P.sample q) (x q)-τ ≤ _
      rw [hval q]
      exact (show c j q t-τ ≤ c (j+1) q t by linarith).trans h

/-- The widths can be chosen using only the number of sampled fibers, the
action bounds and the tolerance, before choosing a finite approximation. -/
theorem budget {H C τ : ℝ} (hτ : 0 < τ) :
    ∃ J : ℕ, 0 < J ∧ ∃ L : ℝ, 0 < L ∧ (Fintype.card Q:ℝ)*(2*(H+C+1))/J +
      (Fintype.card Q:ℝ)*(2*(H+C+1))/L < τ := by
  let b := (Fintype.card Q:ℝ)*(2*(H+C+1))
  obtain ⟨j,hj⟩ := exists_nat_gt (max (2*b/τ) 0)
  have hp : 0 < (j:ℝ) := (le_max_right _ _).trans_lt hj
  have h := (div_lt_iff₀ hτ).mp ((le_max_left _ _).trans_lt hj)
  refine ⟨j,by exact_mod_cast hp,(j:ℝ),hp,?_⟩
  change b/j + b/j < τ
  rw [← add_div,div_lt_iff₀ hp]
  nlinarith

end Submission.Obl.Weinstein__finiteBorelCriticalCrossings.FamilySelection
