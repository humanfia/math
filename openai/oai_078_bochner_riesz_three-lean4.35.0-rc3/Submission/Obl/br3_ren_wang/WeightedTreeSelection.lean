import Submission.Obl.br3_rw_regularize.Combinatorics
import Submission.Lib.BR3SpreadBush.Class

/-!
Uniform regular point laws dominated by an original weighted point law.
The exact tree extraction and the weighted dyadic class selection are
imported from accepted o011 and BR3SpreadBush.  The quantitative
domination estimate is an own deduction of o005/x0114.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.WeightedTreeSelection

open Finset
open Submission.Obl.br3_rw_regularize (TreeConditions population)
open scoped Classical

/-- A regular tree can be selected from arbitrary nonnegative point
weights. Its uniform law is dominated by the original point law with
an explicit logarithmic weight-class factor and tree pruning factor. -/
theorem exists_regular_uniform_law {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (P : Finset X) (w : X → ℝ) (q : ℕ → X → Y) (D n R L : ℕ)
    (hP : P.Nonempty) (hw : ∀ x ∈ P, 0 ≤ w x) (hmass : ∑ x ∈ P, w x = 1)
    (htree : TreeConditions D n R q P)
    (hcut : (P.card : ℝ) / (2 : ℝ) ^ L ≤ 1 / 2) :
    ∃ Q : Finset X, Q ⊆ P ∧ Q.Nonempty ∧
      (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q,
        (Q.filter (fun z => q k z = q k x)).card =
          (Q.filter (fun z => q k z = q k y)).card) ∧
      (∀ x ∈ Q, 1 / (Q.card : ℝ) ≤
        (4 * (L + 1 : ℕ) * (R * (2 * (D + 1)) ^ n : ℕ) : ℝ) * w x) := by
  let a : ℝ := 1 / (2 : ℝ) ^ L
  have ha : 0 < a := by dsimp only [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp only [a]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ L)).mpr
    simpa only [one_mul] using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  let U := P.filter (fun x => a ≤ w x)
  let V := P.filter (fun x => ¬ a ≤ w x)
  have hlight : ∑ x ∈ V, w x ≤ 1 / 2 := by
    calc
      _ ≤ ∑ _x ∈ V, a := sum_le_sum fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le
      _ = (V.card : ℝ) * a := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (P.card : ℝ) * a :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) ha.le
      _ ≤ 1 / 2 := by simpa only [a, mul_one_div] using hcut
  have hsplit : (∑ x ∈ U, w x) + (∑ x ∈ V, w x) = 1 := by
    rw [show (∑ x ∈ U, w x) = ∑ x ∈ P, if a ≤ w x then w x else 0 from sum_filter ..,
      show (∑ x ∈ V, w x) = ∑ x ∈ P, if ¬ a ≤ w x then w x else 0 from sum_filter ..,
      ← sum_add_distrib]
    convert hmass using 1
    apply sum_congr rfl
    intro x _
    by_cases hx : a ≤ w x <;> simp [hx]
  have hUmass : 1 / 2 ≤ ∑ x ∈ U, w x := by linarith only [hsplit, hlight]
  have hUweights : ∀ x ∈ U, a ≤ w x ∧ w x ≤ 1 := by
    intro x hx
    refine ⟨(mem_filter.mp hx).2, ?_⟩
    rw [← hmass]
    exact single_le_sum hw (mem_filter.mp hx).1
  obtain ⟨k, hk⟩ := Submission.Lib.BR3SpreadBush.heavy_dyadic_class U w ha ha1 hUweights
  have hloga : Int.log 2 a = -(L : ℤ) := by
    have heq : a = (2 : ℝ) ^ (-(L : ℤ)) := by simp only [a, zpow_neg, zpow_natCast, one_div]
    rw [heq]
    exact Int.log_zpow (by decide) _
  rw [hloga] at hk
  simp only [Int.natAbs_neg, Int.natAbs_natCast] at hk
  let C := U.filter (fun x => Int.log 2 (w x) = k)
  have hCU : C ⊆ U := filter_subset _ _
  have hCP : C ⊆ P := hCU.trans (filter_subset _ _)
  have hCmass : 1 / 2 ≤ ((L + 1 : ℕ) : ℝ) * ∑ x ∈ C, w x := hUmass.trans hk
  have hC : C.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty, mul_zero] at hCmass
    norm_num at hCmass
  have hflat : ∀ x ∈ C, (2 : ℝ) ^ k ≤ w x ∧ w x < 2 * (2 : ℝ) ^ k := by
    intro x hx
    have hwx : 0 < w x := ha.trans_le (hUweights x (hCU hx)).1
    have hxk := (mem_filter.mp hx).2
    have hlow := Int.zpow_log_le_self (by decide : 1 < (2 : ℕ)) hwx
    have hupp := Int.lt_zpow_succ_log_self (by decide : 1 < (2 : ℕ)) (w x)
    rw [hxk] at hlow hupp
    change (2 : ℝ) ^ k ≤ w x at hlow
    change w x < (2 : ℝ) ^ (k + 1) at hupp
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm] at hupp
    exact ⟨hlow, hupp⟩
  have hCupper : (∑ x ∈ C, w x) ≤ (2 * (2 : ℝ) ^ k) * C.card := by
    calc
      _ ≤ ∑ _x ∈ C, 2 * (2 : ℝ) ^ k := sum_le_sum fun x hx => (hflat x hx).2.le
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  obtain ⟨Q, b, hQC, hQ, hret, _, hreg⟩ := (htree.mono hCP).extract hC
  refine ⟨Q, hQC.trans hCP, hQ, ?_, ?_⟩
  · intro j hj x hx y hy
    rw [hreg j hj x hx, hreg j hj y hy]
  · intro x hx
    have hQpos : (0 : ℝ) < Q.card := Nat.cast_pos.mpr hQ.card_pos
    have hretR : (C.card : ℝ) ≤ (R * (2 * (D + 1)) ^ n : ℕ) * (Q.card : ℝ) := by
      exact_mod_cast hret
    have hretW := mul_le_mul_of_nonneg_left hretR
      (show 0 ≤ ((L + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ k) by positivity)
    have hmassUp := mul_le_mul_of_nonneg_left hCupper
      (show (0 : ℝ) ≤ (L + 1 : ℕ) by positivity)
    have hlow := mul_le_mul_of_nonneg_left (hflat x (hQC hx)).1
      (show 0 ≤ 2 * ((L + 1 : ℕ) : ℝ) * (R * (2 * (D + 1)) ^ n : ℕ) * (Q.card : ℝ)
        by positivity)
    apply (div_le_iff₀ hQpos).mpr
    push_cast
    push_cast at hretW hmassUp hlow hCmass
    nlinarith only [hretW, hmassUp, hlow, hCmass]

end Submission.Obl.br3_ren_wang.WeightedTreeSelection
