import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Submission.Obl.Quartic__execute_samplers

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The terminal expectation of a finite adaptive sampler, including early halting. -/
noncomputable def stoppingExpect (halt : List ι → ℝ) (pivot : List ι → ι → ℝ)
    (f : List ι → ℝ) : ℕ → List ι → ℝ
  | 0, h => f h
  | t + 1, h => halt h * f h + ∑ p, pivot h p * stoppingExpect halt pivot f t (p :: h)

lemma stoppingExpect_congr (halt : List ι → ℝ) (pivot : List ι → ι → ℝ)
    (f g : List ι → ℝ) (hfg : ∀ h, f h = g h) (t : ℕ) (h : List ι) :
    stoppingExpect halt pivot f t h = stoppingExpect halt pivot g t h := by
  simp_rw [show f = g from funext hfg]

lemma stoppingExpect_one (halt : List ι → ℝ) (pivot : List ι → ι → ℝ)
    (htotal : ∀ h, halt h + ∑ p, pivot h p = 1) (t : ℕ) (h : List ι) :
    stoppingExpect halt pivot (fun _ => 1) t h = 1 := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih => simpa [stoppingExpect, ih] using htotal h

lemma stoppingExpect_add (halt : List ι → ℝ) (pivot : List ι → ι → ℝ)
    (f g : List ι → ℝ) (t : ℕ) (h : List ι) :
    stoppingExpect halt pivot (fun h => f h + g h) t h =
      stoppingExpect halt pivot f t h + stoppingExpect halt pivot g t h := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih => simp only [stoppingExpect, ih, mul_add, Finset.sum_add_distrib]; ring

lemma stoppingExpect_miss_of_mem [DecidableEq ι]
    (halt : List ι → ℝ) (pivot : List ι → ι → ℝ) (i : ι)
    (t : ℕ) (h : List ι) (hi : i ∈ h) :
    stoppingExpect halt pivot (fun h => if i ∈ h then 0 else 1) t h = 0 := by
  induction t generalizing h with
  | zero => simp [stoppingExpect, hi]
  | succ t ih =>
    simp only [stoppingExpect, if_pos hi, mul_zero, zero_add]
    exact Finset.sum_eq_zero fun p _ => by rw [ih (p :: h) (List.mem_cons_of_mem p hi), mul_zero]

/-- The recurrence uniquely determines the missed-target probability. -/
lemma stoppingExpect_miss [DecidableEq ι]
    (halt : List ι → ℝ) (pivot : List ι → ι → ℝ) (i : ι)
    (miss : ℕ → List ι → ℝ)
    (hzero : ∀ h, miss 0 h = if i ∈ h then 0 else 1)
    (hstep : ∀ t h, miss (t + 1) h =
      if i ∈ h then 0 else halt h + ∑ p, pivot h p * miss t (p :: h))
    (t : ℕ) (h : List ι) :
    stoppingExpect halt pivot (fun h => if i ∈ h then 0 else 1) t h = miss t h := by
  induction t generalizing h with
  | zero => exact (hzero h).symm
  | succ t ih =>
    by_cases hi : i ∈ h
    · rw [stoppingExpect_miss_of_mem halt pivot i (t + 1) h hi, hstep, if_pos hi]
    · simp only [stoppingExpect, if_neg hi, mul_one, ih, hstep]

/-- Inclusion and missed-target probabilities are complements. -/
lemma stoppingExpect_hit [DecidableEq ι]
    (halt : List ι → ℝ) (pivot : List ι → ι → ℝ)
    (htotal : ∀ h, halt h + ∑ p, pivot h p = 1) (i : ι)
    (miss : ℕ → List ι → ℝ)
    (hzero : ∀ h, miss 0 h = if i ∈ h then 0 else 1)
    (hstep : ∀ t h, miss (t + 1) h =
      if i ∈ h then 0 else halt h + ∑ p, pivot h p * miss t (p :: h))
    (t : ℕ) (h : List ι) :
    stoppingExpect halt pivot (fun h => if i ∈ h then 1 else 0) t h = 1 - miss t h := by
  have heq := stoppingExpect_add halt pivot (fun h => if i ∈ h then 1 else 0)
    (fun h => if i ∈ h then 0 else 1) t h
  have hone : (fun h : List ι => (if i ∈ h then (1 : ℝ) else 0) +
      (if i ∈ h then (0 : ℝ) else 1)) = (fun _ => 1) := by
    funext h; split_ifs <;> norm_num
  rw [hone, stoppingExpect_one halt pivot htotal,
    stoppingExpect_miss halt pivot i miss hzero hstep] at heq
  linarith

/-- Group the outcomes of a sampler by their optional label. -/
lemma sum_optional_readout {S : Type*} [Fintype S] [DecidableEq ι]
    (mass : S → ℝ) (read : S → Option ι) (f : Option ι → ℝ) :
    (∑ s, f (read s) * mass s) =
      f none * (∑ s, if read s = none then mass s else 0) +
      ∑ p, f (some p) * (∑ s, if read s = some p then mass s else 0) := by
  have h : ∀ s, f (read s) * mass s =
      f none * (if read s = none then mass s else 0) +
      ∑ p, f (some p) * (if read s = some p then mass s else 0) := by
    intro s
    cases hr : read s with
    | none => simp
    | some p => simp
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [Finset.mul_sum]

end Submission.Obl.Quartic__execute_samplers
