/-
Adapted from: here:o191
Own finite coherent sampling proof, session x0712, commits c9b2f43 through
3691e05. Original file: Submission/Obl/br3_rw_lower_edge_fine_collision/PotentialCore.lean.
Only module and namespace paths changed for this shared library.
-/
import Mathlib

namespace Submission.Lib.BR3CoherentSampling.PotentialCore

open Finset

variable {X : Type*}

def potential (S : Finset X) (f : X → ℝ) (K : X → X → ℝ) (x : X) : ℝ :=
  ∑ y ∈ S, f y * K x y

def energy (S : Finset X) (f : X → ℝ) (K : X → X → ℝ) : ℝ :=
  ∑ x ∈ S, f x * potential S f K x

/-- Truncating the potential loses at most energy divided by the cutoff. -/
theorem mass_loss (S : Finset X) (f : X → ℝ) (K : X → X → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (hK : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ K x y)
    {H : ℝ} (hH : 0 < H) :
    (∑ x ∈ S, f x) ≤
      (∑ x ∈ S.filter (fun x => potential S f K x ≤ H), f x) +
        energy S f K / H := by
  classical
  let Q := S.filter (fun x => potential S f K x ≤ H)
  let B := S.filter (fun x => ¬ potential S f K x ≤ H)
  have hsplit : (∑ x ∈ Q, f x) + (∑ x ∈ B, f x) = ∑ x ∈ S, f x :=
    sum_filter_add_sum_filter_not S _ _
  have hbad : H * (∑ x ∈ B, f x) ≤ energy S f K := by
    calc
      _ = ∑ x ∈ B, f x * H := by rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ ≤ ∑ x ∈ B, f x * potential S f K x := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hxS, hxH⟩ := mem_filter.mp hx
        exact mul_le_mul_of_nonneg_left (le_of_not_ge hxH) (hf x hxS)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun x hx _ => mul_nonneg (hf x hx)
          (sum_nonneg (fun y hy => mul_nonneg (hf y hy) (hK x hx y hy))))
  have hb : (∑ x ∈ B, f x) ≤ energy S f K / H := by
    apply (le_div_iff₀ hH).mpr
    simpa only [mul_comm] using hbad
  change (∑ x ∈ S, f x) ≤ (∑ x ∈ Q, f x) + energy S f K / H
  linarith

/-- A potential cutoff gives a bound for every occupied cell. This is a
weighted statement, so repeated fine slope labels remain fully charged. -/
theorem cell_mass_le {I : Type*} [DecidableEq I]
    (S : Finset X) (f : X → ℝ) (K : X → X → ℝ) (tag : X → I)
    (hf : ∀ x ∈ S, 0 ≤ f x) (hK : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ K x y)
    {H a : ℝ} (hH : 0 ≤ H) (ha : 0 ≤ a)
    (hdom : ∀ x ∈ S, ∀ y ∈ S, tag x = tag y → 1 ≤ a * K x y)
    (i : I) :
    (∑ y ∈ (S.filter (fun y => potential S f K y ≤ H)).filter
      (fun y => tag y = i), f y) ≤ a * H := by
  classical
  let Q := S.filter (fun y => potential S f K y ≤ H)
  let A := Q.filter (fun y => tag y = i)
  by_cases hA : A.Nonempty
  · obtain ⟨x, hx⟩ := hA
    obtain ⟨hxQ, hxi⟩ := mem_filter.mp hx
    obtain ⟨hxS, hxH⟩ := mem_filter.mp hxQ
    have hsub : A ⊆ S := (filter_subset _ _).trans (filter_subset _ _)
    have hcount : (∑ y ∈ A, f y) ≤ a * potential S f K x := by
      calc
        _ ≤ ∑ y ∈ A, a * (f y * K x y) := by
          apply sum_le_sum
          intro y hy
          have hyeq := (mem_filter.mp hy).2
          have hh := mul_le_mul_of_nonneg_left
            (hdom x hxS y (hsub hy) (hxi.trans hyeq.symm)) (hf y (hsub hy))
          nlinarith only [hh]
        _ ≤ ∑ y ∈ S, a * (f y * K x y) :=
          sum_le_sum_of_subset_of_nonneg hsub
            (fun y hy _ => mul_nonneg ha (mul_nonneg (hf y hy) (hK x hxS y hy)))
        _ = _ := (mul_sum _ _ _).symm
    exact hcount.trans (mul_le_mul_of_nonneg_left hxH ha)
  · have hzero := Finset.not_nonempty_iff_eq_empty.mp hA
    change (∑ y ∈ A, f y) ≤ a * H
    rw [hzero, sum_empty]
    exact mul_nonneg ha hH

end Submission.Lib.BR3CoherentSampling.PotentialCore
