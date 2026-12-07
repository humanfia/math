/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/ForwardMinimum.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection

open Finset
open scoped BigOperators

/-- The adjusted profile never falls below its value at this index. -/
def ForwardMinimum (g : ℕ → ℝ) (n a : ℕ) : Prop :=
  ∀ j : ℕ, a ≤ j → j ≤ n → g a ≤ g j

noncomputable def forwardMin (g : ℕ → ℝ) (n a : ℕ) : ℝ :=
  (Icc a (max a n)).inf' (by exact ⟨a, mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩) g

theorem forwardMin_le (g : ℕ → ℝ) (n a j : ℕ) (haj : a ≤ j) (hjn : j ≤ n) :
    forwardMin g n a ≤ g j := by
  exact Finset.inf'_le _ (mem_Icc.mpr ⟨haj, hjn.trans (le_max_right _ _)⟩)

theorem forwardMin_le_self (g : ℕ → ℝ) (n a : ℕ) : forwardMin g n a ≤ g a := by
  exact Finset.inf'_le _ (mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)

theorem forwardMin_attained (g : ℕ → ℝ) (n a : ℕ) (ha : a ≤ n) :
    ∃ j : ℕ, a ≤ j ∧ j ≤ n ∧ forwardMin g n a = g j := by
  obtain ⟨j, hj, hval⟩ := Finset.exists_mem_eq_inf'
    (show (Icc a (max a n)).Nonempty from
      ⟨a, mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩) g
  rw [max_eq_right ha, mem_Icc] at hj
  exact ⟨j, hj.1, hj.2, hval⟩

theorem forwardMin_mono (g : ℕ → ℝ) (n a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    forwardMin g n a ≤ forwardMin g n b := by
  obtain ⟨j, hbj, hjn, hval⟩ := forwardMin_attained g n b hbn
  rw [hval]
  exact forwardMin_le g n a j (hab.trans hbj) hjn

theorem forwardMin_eq_self (g : ℕ → ℝ) (n a : ℕ) (ha : a ≤ n)
    (h : ForwardMinimum g n a) : forwardMin g n a = g a := by
  apply le_antisymm (forwardMin_le_self g n a)
  apply Finset.le_inf'
  intro j hj
  rw [max_eq_right ha, mem_Icc] at hj
  exact h j hj.1 hj.2

noncomputable def forwardMinimumIndices (g : ℕ → ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter (ForwardMinimum g n)

/-- A discrete rising-sun estimate. The total rise of a profile is paid
entirely by the forward-minimum indices, with at most one step bound per index. -/
theorem forward_minimum_count (g : ℕ → ℝ) (n : ℕ) (M : ℝ)
    (hstep : ∀ j : ℕ, j < n → g (j + 1) - g j ≤ M) :
    g n - g 0 ≤ M * (forwardMinimumIndices g n).card := by
  classical
  have hterminal : forwardMin g n n = g n :=
    forwardMin_eq_self g n n le_rfl (by
      intro j hnj hjn
      have : j = n := by omega
      subst j
      rfl)
  have hinc (j : ℕ) (hj : j < n) :
      forwardMin g n (j + 1) - forwardMin g n j ≤
        if ForwardMinimum g n j then M else 0 := by
    by_cases hgood : ForwardMinimum g n j
    · rw [ite_eq_left hgood, forwardMin_eq_self g n j (by omega) hgood]
      have hh := forwardMin_le_self g n (j + 1)
      linarith [hstep j hj]
    · rw [ite_eq_right hgood]
      obtain ⟨k, hjk, hkn, hval⟩ := forwardMin_attained g n j (by omega)
      have hjk' : j < k := by
        by_contra hnot
        have hkj : k = j := by omega
        rw [hkj] at hval
        apply hgood
        intro l hjl hln
        rw [← hval]
        exact forwardMin_le g n j l hjl hln
      have hle := forwardMin_le g n (j + 1) k (by omega) hkn
      rw [← hval] at hle
      linarith
  have hsum := Finset.sum_le_sum (s := range n) (fun j hj => hinc j (mem_range.mp hj))
  rw [Finset.sum_range_sub] at hsum
  have hcount : (∑ j ∈ range n, if ForwardMinimum g n j then M else 0) =
      (forwardMinimumIndices g n).card * M := by
    rw [← Finset.sum_filter]
    simp only [forwardMinimumIndices, sum_const, nsmul_eq_mul]
  calc
    g n - g 0 ≤ forwardMin g n n - forwardMin g n 0 := by
      rw [hterminal]
      linarith [forwardMin_le_self g n 0]
    _ ≤ ∑ j ∈ range n, if ForwardMinimum g n j then M else 0 := hsum
    _ = _ := by rw [hcount]; ring

/-- A profile with total slope above `c` has quantitatively many indices
from which every future chord has slope at least `c`. The additive error is
kept explicit, and the density deteriorates exactly with the slope margin. -/
theorem profile_forward_minima (f : ℕ → ℝ) (n : ℕ) (c M δ E : ℝ)
    (hstep : ∀ j : ℕ, j < n → f (j + 1) - f j ≤ M)
    (htotal : (c + δ) * n - E ≤ f n - f 0) :
    δ * n - E ≤ (M - c) *
        (forwardMinimumIndices (fun j => f j - c * j) n).card ∧
      ∀ a ∈ forwardMinimumIndices (fun j => f j - c * j) n,
        a < n ∧ ∀ b : ℕ, a ≤ b → b ≤ n → c * (b - a : ℕ) ≤ f b - f a := by
  classical
  have hs : ∀ j : ℕ, j < n →
      (f (j + 1) - c * (j + 1 : ℕ)) - (f j - c * j) ≤ M - c := by
    intro j hj
    push_cast
    linarith [hstep j hj]
  have hcount := forward_minimum_count (fun j => f j - c * j) n (M - c) hs
  have hz : (f 0 - c * (0 : ℕ)) = f 0 := by simp
  rw [hz] at hcount
  refine ⟨by linarith, ?_⟩
  intro a ha
  obtain ⟨ha, hmin⟩ := Finset.mem_filter.mp ha
  refine ⟨Finset.mem_range.mp ha, ?_⟩
  intro b hab hbn
  have hh := hmin b hab hbn
  rw [Nat.cast_sub hab]
  linarith

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
