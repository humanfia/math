-- From this LOT tree, o005/x0093, origin/x0093 at eeb2f24b.
-- x0114 removes the unnecessary lower bound on k; the former API is a wrapper.
import Submission.Lib.BR3HalfProfile
import Submission.Obl.br3_ren_wang.ProfileFunctional

namespace Submission.Obl.br3_ren_wang.ProfileFunctional

open Finset
open scoped BigOperators
open Submission.Lib.BR3HalfProfile (envelope)

/-- A monotone lower-slope partition realizes one of the three-branch
cut costs. The discrepancy between actual increments and lower slopes
is paid only once over the total interval length. -/
theorem cut_cost_of_monotone_partition_general (h : ℝ → ℝ) (x D : ℕ → ℝ)
    (n : ℕ) {k ε : ℝ} (hkhalf : k ≤ 1 / 2) (hε : 0 ≤ ε)
    (hx : ∀ i j : ℕ, i ≤ j → j ≤ n → x i ≤ x j)
    (hD : ∀ i j : ℕ, i ≤ j → j < n → D i ≤ D j)
    (hupper : ∀ i : ℕ, i < n → h (x (i + 1)) - h (x i) ≤
      (D i + ε) * (x (i + 1) - x i)) :
    ∃ u v : ℕ, u ≤ v ∧ v ≤ n ∧
      windowCost h k (x 0) (x n) (x u) (x v) - ε * (x n - x 0) ≤
        ∑ i ∈ range n, (x (i + 1) - x i) * envelope k (D i) := by
  classical
  let hex (T : ℝ) : ∃ i : ℕ, i = n ∨ (i < n ∧ T ≤ D i) := ⟨n, Or.inl rfl⟩
  let cut (T : ℝ) := Nat.find (hex T)
  have hcut (T : ℝ) : cut T ≤ n := Nat.find_min' (hex T) (Or.inl rfl)
  have hpre (T : ℝ) (i : ℕ) (hi : i < cut T) : D i < T := by
    have hnot := Nat.find_min (hex T) hi
    by_contra hh
    exact hnot (Or.inr ⟨hi.trans_le (hcut T), le_of_not_gt hh⟩)
  have hpost (T : ℝ) (i : ℕ) (hci : cut T ≤ i) (hi : i < n) : T ≤ D i := by
    rcases Nat.find_spec (hex T) with hc | ⟨hcn, hTD⟩
    · change cut T = n at hc
      omega
    · exact hTD.trans (hD (cut T) i hci hi)
  let u := cut (2 * k)
  let v := cut (2 - 2 * k)
  have huv : u ≤ v := by
    rcases Nat.find_spec (hex (2 - 2 * k)) with hv | ⟨hvn, hvD⟩
    · change v = n at hv
      rw [hv]
      exact hcut _
    · exact Nat.find_min' (hex (2 * k)) (Or.inr ⟨hvn, (by linarith : 2 * k ≤ 2 - 2 * k).trans hvD⟩)
  have hvn : v ≤ n := hcut _
  have hun : u ≤ n := huv.trans hvn
  have hstep (i : ℕ) (hi : i < n) : 0 ≤ x (i + 1) - x i :=
    sub_nonneg.mpr (hx i (i + 1) (by omega) (by omega))
  have hfirst (i : ℕ) (hi : i ∈ Ico 0 u) :
      h (x (i + 1)) - h (x i) - ε * (x (i + 1) - x i) ≤
        (x (i + 1) - x i) * envelope k (D i) := by
    have hiu : i < u := (mem_Ico.mp hi).2
    have hin : i < n := hiu.trans_le hun
    have hDi := hpre (2 * k) i hiu
    have heq : envelope k (D i) = D i := by
      unfold envelope
      exact min_eq_left (le_min (by linarith) (by linarith))
    rw [heq]
    nlinarith only [hupper i hin]
  have hmiddle (i : ℕ) (hi : i ∈ Ico u v) :
      (h (x (i + 1)) - h (x i)) / 2 + k * (x (i + 1) - x i) -
          ε * (x (i + 1) - x i) / 2 ≤
        (x (i + 1) - x i) * envelope k (D i) := by
    obtain ⟨hui, hiv⟩ := mem_Ico.mp hi
    have hin : i < n := hiv.trans_le hvn
    have hDlo := hpost (2 * k) i hui hin
    have hDhi := hpre (2 - 2 * k) i hiv
    have heq : envelope k (D i) = D i / 2 + k := by
      unfold envelope
      rw [min_eq_right (show D i / 2 + k ≤ 1 by linarith)]
      exact min_eq_right (by linarith)
    rw [heq]
    nlinarith only [hupper i hin]
  have hlast (i : ℕ) (hi : i ∈ Ico v n) :
      (x (i + 1) - x i) * envelope k (D i) = x (i + 1) - x i := by
    have hDhi := hpost (2 - 2 * k) i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
    have heq : envelope k (D i) = 1 := by
      unfold envelope
      rw [min_eq_left (show 1 ≤ D i / 2 + k by linarith)]
      exact min_eq_right (by linarith)
    rw [heq, mul_one]
  have hsumfirst := sum_le_sum hfirst
  have hsummiddle := sum_le_sum hmiddle
  have hsumlast := sum_congr rfl hlast
  have hsplit : (∑ i ∈ range n, (x (i + 1) - x i) * envelope k (D i)) =
      (∑ i ∈ Ico 0 u, (x (i + 1) - x i) * envelope k (D i)) +
      (∑ i ∈ Ico u v, (x (i + 1) - x i) * envelope k (D i)) +
      (∑ i ∈ Ico v n, (x (i + 1) - x i) * envelope k (D i)) := by
    rw [sum_Ico_consecutive _ (show 0 ≤ u by omega) huv,
      sum_Ico_consecutive _ (show 0 ≤ v by omega) hvn, Nat.Ico_zero_eq_range]
  have hsumfirst' : h (x u) - h (x 0) - ε * (x u - x 0) ≤
      ∑ i ∈ Ico 0 u, (x (i + 1) - x i) * envelope k (D i) := by
    simpa only [sum_sub_distrib, ← mul_sum, sum_Ico_sub (f := fun i => h (x i)) (show 0 ≤ u by omega),
      sum_Ico_sub (f := x) (show 0 ≤ u by omega)] using hsumfirst
  have hsummiddle' : (h (x v) - h (x u)) / 2 + k * (x v - x u) -
      ε * (x v - x u) / 2 ≤
        ∑ i ∈ Ico u v, (x (i + 1) - x i) * envelope k (D i) := by
    simpa only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_div,
      sum_Ico_sub (f := fun i => h (x i)) huv, sum_Ico_sub (f := x) huv] using hsummiddle
  have hsumlast' : (∑ i ∈ Ico v n, (x (i + 1) - x i) * envelope k (D i)) = x n - x v := by
    simpa only [sum_Ico_sub (f := x) hvn] using hsumlast
  refine ⟨u, v, huv, hvn, ?_⟩
  rw [hsplit]
  unfold windowCost
  have hxu := hx 0 u (by omega) hun
  have hxv := hx u v huv hvn
  have hxn := hx v n hvn le_rfl
  nlinarith only [hsumfirst', hsummiddle', hsumlast', mul_nonneg hε (sub_nonneg.mpr hxv),
    mul_nonneg hε (sub_nonneg.mpr hxn)]

/-- Compatibility form at nonnegative k. The general theorem above
also covers a positive pencil exponent smaller than twice the defect. -/
theorem cut_cost_of_monotone_partition (h : ℝ → ℝ) (x D : ℕ → ℝ)
    (n : ℕ) {k ε : ℝ} (_hk : 0 ≤ k) (hkhalf : k ≤ 1 / 2) (hε : 0 ≤ ε)
    (hx : ∀ i j : ℕ, i ≤ j → j ≤ n → x i ≤ x j)
    (hD : ∀ i j : ℕ, i ≤ j → j < n → D i ≤ D j)
    (hupper : ∀ i : ℕ, i < n → h (x (i + 1)) - h (x i) ≤
      (D i + ε) * (x (i + 1) - x i)) :
    ∃ u v : ℕ, u ≤ v ∧ v ≤ n ∧
      windowCost h k (x 0) (x n) (x u) (x v) - ε * (x n - x 0) ≤
        ∑ i ∈ range n, (x (i + 1) - x i) * envelope k (D i) :=
  cut_cost_of_monotone_partition_general h x D n hkhalf hε hx hD hupper

end Submission.Obl.br3_ren_wang.ProfileFunctional
