/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedClocks.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedClocks.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

import Mathlib

namespace Submission.Obl.br3_selected_profile_affine_block_laws

/-- Sorted clocks for the four scalar data coordinates. When `m < 1`,
the two middle data coordinates must be interchanged before using o079. -/
def matchedClocks (m : ℝ) : Fin 4 → ℝ := ![0, min 1 m, max 1 m, 1 + m]

theorem matchedClocks_strictMono {m : ℝ} (hm : 0 < m) (hne : m ≠ 1) :
    StrictMono (matchedClocks m) := by
  rcases lt_or_gt_of_ne hne with h | h
  · intro j k hjk
    fin_cases j <;> fin_cases k <;>
      norm_num [matchedClocks, min_eq_right h.le, max_eq_left h.le] at * <;> linarith
  · intro j k hjk
    fin_cases j <;> fin_cases k <;>
      norm_num [matchedClocks, min_eq_left h.le, max_eq_right h.le] at * <;> linarith

theorem matchedClocks_bounds {m : ℝ} (hm : 0 ≤ m) (j : Fin 4) :
    0 ≤ matchedClocks m j ∧ matchedClocks m j ≤ 1 + m := by
  fin_cases j <;> simp [matchedClocks] <;> linarith

/-- The diamond of admissible faces is unchanged when its middle labels swap. -/
def matchedFaces : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (1, 3), (2, 3)}

theorem matchedFaces_order : ∀ e ∈ matchedFaces, e.1 < e.2 := by
  intro e he
  simp only [matchedFaces, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> decide

noncomputable def matchedMiddleOrder (m : ℝ) : Equiv.Perm (Fin 5) :=
  if m < 1 then Equiv.swap 1 2 else Equiv.refl _

theorem matchedMiddleOrder_label (m : ℝ) :
    matchedMiddleOrder m (Fin.last 4) = Fin.last 4 := by
  by_cases h : m < 1 <;> norm_num [matchedMiddleOrder, h, Equiv.swap_apply_def]

theorem matchedMiddleOrder_involutive (m : ℝ) :
    Function.Involutive (matchedMiddleOrder m) := by
  by_cases h : m < 1
  · intro j
    simp [matchedMiddleOrder, h]
  · intro j
    simp [matchedMiddleOrder, h]

/-- Reindexing the sorted plane recovers the physical coordinate order
`X,Y,W,Z,label`, including in the range `m < 1`. -/
theorem matchedPlane_physical_order (m : ℝ) (q : ℝ × ℝ) :
    (fun j : Fin 5 =>
      (Fin.snoc (fun k : Fin 4 => q.1 + matchedClocks m k * q.2) q.2 : Fin 5 → ℝ)
        (matchedMiddleOrder m j)) =
      Fin.snoc (fun k : Fin 4 => q.1 + (![0, 1, m, 1 + m] k) * q.2) q.2 := by
  have hc0 (h : (0 : Fin 5) ≠ Fin.last 4) : Fin.castPred 0 h = (0 : Fin 4) := by
    apply Fin.ext
    rfl
  have hc1 (h : (1 : Fin 5) ≠ Fin.last 4) : Fin.castPred 1 h = (1 : Fin 4) := by
    apply Fin.ext
    rfl
  have hc2 (h : (2 : Fin 5) ≠ Fin.last 4) : Fin.castPred 2 h = (2 : Fin 4) := by
    apply Fin.ext
    rfl
  have hc3 (h : (3 : Fin 5) ≠ Fin.last 4) : Fin.castPred 3 h = (3 : Fin 4) := by
    apply Fin.ext
    rfl
  by_cases h : m < 1
  · funext j
    fin_cases j <;> norm_num [matchedMiddleOrder, h, Equiv.swap_apply_def, matchedClocks,
      min_eq_right h.le, max_eq_left h.le, Fin.snoc, hc0, hc1, hc2, hc3]
  · have hm : 1 ≤ m := le_of_not_gt h
    funext j
    fin_cases j <;> norm_num [matchedMiddleOrder, h, matchedClocks,
      min_eq_left hm, max_eq_right hm, Fin.snoc, hc0, hc1, hc2, hc3]

end Submission.Obl.br3_selected_profile_affine_block_laws
