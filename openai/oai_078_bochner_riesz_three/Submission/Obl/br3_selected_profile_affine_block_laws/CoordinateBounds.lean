/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CoordinateBounds.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/CoordinateBounds.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/CoordinateBounds.lean.
Relocated into o080; original provenance comments retained.
-/

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped BigOperators

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def replaceCoordinates (s : Finset ι) (x y : ι → ℝ) : ι → ℝ :=
  fun i => if i ∈ s then y i else x i

/-- Coordinate capacities telescope without an error depending on the mesh. -/
lemma coordinate_increment_sum (F : (ι → ℝ) → ℝ) (η : ℝ)
    (hinc : ∀ x i b, x i ≤ b →
      0 ≤ F (Function.update x i b) - F x ∧
      F (Function.update x i b) - F x ≤ b - x i + η)
    (x y : ι → ℝ) (hxy : ∀ i, x i ≤ y i) :
    0 ≤ F y - F x ∧ F y - F x ≤ ∑ i, (y i - x i + η) := by
  have hpartial (s : Finset ι) :
      0 ≤ F (replaceCoordinates s x y) - F x ∧
      F (replaceCoordinates s x y) - F x ≤ ∑ i ∈ s, (y i - x i + η) := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : replaceCoordinates (∅ : Finset ι) x y = x := by
        funext i
        simp [replaceCoordinates]
      rw [h0]
      simp
    | @insert i s hi ih =>
      have hvalue : replaceCoordinates s x y i = x i := by
        simp [replaceCoordinates, hi]
      have hstep := hinc (replaceCoordinates s x y) i (y i) (by
        simpa only [hvalue] using hxy i)
      rw [hvalue] at hstep
      have hupdate : replaceCoordinates (insert i s) x y =
          Function.update (replaceCoordinates s x y) i (y i) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [replaceCoordinates]
        · simp [replaceCoordinates, hji]
      rw [hupdate, Finset.sum_insert hi]
      constructor <;> linarith [ih.1, ih.2, hstep.1, hstep.2]
  have htop : replaceCoordinates Finset.univ x y = y := by
    funext i
    simp [replaceCoordinates]
  simpa only [htop] using hpartial Finset.univ

/-- Separate monotone coordinate capacities imply a global additive-error
modulus, even when the finite function has discontinuities at every grid. -/
lemma abs_sub_le_sum_of_coordinate_increments (F : (ι → ℝ) → ℝ) (η : ℝ)
    (hinc : ∀ x i b, x i ≤ b →
      0 ≤ F (Function.update x i b) - F x ∧
      F (Function.update x i b) - F x ≤ b - x i + η)
    (x y : ι → ℝ) :
    |F x - F y| ≤ (∑ i, |x i - y i|) + (Fintype.card ι : ℝ) * η := by
  let z : ι → ℝ := fun i => min (x i) (y i)
  have hx := coordinate_increment_sum F η hinc z x (fun i => min_le_left _ _)
  have hy := coordinate_increment_sum F η hinc z y (fun i => min_le_right _ _)
  have hsum : (∑ _i : ι, η) = (Fintype.card ι : ℝ) * η := by simp
  have hxcap : ∑ i, (x i - z i + η) ≤
      (∑ i, |x i - y i|) + (Fintype.card ι : ℝ) * η := by
    rw [← hsum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h : x i - z i ≤ |x i - y i| := by
      dsimp [z]
      by_cases hxy : x i ≤ y i
      · rw [min_eq_left hxy, sub_self]
        exact abs_nonneg _
      · rw [min_eq_right (le_of_not_ge hxy)]
        exact le_abs_self _
    linarith
  have hycap : ∑ i, (y i - z i + η) ≤
      (∑ i, |x i - y i|) + (Fintype.card ι : ℝ) * η := by
    rw [← hsum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h : y i - z i ≤ |x i - y i| := by
      dsimp [z]
      by_cases hxy : x i ≤ y i
      · rw [min_eq_left hxy]
        exact (abs_sub_comm (y i) (x i)) ▸ le_abs_self _
      · rw [min_eq_right (le_of_not_ge hxy), sub_self]
        exact abs_nonneg _
    linarith
  exact abs_le.mpr ⟨by linarith [hx.1, hy.2, hycap],
    by linarith [hy.1, hx.2, hxcap]⟩

/-- The ordinary sup metric on finite depth tuples controls the finite
profile with one vanishing error per coordinate. -/
lemma abs_sub_le_dist_of_coordinate_increments (F : (ι → ℝ) → ℝ) (η : ℝ)
    (hinc : ∀ x i b, x i ≤ b →
      0 ≤ F (Function.update x i b) - F x ∧
      F (Function.update x i b) - F x ≤ b - x i + η)
    (x y : ι → ℝ) :
    |F x - F y| ≤ (Fintype.card ι : ℝ) * dist x y + (Fintype.card ι : ℝ) * η := by
  have hs : ∑ i, |x i - y i| ≤ (Fintype.card ι : ℝ) * dist x y := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply, nsmul_eq_mul, dist_eq_norm] using
      (Pi.sum_norm_apply_le_norm (x - y))
  have hh := abs_sub_le_sum_of_coordinate_increments F η hinc x y
  linarith

end

end Submission.Obl.br3_selected_profile_affine_block_laws
