-- Adapted from: here:o040
import Mathlib

/-!
# Faces of the Alexander--Whitney product

The cup product cuts a simplex into an initial and a final segment with
one shared vertex. These order-map identities control its boundary formula.
-/

namespace Submission.Lib.HS304Transgression.CupProduct

open CategoryTheory
open scoped Simplicial

/-- The consecutive vertices `a,...,a+b` of an `N`-simplex. -/
def segment (N a b : ℕ) (h : a + b ≤ N) : ⦋b⦌ ⟶ ⦋N⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨a + i.val, by omega⟩
      monotone' := fun _ _ hij => Nat.add_le_add_left hij a }

@[simp] theorem segment_val (N a b : ℕ) (h : a + b ≤ N) (i : Fin (b + 1)) :
    ((segment N a b h).toOrderHom i).val = a + i.val := rfl

theorem δ_val {N : ℕ} (i : Fin (N + 2)) (j : Fin (N + 1)) :
    ((SimplexCategory.δ i).toOrderHom j).val =
      if j.val < i.val then j.val else j.val + 1 := by
  change (i.succAbove j).val = _
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

theorem segment_comp (N a b c d : ℕ) (h : a + b ≤ N) (h' : c + d ≤ b) :
    segment b c d h' ≫ segment N a b h = segment N (a + c) d (by omega) := by
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  apply Fin.ext
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp, OrderHom.coe_mk, Function.comp_apply, segment_val]
  omega

/-- Deleting a vertex at or before the start shifts the segment by one. -/
theorem segment_δ_before (N a b : ℕ) (h : a + b ≤ N) (i : Fin (N + 2))
    (hi : i.val ≤ a) :
    segment N a b h ≫ SimplexCategory.δ i =
      segment (N + 1) (a + 1) b (by omega) := by
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro j
  apply Fin.ext
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp, OrderHom.coe_mk, Function.comp_apply, segment_val, δ_val]
  change (if a + j.val < i.val then a + j.val else a + j.val + 1) = a + 1 + j.val
  rw [ite_eq_right (show ¬ a + j.val < i.val by omega)]
  omega

/-- Deleting a vertex strictly after the segment leaves it unchanged. -/
theorem segment_δ_after (N a b : ℕ) (h : a + b ≤ N) (i : Fin (N + 2))
    (hi : a + b < i.val) :
    segment N a b h ≫ SimplexCategory.δ i =
      segment (N + 1) a b (by omega) := by
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro j
  have hjb : j.val < b + 1 := j.isLt
  apply Fin.ext
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp, OrderHom.coe_mk, Function.comp_apply, segment_val, δ_val]
  change (if a + j.val < i.val then a + j.val else a + j.val + 1) = a + j.val
  rw [ite_eq_left (show a + j.val < i.val by omega)]

/-- A face meeting the segment can be computed inside a segment with one
extra vertex. Both endpoint cases are included. -/
theorem segment_δ_inside (N a b : ℕ) (h : a + b ≤ N) (i : Fin (N + 2))
    (hi₀ : a ≤ i.val) (hi₁ : i.val ≤ a + b + 1) :
    segment N a b h ≫ SimplexCategory.δ i =
      SimplexCategory.δ (⟨i.val - a, by omega⟩ : Fin (b + 2)) ≫
        segment (N + 1) a (b + 1) (by omega) := by
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro j
  apply Fin.ext
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp, OrderHom.coe_mk, Function.comp_apply, segment_val, δ_val]
  change (if a + j.val < i.val then a + j.val else a + j.val + 1) =
    a + (if j.val < i.val - a then j.val else j.val + 1)
  by_cases hj : a + j.val < i.val
  · rw [ite_eq_left hj, ite_eq_left (show j.val < i.val - a by omega)]
  · rw [ite_eq_right hj, ite_eq_right (show ¬ j.val < i.val - a by omega)]
    omega

/-- The last face removes the final vertex of a segment. -/
theorem δ_last_comp_segment (N a b : ℕ) (h : a + (b + 1) ≤ N) :
    SimplexCategory.δ (Fin.last (b + 1)) ≫ segment N a (b + 1) h =
      segment N a b (by omega) := by
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro j
  apply Fin.ext
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    segment_val, δ_val, Fin.val_last]
  change a + (if j.val < b + 1 then j.val else j.val + 1) = a + j.val
  rw [ite_eq_left j.isLt]

/-- The first face removes the initial vertex of a segment. -/
theorem δ_zero_comp_segment (N a b : ℕ) (h : a + (b + 1) ≤ N) :
    SimplexCategory.δ (0 : Fin (b + 2)) ≫ segment N a (b + 1) h =
      segment N (a + 1) b (by omega) := by
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro j
  apply Fin.ext
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    segment_val, δ_val, Fin.val_zero]
  change a + (if j.val < 0 then j.val else j.val + 1) = a + 1 + j.val
  rw [ite_eq_right (Nat.not_lt_zero _)]
  omega

end Submission.Lib.HS304Transgression.CupProduct
