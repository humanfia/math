import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.SlackStar.sepEasy`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SlackStar__sepEasy`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SlackStar__sepEasy/`
belong to this obligation.
-/

namespace Submission.Obl.SlackStar__sepEasy

open Imo2025P6

/-- For one cell and one cut coordinate, the two alternative slot positions
(`a - 1` when `a < u`, `a + 1` when `u ≤ a`) coincide. -/
lemma slot_one {a zs zt u : ℕ}
    (hs : (a < u ∧ zs + 1 = a) ∨ (u ≤ a ∧ a + 1 = zs))
    (ht : (a < u ∧ zt + 1 = a) ∨ (u ≤ a ∧ a + 1 = zt)) : zs = zt := by
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ht with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

/-- Two distinct cut-axis coordinates `s ≠ t`, with their two slot positions `zs`, `zt`:
one of the two coordinates lies in the closed interval spanned by the slots. -/
lemma active_in_box (s t zs zt u : ℕ) (hst : s ≠ t)
    (hs : (s < u ∧ zs + 1 = s) ∨ (u ≤ s ∧ s + 1 = zs))
    (ht : (t < u ∧ zt + 1 = t) ∨ (u ≤ t ∧ t + 1 = zt)) :
    (min zs zt ≤ s ∧ s ≤ max zs zt) ∨ (min zs zt ≤ t ∧ t ≤ max zs zt) := by
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ht with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ht with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

/-- Two vertical slots of two distinct black cells: the source in the lower row lies in the
closed box of the two slots (its column is the common column of the slot). -/
lemma sepV {n : ℕ} (B : Finset (Point n)) (u : ℕ)
    (hrowinj : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    {z z' : Point n} (hne : z ≠ z') (x x' : Point n) (hx : x ∈ B) (hx' : x' ∈ B)
    (hz : z.2 = x.2 ∧
      ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val)))
    (hz' : z'.2 = x'.2 ∧
      ((x'.1.val < u ∧ z'.1.val + 1 = x'.1.val) ∨ (u ≤ x'.1.val ∧ x'.1.val + 1 = z'.1.val))) :
    ∃ bb ∈ B, min z.1.val z'.1.val ≤ bb.1.val ∧ bb.1.val ≤ max z.1.val z'.1.val ∧
      min z.2.val z'.2.val ≤ bb.2.val ∧ bb.2.val ≤ max z.2.val z'.2.val := by
  -- a vertical slot determines its source, so distinct slots have distinct sources
  have hxx' : x ≠ x' := by
    rintro rfl
    exact hne (Prod.ext (Fin.ext (slot_one hz.2 hz'.2)) (Fin.ext (by rw [hz.1, hz'.1])))
  have hrowne : x.1.val ≠ x'.1.val := fun h => hxx' (hrowinj x hx x' hx' h)
  rcases active_in_box x.1.val x'.1.val z.1.val z'.1.val u hrowne hz.2 hz'.2 with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨x, hx, h1, h2, ?_, ?_⟩
    · have h : x.2.val = z.2.val := congrArg Fin.val hz.1.symm
      rw [h]; exact min_le_left _ _
    · have h : x.2.val = z.2.val := congrArg Fin.val hz.1.symm
      rw [h]; exact le_max_left _ _
  · refine ⟨x', hx', h1, h2, ?_, ?_⟩
    · have h : x'.2.val = z'.2.val := congrArg Fin.val hz'.1.symm
      rw [h]; exact min_le_right _ _
    · have h : x'.2.val = z'.2.val := congrArg Fin.val hz'.1.symm
      rw [h]; exact le_max_right _ _

/-- Two horizontal slots of two distinct black cells: the source in the left column lies in
the closed box of the two slots (its row is the common row of the slot). -/
lemma sepH {n : ℕ} (B : Finset (Point n)) (v : ℕ)
    (hcolinj : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    {z z' : Point n} (hne : z ≠ z') (x x' : Point n) (hx : x ∈ B) (hx' : x' ∈ B)
    (hz : z.1 = x.1 ∧
      ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val)))
    (hz' : z'.1 = x'.1 ∧
      ((x'.2.val < v ∧ z'.2.val + 1 = x'.2.val) ∨ (v ≤ x'.2.val ∧ x'.2.val + 1 = z'.2.val))) :
    ∃ bb ∈ B, min z.1.val z'.1.val ≤ bb.1.val ∧ bb.1.val ≤ max z.1.val z'.1.val ∧
      min z.2.val z'.2.val ≤ bb.2.val ∧ bb.2.val ≤ max z.2.val z'.2.val := by
  have hxx' : x ≠ x' := by
    rintro rfl
    exact hne (Prod.ext (Fin.ext (by rw [hz.1, hz'.1])) (Fin.ext (slot_one hz.2 hz'.2)))
  have hcolne : x.2.val ≠ x'.2.val := fun h => hxx' (hcolinj x hx x' hx' h)
  rcases active_in_box x.2.val x'.2.val z.2.val z'.2.val v hcolne hz.2 hz'.2 with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨x, hx, ?_, ?_, h1, h2⟩
    · have h : x.1.val = z.1.val := congrArg Fin.val hz.1.symm
      rw [h]; exact min_le_left _ _
    · have h : x.1.val = z.1.val := congrArg Fin.val hz.1.symm
      rw [h]; exact le_max_left _ _
  · refine ⟨x', hx', ?_, ?_, h1, h2⟩
    · have h : x'.1.val = z'.1.val := congrArg Fin.val hz'.1.symm
      rw [h]; exact min_le_right _ _
    · have h : x'.1.val = z'.1.val := congrArg Fin.val hz'.1.symm
      rw [h]; exact le_max_right _ _

end Submission.Obl.SlackStar__sepEasy

open Submission.Obl.SlackStar__sepEasy

theorem Submission.SlackStar.sepEasy : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ j : Fin D, (row2 j, col2 j) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → ∀ (u v : ℕ), 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → ∀ (z z' : Imo2025P6.Point n), ((((∃ i : Fin L, (z.2 = col i ∧ (((row i).val < u ∧ z.1.val + 1 = (row i).val) ∨ (u ≤ (row i).val ∧ (row i).val + 1 = z.1.val)))) ∨ (∃ j : Fin D, (z.2 = col2 j ∧ (((row2 j).val < u ∧ z.1.val + 1 = (row2 j).val) ∨ (u ≤ (row2 j).val ∧ (row2 j).val + 1 = z.1.val))))) ∧ ((∃ i : Fin L, (z'.2 = col i ∧ (((row i).val < u ∧ z'.1.val + 1 = (row i).val) ∨ (u ≤ (row i).val ∧ (row i).val + 1 = z'.1.val)))) ∨ (∃ j : Fin D, (z'.2 = col2 j ∧ (((row2 j).val < u ∧ z'.1.val + 1 = (row2 j).val) ∨ (u ≤ (row2 j).val ∧ (row2 j).val + 1 = z'.1.val)))))) ∨ (((∃ i : Fin L, (z.1 = row i ∧ (((col i).val < v ∧ z.2.val + 1 = (col i).val) ∨ (v ≤ (col i).val ∧ (col i).val + 1 = z.2.val)))) ∨ (∃ j : Fin D, (z.1 = row2 j ∧ (((col2 j).val < v ∧ z.2.val + 1 = (col2 j).val) ∨ (v ≤ (col2 j).val ∧ (col2 j).val + 1 = z.2.val))))) ∧ ((∃ i : Fin L, (z'.1 = row i ∧ (((col i).val < v ∧ z'.2.val + 1 = (col i).val) ∨ (v ≤ (col i).val ∧ (col i).val + 1 = z'.2.val)))) ∨ (∃ j : Fin D, (z'.1 = row2 j ∧ (((col2 j).val < v ∧ z'.2.val + 1 = (col2 j).val) ∨ (v ≤ (col2 j).val ∧ (col2 j).val + 1 = z'.2.val))))))) → z ≠ z' → (∃ bb ∈ all_black, min (z).1.val (z').1.val ≤ bb.1.val ∧ bb.1.val ≤ max (z).1.val (z').1.val ∧ min (z).2.val (z').2.val ≤ bb.2.val ∧ bb.2.val ≤ max (z).2.val (z').2.val) := by
  intro n _ hn B hcard hrowinj hcolinj L D row col row2 col2
    hmemI hrowI hcolI hmemJ hrow2J hcol2J u v hu1 hun hv1 hvn hcutI hcutJ z z' hprov hne
  classical
  rcases hprov with ⟨hzV, hz'V⟩ | ⟨hzH, hz'H⟩
  · -- both slots are vertical: their sources lie in the same column only if they are equal
    rcases hzV with ⟨i, hi⟩ | ⟨j, hj⟩
    · rcases hz'V with ⟨i', hi'⟩ | ⟨j', hj'⟩
      · exact sepV B u hrowinj hne (row i, col i) (row i', col i') (hmemI i) (hmemI i') hi hi'
      · exact sepV B u hrowinj hne (row i, col i) (row2 j', col2 j') (hmemI i) (hmemJ j') hi hj'
    · rcases hz'V with ⟨i', hi'⟩ | ⟨j', hj'⟩
      · exact sepV B u hrowinj hne (row2 j, col2 j) (row i', col i') (hmemJ j) (hmemI i') hj hi'
      · exact sepV B u hrowinj hne (row2 j, col2 j) (row2 j', col2 j') (hmemJ j) (hmemJ j') hj hj'
  · -- both slots are horizontal
    rcases hzH with ⟨i, hi⟩ | ⟨j, hj⟩
    · rcases hz'H with ⟨i', hi'⟩ | ⟨j', hj'⟩
      · exact sepH B v hcolinj hne (row i, col i) (row i', col i') (hmemI i) (hmemI i') hi hi'
      · exact sepH B v hcolinj hne (row i, col i) (row2 j', col2 j') (hmemI i) (hmemJ j') hi hj'
    · rcases hz'H with ⟨i', hi'⟩ | ⟨j', hj'⟩
      · exact sepH B v hcolinj hne (row2 j, col2 j) (row i', col i') (hmemJ j) (hmemI i') hj hi'
      · exact sepH B v hcolinj hne (row2 j, col2 j) (row2 j', col2 j') (hmemJ j) (hmemJ j') hj hj'
