import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Obl.FoolingSlackMore__rigid_top_dec_conflict
set_option linter.unusedVariables false

/-!
# `Submission.SlackStar.exclHi`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SlackStar__exclHi`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SlackStar__exclHi/`
belong to this obligation.
-/

open Imo2025P6
open Submission.Lib.Fooling (BetweenBox betweenBox_comm)
open Submission.Obl.FoolingSlackMore__rigid_top_dec_conflict
  (not_between_row_up not_between_row_down not_between_col_left not_between_col_right)

theorem Submission.SlackStar.exclHi : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ j : Fin D, (row2 j, col2 j) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → ∀ (u v : ℕ), 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → ∀ (x0 : Imo2025P6.Point n), x0 ∈ all_black → (∀ i : Fin L, (row i, col i) ≠ x0) → (∀ j : Fin D, (row2 j, col2 j) ≠ x0) → x0.1.val < u → ∀ (a b c d : Imo2025P6.Point n), ((a.1.val + 1 = (x0).1.val ∧ (x0).1.val < u ∧ a.2 = (x0).2) ∨ ((x0).1.val + 1 = a.1.val ∧ u ≤ (x0).1.val ∧ a.2 = (x0).2)) → ((((∃ i : Fin L, (b.2 = col i ∧ (((row i).val < u ∧ b.1.val + 1 = (row i).val) ∨ (u ≤ (row i).val ∧ (row i).val + 1 = b.1.val)))) ∨ (∃ j : Fin D, (b.2 = col2 j ∧ (((row2 j).val < u ∧ b.1.val + 1 = (row2 j).val) ∨ (u ≤ (row2 j).val ∧ (row2 j).val + 1 = b.1.val))))) ∨ ((∃ i : Fin L, (b.1 = row i ∧ (((col i).val < v ∧ b.2.val + 1 = (col i).val) ∨ (v ≤ (col i).val ∧ (col i).val + 1 = b.2.val)))) ∨ (∃ j : Fin D, (b.1 = row2 j ∧ (((col2 j).val < v ∧ b.2.val + 1 = (col2 j).val) ∨ (v ≤ (col2 j).val ∧ (col2 j).val + 1 = b.2.val))))))) → ¬ ((b.2.val + 1 = (x0).2.val ∧ (x0).2.val < v ∧ b.1 = (x0).1) ∨ ((x0).2.val + 1 = b.2.val ∧ v ≤ (x0).2.val ∧ b.1 = (x0).1)) → ¬ (∃ bb ∈ all_black, min (a).1.val (b).1.val ≤ bb.1.val ∧ bb.1.val ≤ max (a).1.val (b).1.val ∧ min (a).2.val (b).2.val ≤ bb.2.val ∧ bb.2.val ≤ max (a).2.val (b).2.val) → a ≠ b → ((c.2.val + 1 = (x0).2.val ∧ (x0).2.val < v ∧ c.1 = (x0).1) ∨ ((x0).2.val + 1 = c.2.val ∧ v ≤ (x0).2.val ∧ c.1 = (x0).1)) → ((((∃ i : Fin L, (d.2 = col i ∧ (((row i).val < u ∧ d.1.val + 1 = (row i).val) ∨ (u ≤ (row i).val ∧ (row i).val + 1 = d.1.val)))) ∨ (∃ j : Fin D, (d.2 = col2 j ∧ (((row2 j).val < u ∧ d.1.val + 1 = (row2 j).val) ∨ (u ≤ (row2 j).val ∧ (row2 j).val + 1 = d.1.val))))) ∨ ((∃ i : Fin L, (d.1 = row i ∧ (((col i).val < v ∧ d.2.val + 1 = (col i).val) ∨ (v ≤ (col i).val ∧ (col i).val + 1 = d.2.val)))) ∨ (∃ j : Fin D, (d.1 = row2 j ∧ (((col2 j).val < v ∧ d.2.val + 1 = (col2 j).val) ∨ (v ≤ (col2 j).val ∧ (col2 j).val + 1 = d.2.val))))))) → ¬ ((d.1.val + 1 = (x0).1.val ∧ (x0).1.val < u ∧ d.2 = (x0).2) ∨ ((x0).1.val + 1 = d.1.val ∧ u ≤ (x0).1.val ∧ d.2 = (x0).2)) → ¬ (∃ bb ∈ all_black, min (c).1.val (d).1.val ≤ bb.1.val ∧ bb.1.val ≤ max (c).1.val (d).1.val ∧ min (c).2.val (d).2.val ≤ bb.2.val ∧ bb.2.val ≤ max (c).2.val (d).2.val) → c ≠ d → False := by
  intro n _ hn B hcard hrow hcol L D row col row2 col2 hIs hIrow hIcol hJs hJrow hJcol
    u v hu1 hun hv1 hvn hcutI hcutJ x0 hx0B hx0I hx0J hx0lt
    a b c d ha hb hbH hsepab hab hc hd hdV hsepcd hcd
  -- The two separation hypotheses, in `BetweenBox` form.
  have hsepab' : ¬ ∃ bb ∈ B, BetweenBox a b bb := by
    simpa only [Submission.Lib.Fooling.BetweenBox] using hsepab
  have hsepcd' : ¬ ∃ bb ∈ B, BetweenBox c d bb := by
    simpa only [Submission.Lib.Fooling.BetweenBox] using hsepcd
  -- `a` is the vertical slot of `x0` above the cut.
  have ha' : a.1.val + 1 = x0.1.val ∧ a.2 = x0.2 := by
    rcases ha with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨h1, h3⟩
    · omega
  obtain ⟨harow, hacol⟩ := ha'
  have hab0 : ¬ BetweenBox a b x0 := fun h => hsepab' ⟨x0, hx0B, h⟩
  have hba : ∀ x : Point n, x ∈ B → ¬ BetweenBox b a x :=
    fun x hx h => hsepab' ⟨x, hx, betweenBox_comm h⟩
  rcases hc with ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩
  · -- ## `x0` is `NW`: `c0 < v`, `c = (r0, c0 - 1)`
    have hcd0 : ¬ BetweenBox c d x0 := fun h => hsepcd' ⟨x0, hx0B, h⟩
    have hdc : ∀ x : Point n, x ∈ B → ¬ BetweenBox d c x :=
      fun x hx h => hsepcd' ⟨x, hx, betweenBox_comm h⟩
    -- ### The slot `b` is the `HL` slot of an `I`-cell above and right of `x0`.
    have hbNW : ∃ i : Fin L, b.1 = row i ∧ b.2.val + 1 = (col i).val ∧ (col i).val < v ∧
        (row i).val < x0.1.val ∧ x0.2.val < (col i).val := by
      rcases hb with (⟨i, hb2, hbcase⟩ | ⟨j, hb2, hbcase⟩) |
        (⟨i, hb1, hbcase⟩ | ⟨j, hb1, hbcase⟩)
      · -- vertical slot of an `I`-cell
        rcases hbcase with ⟨hbu, hbr⟩ | ⟨hbu, hbr⟩
        · -- `VA`: its source has row `r0`, hence is `x0`
          exfalso
          have h1 : b.1.val ≤ a.1.val := not_between_row_up hab0 hacol.symm harow.symm
          have h2 : a.1.val ≤ b.1.val := not_between_row_up (hba (row i, col i) (hIs i)) hb2.symm hbr.symm
          have hrow_eq : (row i).val = x0.1.val := by omega
          exact hx0I i (hrow (row i, col i) (hIs i) x0 hx0B hrow_eq)
        · -- `VB`: its source would have to be both below and above the cut
          exfalso
          have h1 : b.1.val ≤ a.1.val := not_between_row_up hab0 hacol.symm harow.symm
          omega
      · -- vertical slot of a `J`-cell: the same two arguments
        rcases hbcase with ⟨hbu, hbr⟩ | ⟨hbu, hbr⟩
        · -- `VA`
          exfalso
          have h1 : b.1.val ≤ a.1.val := not_between_row_up hab0 hacol.symm harow.symm
          have h2 : a.1.val ≤ b.1.val := not_between_row_up (hba (row2 j, col2 j) (hJs j)) hb2.symm hbr.symm
          have hrow_eq : (row2 j).val = x0.1.val := by omega
          exact hx0J j (hrow (row2 j, col2 j) (hJs j) x0 hx0B hrow_eq)
        · -- `VB`
          exfalso
          have h1 : b.1.val ≤ a.1.val := not_between_row_up hab0 hacol.symm harow.symm
          omega
      · -- horizontal slot of an `I`-cell
        rcases hbcase with ⟨hbc, hbr⟩ | ⟨hbc, hbr⟩
        · -- `HL`: the source is above `x0` and right of it
          have h1 : b.1.val ≤ a.1.val := not_between_row_up hab0 hacol.symm harow.symm
          have h2 : a.2.val ≤ b.2.val :=
            not_between_col_left (hba (row i, col i) (hIs i)) hb1.symm hbr.symm
          have hb1v : b.1.val = (row i).val := congrArg Fin.val hb1
          have hacolv : a.2.val = x0.2.val := congrArg Fin.val hacol
          exact ⟨i, hb1, hbr, hbc, by omega, by omega⟩
        · -- `HR`: its source would be right of the cut and left of `x0 < v`
          exfalso
          have h1 : b.1.val ≤ a.1.val := not_between_row_up hab0 hacol.symm harow.symm
          have h2 : b.2.val ≤ a.2.val :=
            not_between_col_right (hba (row i, col i) (hIs i)) hb1.symm hbr
          omega
      · -- horizontal slot of a `J`-cell
        rcases hbcase with ⟨hbc, hbr⟩ | ⟨hbc, hbr⟩
        · -- `HL`: the source would be `NW` and on the decreasing chain, which (C2) forbids
          exfalso
          have h1 : b.1.val ≤ a.1.val := not_between_row_up hab0 hacol.symm harow.symm
          have h2 : a.2.val ≤ b.2.val :=
            not_between_col_left (hba (row2 j, col2 j) (hJs j)) hb1.symm hbr.symm
          have hb1v : b.1.val = (row2 j).val := congrArg Fin.val hb1
          have hacolv : a.2.val = x0.2.val := congrArg Fin.val hacol
          have hrowlt : (row2 j).val < u := by omega
          have hcut := (hcutJ j).mp hrowlt
          omega
        · -- `HR`: its source would be left of the cut and right of `x0 < v`
          exfalso
          have h1 : b.1.val ≤ a.1.val := not_between_row_up hab0 hacol.symm harow.symm
          have h2 : b.2.val ≤ a.2.val :=
            not_between_col_right (hba (row2 j, col2 j) (hJs j)) hb1.symm hbr
          have hacolv : a.2.val = x0.2.val := congrArg Fin.val hacol
          omega
    -- ### The slot `d` is the `VA` slot of an `I`-cell below and left of `x0`.
    have hdNW : ∃ i : Fin L, d.1.val + 1 = (row i).val ∧ d.2 = col i ∧
        x0.1.val < (row i).val ∧ (col i).val < x0.2.val := by
      rcases hd with (⟨i, hd2, hdcase⟩ | ⟨j, hd2, hdcase⟩) |
        (⟨i, hd1, hdcase⟩ | ⟨j, hd1, hdcase⟩)
      · -- vertical slot of an `I`-cell
        rcases hdcase with ⟨hdu, hdr⟩ | ⟨hdu, hdr⟩
        · -- `VA`: the source is below and left of `x0`
          have h1 : d.2.val ≤ c.2.val := not_between_col_left hcd0 hc3.symm hc1.symm
          have h2 : c.1.val ≤ d.1.val :=
            not_between_row_up (hdc (row i, col i) (hIs i)) hd2.symm hdr.symm
          have hc3v : c.1.val = x0.1.val := congrArg Fin.val hc3
          exact ⟨i, hdr, hd2, by omega, by omega⟩
        · -- `VB`: its source would have to be below and above the cut
          exfalso
          have h1 : d.2.val ≤ c.2.val := not_between_col_left hcd0 hc3.symm hc1.symm
          have h2 : d.1.val ≤ c.1.val :=
            not_between_row_down (hdc (row i, col i) (hIs i)) hd2.symm hdr
          have hc3v : c.1.val = x0.1.val := congrArg Fin.val hc3
          omega
      · -- vertical slot of a `J`-cell
        rcases hdcase with ⟨hdu, hdr⟩ | ⟨hdu, hdr⟩
        · -- `VA`: the source would be `NW` and on the decreasing chain, which (C2) forbids
          exfalso
          have h1 : d.2.val ≤ c.2.val := not_between_col_left hcd0 hc3.symm hc1.symm
          have h2 : c.1.val ≤ d.1.val :=
            not_between_row_up (hdc (row2 j, col2 j) (hJs j)) hd2.symm hdr.symm
          have hc3v : c.1.val = x0.1.val := congrArg Fin.val hc3
          have hcut := (hcutJ j).mp hdu
          omega
        · -- `VB`
          exfalso
          have h1 : d.2.val ≤ c.2.val := not_between_col_left hcd0 hc3.symm hc1.symm
          have h2 : d.1.val ≤ c.1.val :=
            not_between_row_down (hdc (row2 j, col2 j) (hJs j)) hd2.symm hdr
          have hc3v : c.1.val = x0.1.val := congrArg Fin.val hc3
          omega
      · -- horizontal slot of an `I`-cell
        rcases hdcase with ⟨hdc', hdr⟩ | ⟨hdc', hdr⟩
        · -- `HL`: the source has column `c0`, hence is `x0`
          exfalso
          have h1 : d.2.val ≤ c.2.val := not_between_col_left hcd0 hc3.symm hc1.symm
          have h2 : c.2.val ≤ d.2.val :=
            not_between_col_left (hdc (row i, col i) (hIs i)) hd1.symm hdr.symm
          have hcol_eq : (col i).val = x0.2.val := by omega
          exact hx0I i (hcol (row i, col i) (hIs i) x0 hx0B hcol_eq)
        · -- `HR`: its source would be right of the cut and left of `x0 < v`
          exfalso
          have h1 : d.2.val ≤ c.2.val := not_between_col_left hcd0 hc3.symm hc1.symm
          omega
      · -- horizontal slot of a `J`-cell
        rcases hdcase with ⟨hdc', hdr⟩ | ⟨hdc', hdr⟩
        · -- `HL`: the source has column `c0`, hence is `x0`
          exfalso
          have h1 : d.2.val ≤ c.2.val := not_between_col_left hcd0 hc3.symm hc1.symm
          have h2 : c.2.val ≤ d.2.val :=
            not_between_col_left (hdc (row2 j, col2 j) (hJs j)) hd1.symm hdr.symm
          have hcol_eq : (col2 j).val = x0.2.val := by omega
          exact hx0J j (hcol (row2 j, col2 j) (hJs j) x0 hx0B hcol_eq)
        · -- `HR`: its source would be right of the cut and left of `x0 < v`
          exfalso
          have h1 : d.2.val ≤ c.2.val := not_between_col_left hcd0 hc3.symm hc1.symm
          omega
    obtain ⟨i₁, hb1, hb2, hb3, hb4, hb5⟩ := hbNW
    obtain ⟨i₂, hd1, hd2, hd3, hd4⟩ := hdNW
    -- Chain `I` grows in the row: `i₁ < i₂`, but its column would have to shrink.
    have hne : i₁ ≠ i₂ := by
      intro h
      subst h
      omega
    have hlt : i₁ < i₂ := by
      rcases lt_trichotomy i₁ i₂ with h | h | h
      · exact h
      · exact absurd h hne
      · have hrow_lt : (row i₂).val < (row i₁).val := by simpa using hIrow i₂ i₁ h
        omega
    have hcol_lt : (col i₁).val < (col i₂).val := by simpa using hIcol i₁ i₂ hlt
    omega
  · -- ## `x0` is `NE`: `v ≤ c0`, `c = (r0, c0 + 1)`
    have hcd0 : ¬ BetweenBox c d x0 := fun h => hsepcd' ⟨x0, hx0B, h⟩
    have hdc : ∀ x : Point n, x ∈ B → ¬ BetweenBox d c x :=
      fun x hx h => hsepcd' ⟨x, hx, betweenBox_comm h⟩
    -- ### The slot `b` is the `HR` slot of a `J`-cell above and left of `x0`.
    have hbNE : ∃ j : Fin D, b.1 = row2 j ∧ (col2 j).val + 1 = b.2.val ∧ v ≤ (col2 j).val ∧
        (row2 j).val < x0.1.val ∧ (col2 j).val < x0.2.val := by
      rcases hb with (⟨i, hb2, hbcase⟩ | ⟨j, hb2, hbcase⟩) |
        (⟨i, hb1, hbcase⟩ | ⟨j, hb1, hbcase⟩)
      · -- vertical slot of an `I`-cell
        rcases hbcase with ⟨hbu, hbr⟩ | ⟨hbu, hbr⟩
        · -- `VA`: its source has row `r0`, hence is `x0`
          exfalso
          have h1 : b.1.val ≤ a.1.val := not_between_row_up hab0 hacol.symm harow.symm
          have h2 : a.1.val ≤ b.1.val := not_between_row_up (hba (row i, col i) (hIs i)) hb2.symm hbr.symm
          have hrow_eq : (row i).val = x0.1.val := by omega
          exact hx0I i (hrow (row i, col i) (hIs i) x0 hx0B hrow_eq)
        · -- `VB`: its source would have to be both below and above the cut
          exfalso
          have h1 : b.1.val ≤ a.1.val := not_between_row_up hab0 hacol.symm harow.symm
          omega
      · -- vertical slot of a `J`-cell: the same two arguments
        rcases hbcase with ⟨hbu, hbr⟩ | ⟨hbu, hbr⟩
        · -- `VA`
          exfalso
          have h1 : b.1.val ≤ a.1.val := not_between_row_up hab0 hacol.symm harow.symm
          have h2 : a.1.val ≤ b.1.val := not_between_row_up (hba (row2 j, col2 j) (hJs j)) hb2.symm hbr.symm
          have hrow_eq : (row2 j).val = x0.1.val := by omega
          exact hx0J j (hrow (row2 j, col2 j) (hJs j) x0 hx0B hrow_eq)
        · -- `VB`
          exfalso
          have h1 : b.1.val ≤ a.1.val := not_between_row_up hab0 hacol.symm harow.symm
          omega
      · -- horizontal slot of an `I`-cell
        rcases hbcase with ⟨hbc, hbr⟩ | ⟨hbc, hbr⟩
        · -- `HL`: the source would be left of the cut and right of `x0 ≥ v`
          exfalso
          have h1 : b.1.val ≤ a.1.val := not_between_row_up hab0 hacol.symm harow.symm
          have h2 : a.2.val ≤ b.2.val :=
            not_between_col_left (hba (row i, col i) (hIs i)) hb1.symm hbr.symm
          have hacolv : a.2.val = x0.2.val := congrArg Fin.val hacol
          omega
        · -- `HR`: the source would be `NE` and on the increasing chain, which (C1) forbids
          exfalso
          have h1 : b.1.val ≤ a.1.val := not_between_row_up hab0 hacol.symm harow.symm
          have h2 : b.2.val ≤ a.2.val :=
            not_between_col_right (hba (row i, col i) (hIs i)) hb1.symm hbr
          have hb1v : b.1.val = (row i).val := congrArg Fin.val hb1
          have hacolv : a.2.val = x0.2.val := congrArg Fin.val hacol
          have hrowlt : (row i).val < u := by omega
          have hcut := (hcutI i).mp hrowlt
          omega
      · -- horizontal slot of a `J`-cell
        rcases hbcase with ⟨hbc, hbr⟩ | ⟨hbc, hbr⟩
        · -- `HL`: the source would be left of the cut and right of `x0 ≥ v`
          exfalso
          have h1 : b.1.val ≤ a.1.val := not_between_row_up hab0 hacol.symm harow.symm
          have h2 : a.2.val ≤ b.2.val :=
            not_between_col_left (hba (row2 j, col2 j) (hJs j)) hb1.symm hbr.symm
          have hacolv : a.2.val = x0.2.val := congrArg Fin.val hacol
          omega
        · -- `HR`: the source is above and left of `x0`
          have h1 : b.1.val ≤ a.1.val := not_between_row_up hab0 hacol.symm harow.symm
          have h2 : b.2.val ≤ a.2.val :=
            not_between_col_right (hba (row2 j, col2 j) (hJs j)) hb1.symm hbr
          have hb1v : b.1.val = (row2 j).val := congrArg Fin.val hb1
          have hacolv : a.2.val = x0.2.val := congrArg Fin.val hacol
          exact ⟨j, hb1, hbr, hbc, by omega, by omega⟩
    -- ### The slot `d` is the `VA` slot of a `J`-cell below and right of `x0`.
    have hdNE : ∃ j : Fin D, d.1.val + 1 = (row2 j).val ∧ d.2 = col2 j ∧
        x0.1.val < (row2 j).val ∧ x0.2.val < (col2 j).val := by
      rcases hd with (⟨i, hd2, hdcase⟩ | ⟨j, hd2, hdcase⟩) |
        (⟨i, hd1, hdcase⟩ | ⟨j, hd1, hdcase⟩)
      · -- vertical slot of an `I`-cell
        rcases hdcase with ⟨hdu, hdr⟩ | ⟨hdu, hdr⟩
        · -- `VA`: the source would be `NE` and on the increasing chain, which (C1) forbids
          exfalso
          have h1 : c.2.val ≤ d.2.val := not_between_col_right hcd0 hc3.symm hc1
          have h2 : c.1.val ≤ d.1.val :=
            not_between_row_up (hdc (row i, col i) (hIs i)) hd2.symm hdr.symm
          have hc1v : c.2.val = x0.2.val + 1 := hc1.symm
          have hcut := (hcutI i).mp hdu
          omega
        · -- `VB`: its source would have to be both below and above the cut
          exfalso
          have h1 : c.2.val ≤ d.2.val := not_between_col_right hcd0 hc3.symm hc1
          have h2 : d.1.val ≤ c.1.val :=
            not_between_row_down (hdc (row i, col i) (hIs i)) hd2.symm hdr
          have hc3v : c.1.val = x0.1.val := congrArg Fin.val hc3
          omega
      · -- vertical slot of a `J`-cell
        rcases hdcase with ⟨hdu, hdr⟩ | ⟨hdu, hdr⟩
        · -- `VA`: the source is below and right of `x0`
          have h1 : c.2.val ≤ d.2.val := not_between_col_right hcd0 hc3.symm hc1
          have h2 : c.1.val ≤ d.1.val :=
            not_between_row_up (hdc (row2 j, col2 j) (hJs j)) hd2.symm hdr.symm
          have hc3v : c.1.val = x0.1.val := congrArg Fin.val hc3
          exact ⟨j, hdr, hd2, by omega, by omega⟩
        · -- `VB`
          exfalso
          have h1 : c.2.val ≤ d.2.val := not_between_col_right hcd0 hc3.symm hc1
          have h2 : d.1.val ≤ c.1.val :=
            not_between_row_down (hdc (row2 j, col2 j) (hJs j)) hd2.symm hdr
          have hc3v : c.1.val = x0.1.val := congrArg Fin.val hc3
          omega
      · -- horizontal slot of an `I`-cell
        rcases hdcase with ⟨hdc', hdr⟩ | ⟨hdc', hdr⟩
        · -- `HL`: the source would be right of the cut and left of `x0 ≥ v`
          exfalso
          have h1 : c.2.val ≤ d.2.val := not_between_col_right hcd0 hc3.symm hc1
          omega
        · -- `HR`: the source has column `c0`, hence is `x0`
          exfalso
          have h1 : c.2.val ≤ d.2.val := not_between_col_right hcd0 hc3.symm hc1
          have h2 : d.2.val ≤ c.2.val :=
            not_between_col_right (hdc (row i, col i) (hIs i)) hd1.symm hdr
          have hcol_eq : (col i).val = x0.2.val := by omega
          exact hx0I i (hcol (row i, col i) (hIs i) x0 hx0B hcol_eq)
      · -- horizontal slot of a `J`-cell
        rcases hdcase with ⟨hdc', hdr⟩ | ⟨hdc', hdr⟩
        · -- `HL`: the source would be right of the cut and left of `x0 ≥ v`
          exfalso
          have h1 : c.2.val ≤ d.2.val := not_between_col_right hcd0 hc3.symm hc1
          omega
        · -- `HR`: the source has column `c0`, hence is `x0`
          exfalso
          have h1 : c.2.val ≤ d.2.val := not_between_col_right hcd0 hc3.symm hc1
          have h2 : d.2.val ≤ c.2.val :=
            not_between_col_right (hdc (row2 j, col2 j) (hJs j)) hd1.symm hdr
          have hcol_eq : (col2 j).val = x0.2.val := by omega
          exact hx0J j (hcol (row2 j, col2 j) (hJs j) x0 hx0B hcol_eq)
    obtain ⟨j₁, hb1, hb2, hb3, hb4, hb5⟩ := hbNE
    obtain ⟨j₂, hd1, hd2, hd3, hd4⟩ := hdNE
    -- Chain `J` grows in the row and shrinks in the column.
    have hne : j₁ ≠ j₂ := by
      intro h
      subst h
      omega
    have hlt : j₁ < j₂ := by
      rcases lt_trichotomy j₁ j₂ with h | h | h
      · exact h
      · exact absurd h hne
      · have hrow_lt : (row2 j₂).val < (row2 j₁).val := by simpa using hJrow j₂ j₁ h
        omega
    have hcol_lt : (col2 j₂).val < (col2 j₁).val := by simpa using hJcol j₁ j₂ hlt
    omega
