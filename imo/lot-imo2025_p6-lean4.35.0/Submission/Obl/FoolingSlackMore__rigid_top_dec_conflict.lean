import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackMore.rigid_top_dec_conflict`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackMore__rigid_top_dec_conflict`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackMore__rigid_top_dec_conflict/`
belong to this obligation.

## Proof

A cell of the star `S0` is the centre `(u-1, v-1)`, a vertical flag (one row away from a black
cell of its column, on the side of that black cell away from the cut row `u`), or a horizontal
flag (one column away from a black cell of its row, away from the cut column `v`).

* A star cell is never black: it lies in its own closed box with any other star cell.
* The centre is never a flag, and the source of any flag of another star cell lies in the box
  with the centre, so a non-separated pair contains no centre.
* If `x` is the source of `z` (same column, one row away) and `x` is not in `Box z z'`, then the
  position of the source relative to the cut forces `z'` to be on the same side of `z` as the
  cut: source below `z` gives `z'.1 ≤ z.1`, source above gives `z.1 ≤ z'.1`.  Same in columns.
* Hence two vertical flags would give two black cells in one row (or clash through the cut), and
  two horizontal flags two in one column.  So one star cell is a vertical flag and the other a
  horizontal one, and the four quadrant combinations are exactly the four disjuncts of the
  statement, the required inequalities being the box inequalities above.
-/

namespace Submission.Obl.FoolingSlackMore__rigid_top_dec_conflict

open Imo2025P6
open Submission.Lib.Fooling (BetweenBox betweenBox_comm)

variable {n : ℕ}

/-! ## The star of the cut -/

/-- `w` is the centre cell `(u - 1, v - 1)` of the cut. -/
abbrev CutCentre (u v : ℕ) (w : Point n) : Prop :=
  w.1.val + 1 = u ∧ w.2.val + 1 = v

/-- `w` is a vertical flag of the black cell `x`: `w` sits in the column of `x`, one row away,
on the side of `x` away from the cut row `u`. -/
abbrev VFlag (B : Finset (Point n)) (u : ℕ) (w x : Point n) : Prop :=
  x ∈ B ∧ x.2 = w.2 ∧
    ((x.1.val < u ∧ w.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = w.1.val))

/-- `w` is a horizontal flag of the black cell `x`: `w` sits in the row of `x`, one column away,
on the side of `x` away from the cut column `v`. -/
abbrev HFlag (B : Finset (Point n)) (v : ℕ) (w x : Point n) : Prop :=
  x ∈ B ∧ x.1 = w.1 ∧
    ((x.2.val < v ∧ w.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = w.2.val))

/-- `w` has some vertical flag source. -/
abbrev HasV (B : Finset (Point n)) (u : ℕ) (w : Point n) : Prop := ∃ x, VFlag B u w x

/-- `w` has some horizontal flag source. -/
abbrev HasH (B : Finset (Point n)) (v : ℕ) (w : Point n) : Prop := ∃ x, HFlag B v w x

/-! ## The four disjuncts of the statement -/

abbrev ConflictDisj1 (B : Finset (Point n)) (u v : ℕ) (z z' : Point n) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B, y.1.val < x.1.val ∧ x.2.val < y.2.val ∧ x.1.val < u ∧ y.2.val < v ∧
    ((z.1.val + 1 = x.1.val ∧ z.2.val = x.2.val ∧ z'.1.val = y.1.val ∧ z'.2.val + 1 = y.2.val) ∨
     (z'.1.val + 1 = x.1.val ∧ z'.2.val = x.2.val ∧ z.1.val = y.1.val ∧ z.2.val + 1 = y.2.val))

abbrev ConflictDisj2 (B : Finset (Point n)) (u v : ℕ) (z z' : Point n) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B, y.1.val < x.1.val ∧ y.2.val < x.2.val ∧ x.1.val < u ∧ v ≤ y.2.val ∧
    ((z.1.val + 1 = x.1.val ∧ z.2.val = x.2.val ∧ z'.1.val = y.1.val ∧ y.2.val + 1 = z'.2.val) ∨
     (z'.1.val + 1 = x.1.val ∧ z'.2.val = x.2.val ∧ z.1.val = y.1.val ∧ y.2.val + 1 = z.2.val))

abbrev ConflictDisj3 (B : Finset (Point n)) (u v : ℕ) (z z' : Point n) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B, x.1.val < y.1.val ∧ x.2.val < y.2.val ∧ u ≤ x.1.val ∧ y.2.val < v ∧
    ((x.1.val + 1 = z.1.val ∧ z.2.val = x.2.val ∧ z'.1.val = y.1.val ∧ z'.2.val + 1 = y.2.val) ∨
     (x.1.val + 1 = z'.1.val ∧ z'.2.val = x.2.val ∧ z.1.val = y.1.val ∧ z.2.val + 1 = y.2.val))

abbrev ConflictDisj4 (B : Finset (Point n)) (u v : ℕ) (z z' : Point n) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B, x.1.val < y.1.val ∧ y.2.val < x.2.val ∧ u ≤ x.1.val ∧ v ≤ y.2.val ∧
    ((x.1.val + 1 = z.1.val ∧ z.2.val = x.2.val ∧ z'.1.val = y.1.val ∧ y.2.val + 1 = z'.2.val) ∨
     (x.1.val + 1 = z'.1.val ∧ z'.2.val = x.2.val ∧ z.1.val = y.1.val ∧ y.2.val + 1 = z.2.val))

/-! ## Elementary box facts -/

/-- Every cell lies in its own closed box with any other cell. -/
lemma betweenBox_self (z z' : Point n) : BetweenBox z z' z :=
  ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _⟩

/-- If the source `x` of `z` sits one row below `z` in the same column and is not in the closed
box of `z` and `z'`, then `z'` is not below `z`. -/
lemma not_between_row_up {z z' x : Point n} (h : ¬ BetweenBox z z' x)
    (hcol : x.2 = z.2) (hrow : x.1.val = z.1.val + 1) : z'.1.val ≤ z.1.val := by
  by_contra hcon
  rw [not_le] at hcon
  apply h
  simp only [BetweenBox]
  have hcv : x.2.val = z.2.val := congrArg Fin.val hcol
  omega

/-- If the source `x` of `z` sits one row above `z` in the same column and is not in the closed
box of `z` and `z'`, then `z` is not below `z'`. -/
lemma not_between_row_down {z z' x : Point n} (h : ¬ BetweenBox z z' x)
    (hcol : x.2 = z.2) (hrow : x.1.val + 1 = z.1.val) : z.1.val ≤ z'.1.val := by
  by_contra hcon
  rw [not_le] at hcon
  apply h
  simp only [BetweenBox]
  have hcv : x.2.val = z.2.val := congrArg Fin.val hcol
  omega

/-- If the source `x` of `z` sits one column right of `z` in the same row and is not in the
closed box of `z` and `z'`, then `z'` is not right of `z`. -/
lemma not_between_col_left {z z' x : Point n} (h : ¬ BetweenBox z z' x)
    (hrow : x.1 = z.1) (hcol : x.2.val = z.2.val + 1) : z'.2.val ≤ z.2.val := by
  by_contra hcon
  rw [not_le] at hcon
  apply h
  simp only [BetweenBox]
  have hrv : x.1.val = z.1.val := congrArg Fin.val hrow
  omega

/-- If the source `x` of `z` sits one column left of `z` in the same row and is not in the
closed box of `z` and `z'`, then `z` is not right of `z'`. -/
lemma not_between_col_right {z z' x : Point n} (h : ¬ BetweenBox z z' x)
    (hrow : x.1 = z.1) (hcol : x.2.val + 1 = z.2.val) : z.2.val ≤ z'.2.val := by
  by_contra hcon
  rw [not_le] at hcon
  apply h
  simp only [BetweenBox]
  have hrv : x.1.val = z.1.val := congrArg Fin.val hrow
  omega

/-! ## The centre is never in a non-separated pair -/

/-- The source of a vertical flag of `w'` lies in the closed box of the centre `w` and `w'`. -/
lemma centre_between_v {u v : ℕ} {w w' x : Point n} {B : Finset (Point n)}
    (hc : CutCentre u v w) (h : VFlag B u w' x) : BetweenBox w w' x := by
  obtain ⟨-, hx2, hcase⟩ := h
  obtain ⟨h1, -⟩ := hc
  have hx2v : x.2.val = w'.2.val := congrArg Fin.val hx2
  rcases hcase with ⟨hxu, hxr⟩ | ⟨hxu, hxr⟩
  · simp only [BetweenBox]; omega
  · simp only [BetweenBox]; omega

/-- The source of a horizontal flag of `w'` lies in the closed box of the centre `w` and `w'`. -/
lemma centre_between_h {u v : ℕ} {w w' x : Point n} {B : Finset (Point n)}
    (hc : CutCentre u v w) (h : HFlag B v w' x) : BetweenBox w w' x := by
  obtain ⟨-, hx1, hcase⟩ := h
  obtain ⟨-, h2⟩ := hc
  have hx1v : x.1.val = w'.1.val := congrArg Fin.val hx1
  rcases hcase with ⟨hxv, hxr⟩ | ⟨hxv, hxr⟩
  · simp only [BetweenBox]; omega
  · simp only [BetweenBox]; omega

/-- Two centres of the same cut are the same cell. -/
lemma cutCentre_eq {u v : ℕ} {w w' : Point n} (h : CutCentre u v w) (h' : CutCentre u v w') :
    w = w' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  have hw1 : w.1 = w'.1 := Fin.ext (by omega)
  have hw2 : w.2 = w'.2 := Fin.ext (by omega)
  exact Prod.ext hw1 hw2

/-! ## Two vertical flags, or two horizontal flags, are separated -/

/-- **Two vertical flags of the same cut are always separated** (a black cell lies in the box):
equal rows would put two black cells in one row, and the opposite cut sides clash. -/
lemma not_both_V {u : ℕ} {z z' : Point n} {B : Finset (Point n)}
    (hV : HasV B u z) (hV' : HasV B u z')
    (hsep : ¬ ∃ b ∈ B, BetweenBox z z' b)
    (hBrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q) (hne : z ≠ z') : False := by
  obtain ⟨x, hxB, hx2, hxcase⟩ := hV
  obtain ⟨y, hyB, hy2, hycase⟩ := hV'
  have hnx : ¬ BetweenBox z z' x := fun h => hsep ⟨x, hxB, h⟩
  have hny : ¬ BetweenBox z' z y := fun h => hsep ⟨y, hyB, betweenBox_comm h⟩
  rcases hxcase with ⟨hxu, hxr⟩ | ⟨hxu, hxr⟩
  · -- the source of `z` is below `z` and above the cut
    have hxz : z'.1.val ≤ z.1.val := not_between_row_up hnx hx2 hxr.symm
    rcases hycase with ⟨hyu, hyr⟩ | ⟨hyu, hyr⟩
    · -- both sources below: the two rows agree, so the two sources do too
      have hzy : z.1.val ≤ z'.1.val := not_between_row_up hny hy2 hyr.symm
      have hxy : x = y := hBrow x hxB y hyB (by omega)
      have hz1 : z.1 = z'.1 := Fin.ext (by omega)
      have hz2 : z.2 = z'.2 := by rw [← hx2, ← hy2]; exact congrArg Prod.snd hxy
      exact hne (Prod.ext hz1 hz2)
    · -- the source of `z` is below the cut, that of `z'` above it
      have hzy : z'.1.val ≤ z.1.val := not_between_row_down hny hy2 hyr
      omega
  · -- the source of `z` is above `z` and below the cut
    have hxz : z.1.val ≤ z'.1.val := not_between_row_down hnx hx2 hxr
    rcases hycase with ⟨hyu, hyr⟩ | ⟨hyu, hyr⟩
    · -- opposite cut sides again
      have hzy : z.1.val ≤ z'.1.val := not_between_row_up hny hy2 hyr.symm
      omega
    · -- both sources above: the two rows agree, so the two sources do too
      have hzy : z'.1.val ≤ z.1.val := not_between_row_down hny hy2 hyr
      have hxy : x = y := hBrow x hxB y hyB (by omega)
      have hz1 : z.1 = z'.1 := Fin.ext (by omega)
      have hz2 : z.2 = z'.2 := by rw [← hx2, ← hy2]; exact congrArg Prod.snd hxy
      exact hne (Prod.ext hz1 hz2)

/-- **Two horizontal flags of the same cut are always separated.** -/
lemma not_both_H {v : ℕ} {z z' : Point n} {B : Finset (Point n)}
    (hH : HasH B v z) (hH' : HasH B v z')
    (hsep : ¬ ∃ b ∈ B, BetweenBox z z' b)
    (hBcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q) (hne : z ≠ z') : False := by
  obtain ⟨x, hxB, hx1, hxcase⟩ := hH
  obtain ⟨y, hyB, hy1, hycase⟩ := hH'
  have hnx : ¬ BetweenBox z z' x := fun h => hsep ⟨x, hxB, h⟩
  have hny : ¬ BetweenBox z' z y := fun h => hsep ⟨y, hyB, betweenBox_comm h⟩
  rcases hxcase with ⟨hxu, hxr⟩ | ⟨hxu, hxr⟩
  · -- the source of `z` is right of `z` and left of the cut
    have hxz : z'.2.val ≤ z.2.val := not_between_col_left hnx hx1 hxr.symm
    rcases hycase with ⟨hyu, hyr⟩ | ⟨hyu, hyr⟩
    · -- both sources right: the two columns agree, so the two sources do too
      have hzy : z.2.val ≤ z'.2.val := not_between_col_left hny hy1 hyr.symm
      have hxy : x = y := hBcol x hxB y hyB (by omega)
      have hz1 : z.1 = z'.1 := by rw [← hx1, ← hy1]; exact congrArg Prod.fst hxy
      have hz2 : z.2 = z'.2 := Fin.ext (by omega)
      exact hne (Prod.ext hz1 hz2)
    · -- opposite cut sides
      have hzy : z'.2.val ≤ z.2.val := not_between_col_right hny hy1 hyr
      omega
  · -- the source of `z` is left of `z` and right of the cut
    have hxz : z.2.val ≤ z'.2.val := not_between_col_right hnx hx1 hxr
    rcases hycase with ⟨hyu, hyr⟩ | ⟨hyu, hyr⟩
    · -- opposite cut sides
      have hzy : z.2.val ≤ z'.2.val := not_between_col_left hny hy1 hyr.symm
      omega
    · -- both sources left: the two columns agree, so the two sources do too
      have hzy : z'.2.val ≤ z.2.val := not_between_col_right hny hy1 hyr
      have hxy : x = y := hBcol x hxB y hyB (by omega)
      have hz1 : z.1 = z'.1 := by rw [← hx1, ← hy1]; exact congrArg Prod.fst hxy
      have hz2 : z.2 = z'.2 := Fin.ext (by omega)
      exact hne (Prod.ext hz1 hz2)

/-! ## The four quadrant conflicts -/

/-- `z` an upper vertical flag (source below, above the cut) and `z'` a left horizontal flag
(source right, left of the cut): the first disjunct. -/
lemma conflict_AC {u v : ℕ} {z z' x y : Point n} {B : Finset (Point n)}
    (hsep : ¬ ∃ b ∈ B, BetweenBox z z' b)
    (hxB : x ∈ B) (hyB : y ∈ B)
    (hxA : z.1.val + 1 = x.1.val) (hxc : x.2 = z.2) (hxu : x.1.val < u)
    (hyC : z'.2.val + 1 = y.2.val) (hyr : y.1 = z'.1) (hyv : y.2.val < v) :
    ConflictDisj1 B u v z z' := by
  have hnx : ¬ BetweenBox z z' x := fun h => hsep ⟨x, hxB, h⟩
  have hny : ¬ BetweenBox z' z y := fun h => hsep ⟨y, hyB, betweenBox_comm h⟩
  have h1 : y.1.val < x.1.val := by
    have h := not_between_row_up hnx hxc hxA.symm
    have hyv' : y.1.val = z'.1.val := congrArg Fin.val hyr
    omega
  have h2 : x.2.val < y.2.val := by
    have h := not_between_col_left hny hyr (by omega : y.2.val = z'.2.val + 1)
    have hxc' : z.2.val = x.2.val := (congrArg Fin.val hxc).symm
    omega
  exact ⟨x, hxB, y, hyB, h1, h2, hxu, hyv,
    Or.inl ⟨hxA, (congrArg Fin.val hxc).symm, (congrArg Fin.val hyr).symm, hyC⟩⟩

/-- `z` an upper vertical flag and `z'` a right horizontal flag (source left, right of the cut):
the second disjunct. -/
lemma conflict_AD {u v : ℕ} {z z' x y : Point n} {B : Finset (Point n)}
    (hsep : ¬ ∃ b ∈ B, BetweenBox z z' b)
    (hxB : x ∈ B) (hyB : y ∈ B)
    (hxA : z.1.val + 1 = x.1.val) (hxc : x.2 = z.2) (hxu : x.1.val < u)
    (hyD : y.2.val + 1 = z'.2.val) (hyr : y.1 = z'.1) (hyv : v ≤ y.2.val) :
    ConflictDisj2 B u v z z' := by
  have hnx : ¬ BetweenBox z z' x := fun h => hsep ⟨x, hxB, h⟩
  have hny : ¬ BetweenBox z' z y := fun h => hsep ⟨y, hyB, betweenBox_comm h⟩
  have h1 : y.1.val < x.1.val := by
    have h := not_between_row_up hnx hxc hxA.symm
    have hyv' : y.1.val = z'.1.val := congrArg Fin.val hyr
    omega
  have h2 : y.2.val < x.2.val := by
    have h := not_between_col_right hny hyr hyD
    have hxc' : z.2.val = x.2.val := (congrArg Fin.val hxc).symm
    omega
  exact ⟨x, hxB, y, hyB, h1, h2, hxu, hyv,
    Or.inl ⟨hxA, (congrArg Fin.val hxc).symm, (congrArg Fin.val hyr).symm, hyD⟩⟩

/-- `z` a lower vertical flag (source above, below the cut) and `z'` a left horizontal flag:
the third disjunct. -/
lemma conflict_BC {u v : ℕ} {z z' x y : Point n} {B : Finset (Point n)}
    (hsep : ¬ ∃ b ∈ B, BetweenBox z z' b)
    (hxB : x ∈ B) (hyB : y ∈ B)
    (hxB' : x.1.val + 1 = z.1.val) (hxc : x.2 = z.2) (hxu : u ≤ x.1.val)
    (hyC : z'.2.val + 1 = y.2.val) (hyr : y.1 = z'.1) (hyv : y.2.val < v) :
    ConflictDisj3 B u v z z' := by
  have hnx : ¬ BetweenBox z z' x := fun h => hsep ⟨x, hxB, h⟩
  have hny : ¬ BetweenBox z' z y := fun h => hsep ⟨y, hyB, betweenBox_comm h⟩
  have h1 : x.1.val < y.1.val := by
    have h := not_between_row_down hnx hxc hxB'
    have hyv' : y.1.val = z'.1.val := congrArg Fin.val hyr
    omega
  have h2 : x.2.val < y.2.val := by
    have h := not_between_col_left hny hyr (by omega : y.2.val = z'.2.val + 1)
    have hxc' : z.2.val = x.2.val := (congrArg Fin.val hxc).symm
    omega
  exact ⟨x, hxB, y, hyB, h1, h2, hxu, hyv,
    Or.inl ⟨hxB', (congrArg Fin.val hxc).symm, (congrArg Fin.val hyr).symm, hyC⟩⟩

/-- `z` a lower vertical flag and `z'` a right horizontal flag: the fourth disjunct. -/
lemma conflict_BD {u v : ℕ} {z z' x y : Point n} {B : Finset (Point n)}
    (hsep : ¬ ∃ b ∈ B, BetweenBox z z' b)
    (hxB : x ∈ B) (hyB : y ∈ B)
    (hxB' : x.1.val + 1 = z.1.val) (hxc : x.2 = z.2) (hxu : u ≤ x.1.val)
    (hyD : y.2.val + 1 = z'.2.val) (hyr : y.1 = z'.1) (hyv : v ≤ y.2.val) :
    ConflictDisj4 B u v z z' := by
  have hnx : ¬ BetweenBox z z' x := fun h => hsep ⟨x, hxB, h⟩
  have hny : ¬ BetweenBox z' z y := fun h => hsep ⟨y, hyB, betweenBox_comm h⟩
  have h1 : x.1.val < y.1.val := by
    have h := not_between_row_down hnx hxc hxB'
    have hyv' : y.1.val = z'.1.val := congrArg Fin.val hyr
    omega
  have h2 : y.2.val < x.2.val := by
    have h := not_between_col_right hny hyr hyD
    have hxc' : z.2.val = x.2.val := (congrArg Fin.val hxc).symm
    omega
  exact ⟨x, hxB, y, hyB, h1, h2, hxu, hyv,
    Or.inl ⟨hxB', (congrArg Fin.val hxc).symm, (congrArg Fin.val hyr).symm, hyD⟩⟩

/-! ## The same four with `z` and `z'` exchanged -/

lemma conflictDisj1_swap {u v : ℕ} {z z' : Point n} {B : Finset (Point n)}
    (h : ConflictDisj1 B u v z' z) : ConflictDisj1 B u v z z' := by
  obtain ⟨x, hx, y, hy, h1, h2, h3, h4, hinner⟩ := h
  exact ⟨x, hx, y, hy, h1, h2, h3, h4,
    hinner.elim (fun hh => Or.inr hh) (fun hh => Or.inl hh)⟩

lemma conflictDisj2_swap {u v : ℕ} {z z' : Point n} {B : Finset (Point n)}
    (h : ConflictDisj2 B u v z' z) : ConflictDisj2 B u v z z' := by
  obtain ⟨x, hx, y, hy, h1, h2, h3, h4, hinner⟩ := h
  exact ⟨x, hx, y, hy, h1, h2, h3, h4,
    hinner.elim (fun hh => Or.inr hh) (fun hh => Or.inl hh)⟩

lemma conflictDisj3_swap {u v : ℕ} {z z' : Point n} {B : Finset (Point n)}
    (h : ConflictDisj3 B u v z' z) : ConflictDisj3 B u v z z' := by
  obtain ⟨x, hx, y, hy, h1, h2, h3, h4, hinner⟩ := h
  exact ⟨x, hx, y, hy, h1, h2, h3, h4,
    hinner.elim (fun hh => Or.inr hh) (fun hh => Or.inl hh)⟩

lemma conflictDisj4_swap {u v : ℕ} {z z' : Point n} {B : Finset (Point n)}
    (h : ConflictDisj4 B u v z' z) : ConflictDisj4 B u v z z' := by
  obtain ⟨x, hx, y, hy, h1, h2, h3, h4, hinner⟩ := h
  exact ⟨x, hx, y, hy, h1, h2, h3, h4,
    hinner.elim (fun hh => Or.inr hh) (fun hh => Or.inl hh)⟩

end Submission.Obl.FoolingSlackMore__rigid_top_dec_conflict

open Submission.Obl.FoolingSlackMore__rigid_top_dec_conflict in
theorem Submission.FoolingSlackMore.rigid_top_dec_conflict : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (u v : ℕ), 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → ∀ (S0 : Finset (Imo2025P6.Point n)), (∀ z : Imo2025P6.Point n, z ∈ S0 ↔ ((z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨ (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))) → ∀ z ∈ S0, ∀ z' ∈ S0, z ≠ z' → ¬ (∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) → ((∃ x ∈ all_black, ∃ y ∈ all_black, y.1.val < x.1.val ∧ x.2.val < y.2.val ∧ x.1.val < u ∧ y.2.val < v ∧ ((z.1.val + 1 = x.1.val ∧ z.2.val = x.2.val ∧ z'.1.val = y.1.val ∧ z'.2.val + 1 = y.2.val) ∨ (z'.1.val + 1 = x.1.val ∧ z'.2.val = x.2.val ∧ z.1.val = y.1.val ∧ z.2.val + 1 = y.2.val))) ∨ (∃ x ∈ all_black, ∃ y ∈ all_black, y.1.val < x.1.val ∧ y.2.val < x.2.val ∧ x.1.val < u ∧ v ≤ y.2.val ∧ ((z.1.val + 1 = x.1.val ∧ z.2.val = x.2.val ∧ z'.1.val = y.1.val ∧ y.2.val + 1 = z'.2.val) ∨ (z'.1.val + 1 = x.1.val ∧ z'.2.val = x.2.val ∧ z.1.val = y.1.val ∧ y.2.val + 1 = z.2.val))) ∨ (∃ x ∈ all_black, ∃ y ∈ all_black, x.1.val < y.1.val ∧ x.2.val < y.2.val ∧ u ≤ x.1.val ∧ y.2.val < v ∧ ((x.1.val + 1 = z.1.val ∧ z.2.val = x.2.val ∧ z'.1.val = y.1.val ∧ z'.2.val + 1 = y.2.val) ∨ (x.1.val + 1 = z'.1.val ∧ z'.2.val = x.2.val ∧ z.1.val = y.1.val ∧ z.2.val + 1 = y.2.val))) ∨ (∃ x ∈ all_black, ∃ y ∈ all_black, x.1.val < y.1.val ∧ y.2.val < x.2.val ∧ u ≤ x.1.val ∧ v ≤ y.2.val ∧ ((x.1.val + 1 = z.1.val ∧ z.2.val = x.2.val ∧ z'.1.val = y.1.val ∧ y.2.val + 1 = z'.2.val) ∨ (x.1.val + 1 = z'.1.val ∧ z'.2.val = x.2.val ∧ z.1.val = y.1.val ∧ y.2.val + 1 = z.2.val)))) := by
  intro n hn h2n all_black hcard hBrow hBcol u v hu1 hun hv1 hvn S0 hS0 z hz z' hz' hne hsep
  -- read the non-separation hypothesis with the library predicate
  have hsepB : ¬ ∃ b ∈ all_black, Submission.Lib.Fooling.BetweenBox z z' b := hsep
  -- unpack the star membership of the two cells
  have hzo : CutCentre u v z ∨ HasV all_black u z ∨ HasH all_black v z := by
    rcases (hS0 z).mp hz with hc | hv | hh
    · exact Or.inl hc
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hh)
  have hz'o : CutCentre u v z' ∨ HasV all_black u z' ∨ HasH all_black v z' := by
    rcases (hS0 z').mp hz' with hc | hv | hh
    · exact Or.inl hc
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hh)
  -- the centre is never a flag, and is separated from every other star cell
  have hznc : ¬ CutCentre u v z := by
    rintro ⟨h1, h2⟩
    rcases hz'o with hc | hv | hh
    · exact hne (cutCentre_eq ⟨h1, h2⟩ hc)
    · obtain ⟨x, hxF, hxcase⟩ := hv
      exact hsepB ⟨x, hxF, centre_between_v ⟨h1, h2⟩ ⟨hxF, hxcase⟩⟩
    · obtain ⟨x, hxF, hxcase⟩ := hh
      exact hsepB ⟨x, hxF, centre_between_h ⟨h1, h2⟩ ⟨hxF, hxcase⟩⟩
  have hz'nc : ¬ CutCentre u v z' := by
    rintro ⟨h1, h2⟩
    rcases hzo with hc | hv | hh
    · exact hne (cutCentre_eq hc ⟨h1, h2⟩)
    · obtain ⟨x, hxF, hxcase⟩ := hv
      exact hsepB ⟨x, hxF, Submission.Lib.Fooling.betweenBox_comm (centre_between_v ⟨h1, h2⟩ ⟨hxF, hxcase⟩)⟩
    · obtain ⟨x, hxF, hxcase⟩ := hh
      exact hsepB ⟨x, hxF, Submission.Lib.Fooling.betweenBox_comm (centre_between_h ⟨h1, h2⟩ ⟨hxF, hxcase⟩)⟩
  -- so each of them is a vertical or a horizontal flag
  have hzVH : HasV all_black u z ∨ HasH all_black v z := by
    rcases hzo with hc | h | h
    · exact absurd hc hznc
    · exact Or.inl h
    · exact Or.inr h
  have hz'VH : HasV all_black u z' ∨ HasH all_black v z' := by
    rcases hz'o with hc | h | h
    · exact absurd hc hz'nc
    · exact Or.inl h
    · exact Or.inr h
  -- but not both vertical and not both horizontal
  have hVV : ¬ (HasV all_black u z ∧ HasV all_black u z') := by
    rintro ⟨h1, h2⟩
    exact not_both_V h1 h2 hsepB hBrow hne
  have hHH : ¬ (HasH all_black v z ∧ HasH all_black v z') := by
    rintro ⟨h1, h2⟩
    exact not_both_H h1 h2 hsepB hBcol hne
  have hsplit : (HasV all_black u z ∧ HasH all_black v z') ∨
      (HasH all_black v z ∧ HasV all_black u z') := by
    rcases hzVH with hzV | hzH
    · rcases hz'VH with hz'V | hz'H
      · exact absurd ⟨hzV, hz'V⟩ hVV
      · exact Or.inl ⟨hzV, hz'H⟩
    · rcases hz'VH with hz'V | hz'H
      · exact Or.inr ⟨hzH, hz'V⟩
      · exact absurd ⟨hzH, hz'H⟩ hHH
  rcases hsplit with ⟨hzV, hz'H⟩ | ⟨hzH, hz'V⟩
  · -- `z` vertical, `z'` horizontal
    obtain ⟨x, hxB, hx2, hxcase⟩ := hzV
    obtain ⟨y, hyB, hy1, hycase⟩ := hz'H
    rcases hxcase with ⟨hxu, hxr⟩ | ⟨hxu, hxr⟩
    · rcases hycase with ⟨hyv, hyc⟩ | ⟨hyv, hyc⟩
      · exact Or.inl (conflict_AC hsepB hxB hyB hxr hx2 hxu hyc hy1 hyv)
      · exact Or.inr (Or.inl (conflict_AD hsepB hxB hyB hxr hx2 hxu hyc hy1 hyv))
    · rcases hycase with ⟨hyv, hyc⟩ | ⟨hyv, hyc⟩
      · exact Or.inr (Or.inr (Or.inl (conflict_BC hsepB hxB hyB hxr hx2 hxu hyc hy1 hyv)))
      · exact Or.inr (Or.inr (Or.inr (conflict_BD hsepB hxB hyB hxr hx2 hxu hyc hy1 hyv)))
  · -- `z` horizontal, `z'` vertical: the same lemmas with `z` and `z'` exchanged
    obtain ⟨y, hyB, hy1, hycase⟩ := hzH
    obtain ⟨x, hxB, hx2, hxcase⟩ := hz'V
    have hsep' : ¬ ∃ b ∈ all_black, Submission.Lib.Fooling.BetweenBox z' z b :=
      fun h => hsepB (by
        obtain ⟨b, hb, hbox⟩ := h
        exact ⟨b, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩)
    rcases hxcase with ⟨hxu, hxr⟩ | ⟨hxu, hxr⟩
    · rcases hycase with ⟨hyv, hyc⟩ | ⟨hyv, hyc⟩
      · exact Or.inl (conflictDisj1_swap (conflict_AC hsep' hxB hyB hxr hx2 hxu hyc hy1 hyv))
      · exact Or.inr (Or.inl (conflictDisj2_swap (conflict_AD hsep' hxB hyB hxr hx2 hxu hyc hy1 hyv)))
    · rcases hycase with ⟨hyv, hyc⟩ | ⟨hyv, hyc⟩
      · exact Or.inr (Or.inr (Or.inl
          (conflictDisj3_swap (conflict_BC hsep' hxB hyB hxr hx2 hxu hyc hy1 hyv))))
      · exact Or.inr (Or.inr (Or.inr
          (conflictDisj4_swap (conflict_BD hsep' hxB hyB hxr hx2 hxu hyc hy1 hyv))))
