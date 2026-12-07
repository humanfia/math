import Submission.Obl.FoolingSlackMany__disjoint.Basic
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

/-!
# o092 `FoolingSlackMany.disjoint` — conflict structure and the cover

This file contains the new mathematical content: the quadrant order `Prec` on black cells, the
fact that two chain cells never satisfy it, the extraction of sources from the accepted conflict
classification (o197), the explicit vertex cover `C` of x0434, its cardinality bound
`|C| <= n - L - D`, the coin-cell isolation, and the final assembly.

Terminology.  `(u,v)` is the admissible cut.  A vertical flag of a black cell `x` is the cell one
row away from `x` on the side of `x` away from the cut row `u`; a horizontal flag one column away
from the cut column `v`.  The star `S0` is the centre `(u-1,v-1)` plus all flags.  For black cells
`x,y` in one quadrant of the cut, write `Prec x y` when `y` is "further from the corner" in the
quadrant's dominance order; this is exactly the relation a conflicting V-flag/H-flag pair of
sources satisfies.
-/

namespace Submission.Obl.FoolingSlackMany__disjoint

open Imo2025P6
open Submission.Lib.Fooling (BetweenBox Separated betweenBox_comm)
open Submission.Obl.FoolingSlackMore__rigid_top_dec_cut (CutSetup)
open Submission.Obl.FoolingSlackMore__rigid_top_dec_conflict

variable {n : ℕ}

/-! ## The quadrant order -/

/-- `Prec u v x y`: `x` and `y` lie in the same quadrant of the cut `(u,v)` and `y` is above
`x` in the quadrant's dominance order (the order in which `V(x)` and `H(y)` conflict). -/
def Prec (u v : ℕ) (x y : Point n) : Prop :=
  (x.1.val < u ∧ x.2.val < v ∧ y.1.val < u ∧ y.2.val < v ∧
      y.1.val < x.1.val ∧ x.2.val < y.2.val) ∨
  (x.1.val < u ∧ v ≤ x.2.val ∧ y.1.val < u ∧ v ≤ y.2.val ∧
      y.1.val < x.1.val ∧ y.2.val < x.2.val) ∨
  (u ≤ x.1.val ∧ x.2.val < v ∧ u ≤ y.1.val ∧ y.2.val < v ∧
      x.1.val < y.1.val ∧ x.2.val < y.2.val) ∨
  (u ≤ x.1.val ∧ v ≤ x.2.val ∧ u ≤ y.1.val ∧ v ≤ y.2.val ∧
      x.1.val < y.1.val ∧ y.2.val < x.2.val)

/-- `Prec` is transitive (each quadrant's dominance order is transitive). -/
lemma prec_trans {u v : ℕ} {x y z : Point n} (h1 : Prec u v x y) (h2 : Prec u v y z) :
    Prec u v x z := by
  rcases h1 with ⟨a1, b1, c1, d1, e1, f1⟩ | ⟨a1, b1, c1, d1, e1, f1⟩ |
    ⟨a1, b1, c1, d1, e1, f1⟩ | ⟨a1, b1, c1, d1, e1, f1⟩ <;>
  rcases h2 with ⟨a2, b2, c2, d2, e2, f2⟩ | ⟨a2, b2, c2, d2, e2, f2⟩ |
    ⟨a2, b2, c2, d2, e2, f2⟩ | ⟨a2, b2, c2, d2, e2, f2⟩
  all_goals
    simp only [Prec]
    first
      | exact Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      | exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
      | exact Or.inr (Or.inr (Or.inl
          ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩))
      | exact Or.inr (Or.inr (Or.inr
          ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩))

/-- The four disjuncts of `Prec` give the quadrant pair. -/
lemma prec_quad {u v : ℕ} {x y : Point n} (h : Prec u v x y) :
    (x.1.val < u ∧ x.2.val < v ∧ y.1.val < u ∧ y.2.val < v) ∨
    (x.1.val < u ∧ v ≤ x.2.val ∧ y.1.val < u ∧ v ≤ y.2.val) ∨
    (u ≤ x.1.val ∧ x.2.val < v ∧ u ≤ y.1.val ∧ y.2.val < v) ∨
    (u ≤ x.1.val ∧ v ≤ x.2.val ∧ u ≤ y.1.val ∧ v ≤ y.2.val) := by
  rcases h with h | h | h | h
  · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩))

/-! ## Chain cells and the quadrant order -/

/-- An increasing-chain cell is either strictly above-left (`NW`) or strictly below-right
(`SE`) of the cut. -/
lemma I_quad (c : CutSetup n) {x : Point n} (hx : x ∈ Iset c) :
    (x.1.val < c.u ∧ x.2.val < c.v) ∨ (c.u ≤ x.1.val ∧ c.v ≤ x.2.val) := by
  simp only [Iset, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨i, rfl⟩ := hx
  have hiff : ((c.row i, c.col i) : Point n).1.val < c.u ↔
      ((c.row i, c.col i) : Point n).2.val < c.v := by
    simpa using (show (c.row i).val < c.u ↔ (c.col i).val < c.v by
      rw [c.row_lt_u_iff_dneg i, c.col_lt_v_iff_dneg i])
  by_cases h : ((c.row i, c.col i) : Point n).1.val < c.u
  · exact Or.inl ⟨h, hiff.mp h⟩
  · refine Or.inr ⟨by omega, ?_⟩
    by_contra hc
    exact h (hiff.mpr (by omega))

/-- A decreasing-chain cell is either strictly above-right (`NE`) or strictly below-left
(`SW`) of the cut. -/
lemma J_quad (c : CutSetup n) {x : Point n} (hx : x ∈ Jset c) :
    (x.1.val < c.u ∧ c.v ≤ x.2.val) ∨ (c.u ≤ x.1.val ∧ x.2.val < c.v) := by
  simp only [Jset, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨j, rfl⟩ := hx
  have hiff : ((c.row2 j, c.col2 j) : Point n).1.val < c.u ↔
      c.v ≤ ((c.row2 j, c.col2 j) : Point n).2.val := by
    simpa using (show (c.row2 j).val < c.u ↔ c.v ≤ (c.col2 j).val by
      rw [c.row2_lt_u_iff_epos j, c.v_le_col2_iff_epos j])
  by_cases h : ((c.row2 j, c.col2 j) : Point n).1.val < c.u
  · exact Or.inl ⟨h, hiff.mp h⟩
  · refine Or.inr ⟨by omega, ?_⟩
    by_contra hc
    exact h (hiff.mpr (by omega))

/-- Monotonicity of the increasing chain, at the level of values. -/
lemma I_row_lt_col_lt (c : CutSetup n) {i j : Fin c.L}
    (h : (c.row i).val < (c.row j).val) : (c.col i).val < (c.col j).val := by
  have hfin : c.row i < c.row j := h
  have hij : i < j := by
    by_contra hcon
    have hle : j ≤ i := le_of_not_gt hcon
    have hle' : (c.row j).val ≤ (c.row i).val := c.row_mono hle
    omega
  exact c.hIcol i j hij

/-- Antitonicity of the decreasing chain, at the level of values. -/
lemma J_row_lt_col_gt (c : CutSetup n) {i j : Fin c.D}
    (h : (c.row2 i).val < (c.row2 j).val) : (c.col2 j).val < (c.col2 i).val := by
  have hfin : c.row2 i < c.row2 j := h
  have hij : i < j := by
    by_contra hcon
    have hle : j ≤ i := le_of_not_gt hcon
    have hle' : (c.row2 j).val ≤ (c.row2 i).val := c.row2_mono hle
    omega
  exact c.hJcol i j hij

/-- Two increasing-chain cells never satisfy the conflict order. -/
lemma I_not_prec_I (c : CutSetup n) {x y : Point n} (hx : x ∈ Iset c) (hy : y ∈ Iset c) :
    ¬ Prec c.u c.v x y := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin c.L, (c.row i, c.col i) = x := by
    simpa [Iset] using hx
  obtain ⟨j, rfl⟩ : ∃ j : Fin c.L, (c.row j, c.col j) = y := by
    simpa [Iset] using hy
  intro hp
  rcases hp with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ |
    ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · -- `NW`: `y` above `x`, `x` left of `y`, against monotonicity
    have hcol : ((c.row j, c.col j) : Point n).2.val <
        ((c.row i, c.col i) : Point n).2.val := I_row_lt_col_lt c h5
    omega
  · -- `NE`: `x` cannot be `NE`
    obtain hxq | hxq := I_quad c (show (c.row i, c.col i) ∈ Iset c from Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · omega
    · omega
  · -- `SW`: `x` cannot be `SW`
    obtain hxq | hxq := I_quad c (show (c.row i, c.col i) ∈ Iset c from Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · omega
    · omega
  · -- `SE`: `x` below-left of `y`, against monotonicity
    have hcol : ((c.row i, c.col i) : Point n).2.val <
        ((c.row j, c.col j) : Point n).2.val := I_row_lt_col_lt c h5
    omega

/-- Two decreasing-chain cells never satisfy the conflict order. -/
lemma J_not_prec_J (c : CutSetup n) {x y : Point n} (hx : x ∈ Jset c) (hy : y ∈ Jset c) :
    ¬ Prec c.u c.v x y := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin c.D, (c.row2 i, c.col2 i) = x := by
    simpa [Jset] using hx
  obtain ⟨j, rfl⟩ : ∃ j : Fin c.D, (c.row2 j, c.col2 j) = y := by
    simpa [Jset] using hy
  intro hp
  rcases hp with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ |
    ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · -- `NW`: `x` cannot be `NW`
    obtain hxq | hxq := J_quad c (show (c.row2 i, c.col2 i) ∈ Jset c from Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · omega
    · omega
  · -- `NE`: `y` above `x`, `y` left of `x`, against antitonicity
    have hcol : ((c.row2 i, c.col2 i) : Point n).2.val <
        ((c.row2 j, c.col2 j) : Point n).2.val := J_row_lt_col_gt c h5
    omega
  · -- `SW`: `x` above `y`, `x` left of `y`, against antitonicity
    have hcol : ((c.row2 j, c.col2 j) : Point n).2.val <
        ((c.row2 i, c.col2 i) : Point n).2.val := J_row_lt_col_gt c h5
    omega
  · -- `SE`: `y` cannot be `SE`
    obtain hyq | hyq := J_quad c (show (c.row2 j, c.col2 j) ∈ Jset c from Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    · omega
    · omega

/-- An increasing-chain cell and a decreasing-chain cell never satisfy the conflict order. -/
lemma I_not_prec_J (c : CutSetup n) {x y : Point n} (hx : x ∈ Iset c) (hy : y ∈ Jset c) :
    ¬ Prec c.u c.v x y := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin c.L, (c.row i, c.col i) = x := by
    simpa [Iset] using hx
  obtain ⟨j, rfl⟩ : ∃ j : Fin c.D, (c.row2 j, c.col2 j) = y := by
    simpa [Jset] using hy
  intro hp
  obtain hxq | hxq := I_quad c (show (c.row i, c.col i) ∈ Iset c from Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) <;>
  obtain hyq | hyq := J_quad c (show (c.row2 j, c.col2 j) ∈ Jset c from Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) <;>
  (rcases hp with ⟨a1, b1, c1, d1, e1, f1⟩ | ⟨a1, b1, c1, d1, e1, f1⟩ |
    ⟨a1, b1, c1, d1, e1, f1⟩ | ⟨a1, b1, c1, d1, e1, f1⟩) <;> omega

/-- A decreasing-chain cell and an increasing-chain cell never satisfy the conflict order. -/
lemma J_not_prec_I (c : CutSetup n) {x y : Point n} (hx : x ∈ Jset c) (hy : y ∈ Iset c) :
    ¬ Prec c.u c.v x y := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin c.D, (c.row2 i, c.col2 i) = x := by
    simpa [Jset] using hx
  obtain ⟨j, rfl⟩ : ∃ j : Fin c.L, (c.row j, c.col j) = y := by
    simpa [Iset] using hy
  intro hp
  obtain hxq | hxq := J_quad c (show (c.row2 i, c.col2 i) ∈ Jset c from Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) <;>
  obtain hyq | hyq := I_quad c (show (c.row j, c.col j) ∈ Iset c from Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) <;>
  (rcases hp with ⟨a1, b1, c1, d1, e1, f1⟩ | ⟨a1, b1, c1, d1, e1, f1⟩ |
    ⟨a1, b1, c1, d1, e1, f1⟩ | ⟨a1, b1, c1, d1, e1, f1⟩) <;> omega

/-- **No two chain cells satisfy the conflict order.** -/
lemma no_chain_prec (c : CutSetup n) {x y : Point n} (hx : x ∈ chainSet c)
    (hy : y ∈ chainSet c) : ¬ Prec c.u c.v x y := by
  rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
  · exact I_not_prec_I c hx hy
  · exact I_not_prec_J c hx hy
  · exact J_not_prec_I c hx hy
  · exact J_not_prec_J c hx hy

/-! ## Extracting the sources from the conflict classification -/

lemma prec_of_d1 {u v : ℕ} {x y : Point n}
    (h : y.1.val < x.1.val ∧ x.2.val < y.2.val ∧ x.1.val < u ∧ y.2.val < v) :
    Prec u v x y :=
  Or.inl ⟨h.2.2.1, by omega, by omega, h.2.2.2, h.1, h.2.1⟩

lemma prec_of_d2 {u v : ℕ} {x y : Point n}
    (h : y.1.val < x.1.val ∧ y.2.val < x.2.val ∧ x.1.val < u ∧ v ≤ y.2.val) :
    Prec u v x y :=
  Or.inr (Or.inl ⟨h.2.2.1, by omega, by omega, h.2.2.2, h.1, h.2.1⟩)

lemma prec_of_d3 {u v : ℕ} {x y : Point n}
    (h : x.1.val < y.1.val ∧ x.2.val < y.2.val ∧ u ≤ x.1.val ∧ y.2.val < v) :
    Prec u v x y :=
  Or.inr (Or.inr (Or.inl ⟨h.2.2.1, by omega, by omega, h.2.2.2, h.1, h.2.1⟩))

lemma prec_of_d4 {u v : ℕ} {x y : Point n}
    (h : x.1.val < y.1.val ∧ y.2.val < x.2.val ∧ u ≤ x.1.val ∧ v ≤ y.2.val) :
    Prec u v x y :=
  Or.inr (Or.inr (Or.inr ⟨h.2.2.1, by omega, by omega, h.2.2.2, h.1, h.2.1⟩))

/-- **The conflict sources.**  From the four disjuncts of the accepted conflict classification
we get either a V-flag of `z` and an H-flag of `z'` whose sources satisfy `Prec`, or the same
with `z` and `z'` exchanged. -/
lemma conflict_sources {u v : ℕ} {B : Finset (Point n)} {z z' : Point n}
    (h : ConflictDisj1 B u v z z' ∨ ConflictDisj2 B u v z z' ∨
      ConflictDisj3 B u v z z' ∨ ConflictDisj4 B u v z z') :
    (∃ x ∈ B, ∃ y ∈ B, VFlag B u z x ∧ HFlag B v z' y ∧ Prec u v x y) ∨
    (∃ x ∈ B, ∃ y ∈ B, VFlag B u z' x ∧ HFlag B v z y ∧ Prec u v x y) := by
  rcases h with h | h | h | h
  · obtain ⟨x, hx, y, hy, h1, h2, h3, h4, hin⟩ := h
    have hp : Prec u v x y := prec_of_d1 ⟨h1, h2, h3, h4⟩
    rcases hin with ⟨hV, hH⟩ | ⟨hV, hH⟩
    · exact Or.inl ⟨x, hx, y, hy,
        ⟨hx, Fin.ext (by omega), Or.inl ⟨by omega, by omega⟩⟩,
        ⟨hy, Fin.ext (by omega), Or.inl ⟨by omega, by omega⟩⟩, hp⟩
    · exact Or.inr ⟨x, hx, y, hy,
        ⟨hx, Fin.ext (by omega), Or.inl ⟨by omega, by omega⟩⟩,
        ⟨hy, Fin.ext (by omega), Or.inl ⟨by omega, by omega⟩⟩, hp⟩
  · obtain ⟨x, hx, y, hy, h1, h2, h3, h4, hin⟩ := h
    have hp : Prec u v x y := prec_of_d2 ⟨h1, h2, h3, h4⟩
    rcases hin with ⟨hV, hH⟩ | ⟨hV, hH⟩
    · exact Or.inl ⟨x, hx, y, hy,
        ⟨hx, Fin.ext (by omega), Or.inl ⟨by omega, by omega⟩⟩,
        ⟨hy, Fin.ext (by omega), Or.inr ⟨by omega, by omega⟩⟩, hp⟩
    · exact Or.inr ⟨x, hx, y, hy,
        ⟨hx, Fin.ext (by omega), Or.inl ⟨by omega, by omega⟩⟩,
        ⟨hy, Fin.ext (by omega), Or.inr ⟨by omega, by omega⟩⟩, hp⟩
  · obtain ⟨x, hx, y, hy, h1, h2, h3, h4, hin⟩ := h
    have hp : Prec u v x y := prec_of_d3 ⟨h1, h2, h3, h4⟩
    rcases hin with ⟨hV, hH⟩ | ⟨hV, hH⟩
    · exact Or.inl ⟨x, hx, y, hy,
        ⟨hx, Fin.ext (by omega), Or.inr ⟨by omega, by omega⟩⟩,
        ⟨hy, Fin.ext (by omega), Or.inl ⟨by omega, by omega⟩⟩, hp⟩
    · exact Or.inr ⟨x, hx, y, hy,
        ⟨hx, Fin.ext (by omega), Or.inr ⟨by omega, by omega⟩⟩,
        ⟨hy, Fin.ext (by omega), Or.inl ⟨by omega, by omega⟩⟩, hp⟩
  · obtain ⟨x, hx, y, hy, h1, h2, h3, h4, hin⟩ := h
    have hp : Prec u v x y := prec_of_d4 ⟨h1, h2, h3, h4⟩
    rcases hin with ⟨hV, hH⟩ | ⟨hV, hH⟩
    · exact Or.inl ⟨x, hx, y, hy,
        ⟨hx, Fin.ext (by omega), Or.inr ⟨by omega, by omega⟩⟩,
        ⟨hy, Fin.ext (by omega), Or.inr ⟨by omega, by omega⟩⟩, hp⟩
    · exact Or.inr ⟨x, hx, y, hy,
        ⟨hx, Fin.ext (by omega), Or.inr ⟨by omega, by omega⟩⟩,
        ⟨hy, Fin.ext (by omega), Or.inr ⟨by omega, by omega⟩⟩, hp⟩

end Submission.Obl.FoolingSlackMany__disjoint
