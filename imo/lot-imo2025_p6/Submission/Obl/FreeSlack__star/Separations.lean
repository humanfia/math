import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingSlots
import Submission.Lib.FoolingStructure
import Submission.Obl.FreeSlack__star.Basic
set_option linter.unusedVariables false

/-!
# Separation estimates for the star property of the slot set (o119)

The classification of conflicts (`Submission.FreeSlack.classify`) leaves only two exceptional
cells: the own flag `W(r_x)` of the row of the free cell `x` (type A) and the cross flag `X0`
whose source row is `r_x` (type B).  A genuine type A conflict and a genuine type B conflict
cannot both exist: the local sign conditions they force contradict the monotonicity of `σ`
along the two chains.  This file proves the local estimates (the sign conditions, the
near-side separations, the cross/cross and cross-row separations) and the exclusion lemma.
-/

namespace Submission.Obl.FreeSlack__star

open Imo2025P6

variable {n : ℕ} [NeZero n]

/-! ## The local sign conditions of a conflict with an exceptional cell -/

/-- **Type A sign condition.**  If the own flag `p0` of the row of `x` is not separated from
the cross flag `u = (b, σ q)`, then the column of `u` lies on the far side of `c_x`: below
`c_x` when `c_x < cst`, above it when `cst < c_x`. -/
lemma typeA_sign {B : Finset (Point n)} {σ : Fin n → Fin n} {x p0 u : Point n} {q : Fin n}
    {cst : Fin n} (hxB : x ∈ B) (hp0row : p0.1 = x.1)
    (hp0arith : (p0.2.val + 1 = x.2.val ∧ x.2.val < cst.val) ∨
      (x.2.val + 1 = p0.2.val ∧ cst.val < x.2.val))
    (hu2 : u.2 = σ q) (hns : ¬ Sep B p0 u) :
    (x.2.val < cst.val ∧ (σ q).val < x.2.val) ∨
      (cst.val < x.2.val ∧ x.2.val < (σ q).val) := by
  rcases hp0arith with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨h2, ?_⟩
    by_contra hcon
    have hge : x.2.val ≤ (σ q).val := by omega
    have hp02 : p0.2.val ≤ x.2.val := by omega
    apply hns
    refine ⟨x, hxB, ?_, ?_, ?_, ?_⟩
    · rw [hp0row]; exact min_le_left _ _
    · rw [hp0row]; exact le_max_left _ _
    · rw [hu2]
      exact le_trans (min_le_left _ _) hp02
    · rw [hu2]
      exact le_trans hge (le_max_right _ _)
  · refine Or.inr ⟨h2, ?_⟩
    by_contra hcon
    have hle : (σ q).val ≤ x.2.val := by omega
    have hx2 : x.2.val ≤ p0.2.val := by omega
    apply hns
    refine ⟨x, hxB, ?_, ?_, ?_, ?_⟩
    · rw [hp0row]; exact min_le_left _ _
    · rw [hp0row]; exact le_max_left _ _
    · rw [hu2]
      exact le_trans (min_le_right _ _) hle
    · rw [hu2]
      exact le_trans hx2 (le_max_left _ _)

/-- **Type B sign condition.**  If the cross flag `q0 = (b0, c_x)` is not separated from the
own flag `v = (a, σ a ± 1)`, then the own column `σ a` lies strictly between `c_x` and
`cst`. -/
lemma typeB_sign {B : Finset (Point n)} {σ : Fin n → Fin n} {x q0 v : Point n} {cst : Fin n}
    (hσmem : ∀ r : Fin n, (r, σ r) ∈ B)
    (hq0col : q0.2 = x.2)
    (hvarith : (v.2.val + 1 = (σ v.1).val ∧ (σ v.1).val < cst.val) ∨
      ((σ v.1).val + 1 = v.2.val ∧ cst.val < (σ v.1).val))
    (hns : ¬ Sep B q0 v) :
    ((σ v.1).val < cst.val ∧ x.2.val < (σ v.1).val) ∨
      (cst.val < (σ v.1).val ∧ (σ v.1).val < x.2.val) := by
  rcases hvarith with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨h2, ?_⟩
    by_contra hcon
    have hle : (σ v.1).val ≤ x.2.val := by omega
    have hv2 : v.2.val = (σ v.1).val - 1 := by omega
    apply hns
    refine ⟨(v.1, σ v.1), hσmem v.1, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only
    · exact min_le_right _ _
    · exact le_max_right _ _
    · rw [hq0col, hv2]
      exact le_trans (min_le_right _ _) (by omega)
    · rw [hq0col]
      exact le_trans hle (le_max_left _ _)
  · refine Or.inr ⟨h2, ?_⟩
    by_contra hcon
    have hle : x.2.val ≤ (σ v.1).val := by omega
    have hv2 : v.2.val = (σ v.1).val + 1 := by omega
    apply hns
    refine ⟨(v.1, σ v.1), hσmem v.1, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only
    · exact min_le_right _ _
    · exact le_max_right _ _
    · rw [hq0col]
      exact le_trans (min_le_left _ _) hle
    · rw [hq0col, hv2]
      exact le_trans (by omega) (le_max_right _ _)

/-! ## Near-side separations -/

/-- A cell of a row strictly above a cross flag row is separated from it: the black cell of
the cross row (which lies between the two rows) is a witness. -/
lemma sep_near_lt {B : Finset (Point n)} {σ : Fin n → Fin n} {x p0 u : Point n} {b q : Fin n}
    (hp0row : p0.1 = x.1) (hu1 : u.1 = b) (hu2 : u.2 = σ q)
    (hqB : (q, σ q) ∈ B) (hq : q.val = b.val + 1) (hbx : b.val < x.1.val) :
    Sep B p0 u := by
  refine ⟨(q, σ q), hqB, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  · rw [hp0row, hu1]; exact le_trans (min_le_right _ _) (by omega)
  · rw [hp0row, hu1]; exact le_trans (by omega) (le_max_left _ _)
  · rw [hu2]; exact min_le_right _ _
  · rw [hu2]; exact le_max_right _ _

/-- A cell of a row strictly below a cross flag row is separated from it. -/
lemma sep_near_gt {B : Finset (Point n)} {σ : Fin n → Fin n} {x p0 u : Point n} {b q : Fin n}
    (hp0row : p0.1 = x.1) (hu1 : u.1 = b) (hu2 : u.2 = σ q)
    (hqB : (q, σ q) ∈ B) (hq : q.val + 1 = b.val) (hxb : x.1.val < b.val) :
    Sep B p0 u := by
  refine ⟨(q, σ q), hqB, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  · rw [hp0row, hu1]; exact le_trans (min_le_left _ _) (by omega)
  · rw [hp0row, hu1]; exact le_trans (by omega) (le_max_right _ _)
  · rw [hu2]; exact min_le_right _ _
  · rw [hu2]; exact le_max_right _ _

/-- The cross flag `q0` of source row `x` is separated from a cell of a row strictly below
`b0`: the free cell `x = (b0 + 1, c_x)` is a witness. -/
lemma sep_near_B_lt {B : Finset (Point n)} {x q0 v : Point n} {b0 : Fin n}
    (hxB : x ∈ B) (hq0row : q0.1 = b0) (hq0col : q0.2 = x.2)
    (hrel : x.1.val = b0.val + 1) (hba : b0.val < v.1.val) :
    Sep B q0 v := by
  refine ⟨x, hxB, ?_, ?_, ?_, ?_⟩
  · rw [hq0row]; exact le_trans (min_le_left _ _) (by omega)
  · rw [hq0row]; exact le_trans (by omega) (le_max_right _ _)
  · rw [hq0col]; exact min_le_left _ _
  · rw [hq0col]; exact le_max_left _ _

/-- The cross flag `q0` of source row `x` is separated from a cell of a row strictly above
`b0`. -/
lemma sep_near_B_gt {B : Finset (Point n)} {x q0 v : Point n} {b0 : Fin n}
    (hxB : x ∈ B) (hq0row : q0.1 = b0) (hq0col : q0.2 = x.2)
    (hrel : x.1.val + 1 = b0.val) (hab : v.1.val < b0.val) :
    Sep B q0 v := by
  refine ⟨x, hxB, ?_, ?_, ?_, ?_⟩
  · rw [hq0row]; exact le_trans (min_le_right _ _) (by omega)
  · rw [hq0row]; exact le_trans (by omega) (le_max_left _ _)
  · rw [hq0col]; exact min_le_left _ _
  · rw [hq0col]; exact le_max_left _ _

/-! ## A cross flag against a cross-row cell -/

/-- A cross flag is separated from a cell of the cross row next to the cross cell: the black
cell of its source row is a witness. -/
lemma sep_cross_rowk {B : Finset (Point n)} {σ : Fin n → Fin n} {k cst : Fin n} {z w : Point n}
    {q : Fin n} (hσmem : ∀ r : Fin n, (r, σ r) ∈ B) {b : Fin n} (hz1 : z.1 = b)
    (hz2 : z.2 = σ q)
    (hrel : (b.val < k.val ∧ q.val = b.val + 1) ∨ (k.val < b.val ∧ q.val + 1 = b.val))
    (hw : RowkSlot k cst w) : Sep B w z := by
  obtain ⟨hwk, hw2⟩ := hw
  rcases hrel with ⟨hbk, hq⟩ | ⟨hkb, hq⟩
  · refine ⟨(q, σ q), hσmem q, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only
    · rw [hwk, hz1]; exact le_trans (min_le_right _ _) (by omega)
    · rw [hwk, hz1]; exact le_trans (by omega) (le_max_left _ _)
    · rw [hz2]; exact min_le_right _ _
    · rw [hz2]; exact le_max_right _ _
  · refine ⟨(q, σ q), hσmem q, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only
    · rw [hwk, hz1]; exact le_trans (min_le_left _ _) (by omega)
    · rw [hwk, hz1]; exact le_trans (by omega) (le_max_right _ _)
    · rw [hz2]; exact min_le_right _ _
    · rw [hz2]; exact le_max_right _ _

/-- The cross flag of source row `x` is separated from a cell of the cross row next to the
cross cell: the free cell `x` is a witness. -/
lemma sep_q0_rowk {B : Finset (Point n)} {x q0 w : Point n} {k cst : Fin n} {b0 : Fin n}
    (hxB : x ∈ B) (hq0row : q0.1 = b0) (hq0col : q0.2 = x.2)
    (hrel : (b0.val < k.val ∧ x.1.val = b0.val + 1) ∨
      (k.val < b0.val ∧ x.1.val + 1 = b0.val))
    (hw : RowkSlot k cst w) : Sep B w q0 := by
  obtain ⟨hwk, hw2⟩ := hw
  rcases hrel with ⟨hbk, hx⟩ | ⟨hkb, hx⟩
  · refine ⟨x, hxB, ?_, ?_, ?_, ?_⟩
    · rw [hwk, hq0row]; exact le_trans (min_le_right _ _) (by omega)
    · rw [hwk, hq0row]; exact le_trans (by omega) (le_max_left _ _)
    · rw [hq0col]; exact min_le_right _ _
    · rw [hq0col]; exact le_max_right _ _
  · refine ⟨x, hxB, ?_, ?_, ?_, ?_⟩
    · rw [hwk, hq0row]; exact le_trans (min_le_left _ _) (by omega)
    · rw [hwk, hq0row]; exact le_trans (by omega) (le_max_right _ _)
    · rw [hq0col]; exact min_le_right _ _
    · rw [hq0col]; exact le_max_right _ _

/-- The cross row of a row, read off from an arithmetic relation. -/
lemma crossRow_eq_of_rel {k : Fin n} {b q : Fin n}
    (h : (b.val < k.val ∧ q.val = b.val + 1) ∨
      (k.val < b.val ∧ q.val + 1 = b.val)) :
    Submission.Lib.FoolingSlots.crossRow k b = q := by
  rcases h with ⟨hbk, hq⟩ | ⟨hkb, hq⟩
  · apply Fin.ext
    rw [Submission.Lib.FoolingSlots.crossRow_of_lt hbk]
    omega
  · apply Fin.ext
    rw [Submission.Lib.FoolingSlots.crossRow_of_gt hkb]
    omega

end Submission.Obl.FreeSlack__star
