import Submission.Obl.FreeSlack__classify.Core
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# A coincidence kills every conflict

If some cell is both a cross flag and an own flag of the cross cell `(k, cst)`, then every
two distinct slot cells are separated.

The coincidence forces two consecutive rows to have consecutive black columns.  One shows
that the coincident row is the row of `x`, or its neighbour towards the cross row.  In the
neighbour case the own flag of the row of `x` cannot conflict with any cross flag (a chain
monotonicity contradiction), and every cross flag whose source row is the row of `x` is an
own flag itself (so it is an own/own pair); in the row-of-`x` case the special pair is either
a cross/cross pair or is separated by the black cell `x` itself.
-/

namespace Submission.Obl.FreeSlack__classify

open Imo2025P6

open Submission.Lib.Fooling (BetweenBox)
open Submission.Lib.FoolingSlots (crossRow crossFlag crossFlags)
open Submission.Lib.TightStructure (chainRows)

variable {n : ℕ} [NeZero n]
variable {B : Finset (Point n)} {σ : Fin n → Fin n}
variable {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
variable {x : Point n} {k cst : Fin n}

namespace Ctx

theorem sigma_x (C : Ctx B σ L D row col row2 col2 x k cst) : σ x.1 = x.2 :=
  (C.hgraph x.1 x.2 C.hxB).symm

/-- Two own flags of the same row are the same cell. -/
theorem own_cell_unique (C : Ctx B σ L D row col row2 col2 x k cst) {z w : Point n}
    (hz : OwnFlagF k cst B z) (hw : OwnFlagF k cst B w) (h : z.1 = w.1) : z = w := by
  obtain ⟨-, c, hcB, hcs⟩ := hz
  obtain ⟨-, c', hc'B, hc's⟩ := hw
  have hz' : (z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cst.val) ∨
      ((σ z.1).val + 1 = z.2.val ∧ cst.val < (σ z.1).val) := by
    rw [← C.hgraph z.1 c hcB]; exact hcs
  have hw' : (w.2.val + 1 = (σ w.1).val ∧ (σ w.1).val < cst.val) ∨
      ((σ w.1).val + 1 = w.2.val ∧ cst.val < (σ w.1).val) := by
    rw [← C.hgraph w.1 c' hc'B]; exact hc's
  rw [← h] at hw'
  exact Prod.ext h (C.own_col_unique hz' hw')

/-- Two cross flags of the same row are the same cell. -/
theorem cross_cell_unique (C : Ctx B σ L D row col row2 col2 x k cst) {z w : Point n}
    (hz : CrossFlagF k B z) (hw : CrossFlagF k B w) (h : z.1 = w.1) : z = w := by
  obtain ⟨-, q, hq, hqB⟩ := hz
  obtain ⟨-, q', hq', hq'B⟩ := hw
  have hz' : crossFlag σ k z.1 = z := C.crossFlag_eq_of hq hqB
  have hw' : crossFlag σ k w.1 = w := C.crossFlag_eq_of hq' hq'B
  rw [← hz', ← hw', h]

/-- **The coincident row is the row of `x` or its neighbour towards the cross row.** -/
theorem coincide_row (C : Ctx B σ L D row col row2 col2 x k cst) {w : Point n}
    (hcw : CrossFlagF k B w) (how : OwnFlagF k cst B w) (hwx : w.1 ≠ x.1) :
    (w.1.val < k.val ∧ w.1.val + 1 = x.1.val) ∨
      (k.val < w.1.val ∧ w.1.val = x.1.val + 1) := by
  obtain ⟨hwk, q, hq, hqB⟩ := hcw
  obtain ⟨-, c, hcB, hcs⟩ := how
  have hqe : w.2 = σ q := C.hgraph q w.2 hqB
  have hce : c = σ w.1 := C.hgraph w.1 c hcB
  have hwIJ : w.1 ∈ chainRows row ∨ w.1 ∈ chainRows row2 := C.row_cover w.1 hwx
  -- the side of the own column
  have hside : (σ w.1).val < cst.val ∨ cst.val < (σ w.1).val := by
    rcases hcs with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inl (by rw [← hce]; exact a2)
    · exact Or.inr (by rw [← hce]; exact a2)
  have hw2lo : (σ w.1).val < cst.val → w.2.val + 1 = (σ w.1).val := by
    intro hs
    rcases hcs with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [← hce]; exact a1
    · omega
  have hw2hi : cst.val < (σ w.1).val → (σ w.1).val + 1 = w.2.val := by
    intro hs
    rcases hcs with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · omega
    · rw [← hce]; exact a1
  by_cases hwlt : w.1.val < k.val
  · have hqv : q.val = w.1.val + 1 := by
      rcases hq with ⟨a, b⟩ | ⟨a, b⟩
      · exact b
      · omega
    by_cases hqx : q = x.1
    · exact Or.inl ⟨hwlt, by rw [← hqx]; omega⟩
    · exfalso
      have hq_le : q.val ≤ k.val := by omega
      have hq_ne_k : q ≠ k := by
        intro h
        have h2 : w.2 = cst := by rw [hqe, h]; exact C.sigma_k
        rcases hside with hs | hs
        · have := hw2lo hs; omega
        · have := hw2hi hs; omega
      have hq_lt : q.val < k.val := by omega
      have hqIJ : q ∈ chainRows row ∨ q ∈ chainRows row2 := C.row_cover q hqx
      rcases hside with hs | hs
      · have hs' := hw2lo hs
        have hsq : (σ q).val < (σ w.1).val := by rw [← hqe]; omega
        rcases hwIJ with hA | hB
        · rcases hqIJ with hqA | hqB'
          · have := C.mono_I hA hqA (by omega : w.1 < q); omega
          · have := C.side_J_lt hqB' hq_lt; omega
        · have := C.side_J_lt hB hwlt; omega
      · have hs' := hw2hi hs
        have hsq : (σ w.1).val < (σ q).val := by rw [← hqe]; omega
        rcases hwIJ with hA | hB
        · have := C.side_I_lt hA hwlt; omega
        · rcases hqIJ with hqA | hqB'
          · have := C.side_I_lt hqA hq_lt; omega
          · have := C.mono_J hB hqB' (by omega : w.1 < q); omega
  · have hwgt : k.val < w.1.val := by
      rcases lt_trichotomy w.1.val k.val with h | h | h
      · omega
      · exact absurd (Fin.ext h) hwk
      · exact h
    have hqv : q.val + 1 = w.1.val := by
      rcases hq with ⟨a, b⟩ | ⟨a, b⟩
      · omega
      · exact b
    by_cases hqx : q = x.1
    · exact Or.inr ⟨hwgt, by rw [← hqx]; omega⟩
    · exfalso
      have hk_le : k.val ≤ q.val := by omega
      have hq_ne_k : q ≠ k := by
        intro h
        have h2 : w.2 = cst := by rw [hqe, h]; exact C.sigma_k
        rcases hside with hs | hs
        · have := hw2lo hs; omega
        · have := hw2hi hs; omega
      have hq_gt : k.val < q.val := by omega
      have hqIJ : q ∈ chainRows row ∨ q ∈ chainRows row2 := C.row_cover q hqx
      rcases hside with hs | hs
      · have hs' := hw2lo hs
        have hsq : (σ q).val < (σ w.1).val := by rw [← hqe]; omega
        rcases hwIJ with hA | hB
        · have := C.side_I_gt hA hwgt; omega
        · rcases hqIJ with hqA | hqB'
          · have := C.side_I_gt hqA hq_gt; omega
          · have := C.mono_J hqB' hB (by omega : q < w.1); omega
      · have hs' := hw2hi hs
        have hsq : (σ w.1).val < (σ q).val := by rw [← hqe]; omega
        rcases hwIJ with hA | hB
        · rcases hqIJ with hqA | hqB'
          · have := C.mono_I hqA hA (by omega : q < w.1); omega
          · have := C.side_J_gt hqB' hq_gt; omega
        · have := C.side_J_gt hB hwgt; omega

/-- The black cell `x` separates `z` from `z'` when `z` is in the row of `x` and `x`'s column
lies between the columns (`z` on the left). -/
theorem sep_by_x_lo (C : Ctx B σ L D row col row2 col2 x k cst) {z z' : Point n}
    (hzx : z.1 = x.1) (h1 : z.2.val ≤ x.2.val) (h2 : x.2.val ≤ z'.2.val) :
    ∃ bb ∈ B, BetweenBox z z' bb :=
  Submission.Lib.FoolingSlots.sep_of_row_between (B := B) (b := x) (z := z) (z' := z')
    C.hxB hzx.symm (Or.inl ⟨h1, h2⟩)

/-- The black cell `x` separates `z` from `z'` when `z` is in the row of `x` and `x`'s column
lies between the columns (`z` on the right). -/
theorem sep_by_x_hi (C : Ctx B σ L D row col row2 col2 x k cst) {z z' : Point n}
    (hzx : z.1 = x.1) (h1 : z'.2.val ≤ x.2.val) (h2 : x.2.val ≤ z.2.val) :
    ∃ bb ∈ B, BetweenBox z z' bb :=
  Submission.Lib.FoolingSlots.sep_of_row_between (B := B) (b := x) (z := z) (z' := z')
    C.hxB hzx.symm (Or.inr ⟨h1, h2⟩)

/-- The generic cross-flag separation, in the shape used below. -/
theorem sep_cross_of_near (C : Ctx B σ L D row col row2 col2 x k cst) {z z' : Point n}
    {b q : Fin n} (hzx : z.1 = x.1) (hz'1 : z'.1 = b)
    (hq : (b.val < k.val ∧ q.val = b.val + 1) ∨ (k.val < b.val ∧ q.val + 1 = b.val))
    (hqB : (q, z'.2) ∈ B)
    (hnear : (b.val < k.val ∧ b.val + 1 ≤ x.1.val) ∨
      (k.val < b.val ∧ x.1.val + 1 ≤ b.val)) :
    ∃ bb ∈ B, BetweenBox z z' bb := by
  have hcf : crossFlag σ k z'.1 = z' := C.crossFlag_eq_of (by rw [hz'1]; exact hq) hqB
  have hfar : (z'.1.val < k.val ∧ z'.1.val + 1 ≤ x.1.val) ∨
      (k.val < z'.1.val ∧ x.1.val + 1 ≤ z'.1.val) := by
    rw [hz'1]; exact hnear
  have hh := Submission.Lib.FoolingSlots.sep_crossFlag_of_far (B := B) (σ := σ) C.hmemSig
    (rstar := k) (r := x.1) (r' := z'.1) z hzx hfar
  rwa [hcf] at hh

/-! ### The own black cell as a witness in the type B case -/

/-- **Type B, easy case.** If `q = x.1` and the own black column of `a` is not strictly
between `x.2` and the cross column, the own black cell `(a, ca)` separates the pair. -/
theorem typeB_witness (C : Ctx B σ L D row col row2 col2 x k cst) {z z' : Point n}
    {a ca b : Fin n} (hz1 : z.1 = a) (haB : (a, ca) ∈ B) (hak : a ≠ k)
    (hown : (z.2.val + 1 = ca.val ∧ ca.val < cst.val) ∨
      (ca.val + 1 = z.2.val ∧ cst.val < ca.val))
    (hz'1 : z'.1 = b) (hz'2 : z'.2 = x.2)
    (hhard : ¬((x.2.val < ca.val ∧ ca.val < cst.val) ∨
      (cst.val < ca.val ∧ ca.val < x.2.val))) :
    ∃ bb ∈ B, BetweenBox z z' bb := by
  have hca_ne : ca ≠ cst := by
    intro h
    have heq : (a, ca) = (k, cst) := C.hcolB _ haB _ C.hkB (by rw [h])
    exact hak (congrArg Prod.fst heq)
  by_cases hcst : ca.val < cst.val
  · have h1 : z.2.val + 1 = ca.val := by
      rcases hown with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1
      · omega
    have hle : ca.val ≤ x.2.val := by
      by_contra h
      push_neg at h
      exact hhard (Or.inl ⟨h, hcst⟩)
    refine Submission.Lib.FoolingSlots.sep_of_row_between (B := B) (b := (a, ca))
      (z := z) (z' := z') haB (by rw [hz1]) ?_
    refine Or.inl ⟨?_, ?_⟩
    · show z.2.val ≤ ca.val
      omega
    · rw [hz'2]; exact hle
  · have hcst' : cst.val < ca.val := by
      rcases lt_trichotomy ca.val cst.val with h | h | h
      · exact absurd h hcst
      · exact absurd (Fin.ext h) hca_ne
      · exact h
    have h1 : ca.val + 1 = z.2.val := by
      rcases hown with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · exact h1
    have hle : x.2.val ≤ ca.val := by
      by_contra h
      push_neg at h
      exact hhard (Or.inr ⟨hcst', h⟩)
    refine Submission.Lib.FoolingSlots.sep_of_row_between (B := B) (b := (a, ca))
      (z := z) (z' := z') haB (by rw [hz1]) ?_
    refine Or.inr ⟨?_, ?_⟩
    · rw [hz'2]; exact hle
    · show ca.val ≤ z.2.val
      omega

/-- **Type A under a coincidence.** The own flag of the row of `x` is separated from every
cross flag when some cell is both a cross flag and an own flag. -/
theorem typeA_sep (C : Ctx B σ L D row col row2 col2 x k cst)
    (hco : ∃ w, CrossFlagF k B w ∧ OwnFlagF k cst B w)
    {z z' : Point n} {a ca b q : Fin n}
    (hz1 : z.1 = a) (hax : a = x.1) (haB : (a, ca) ∈ B) (hak : a ≠ k)
    (hown : (z.2.val + 1 = ca.val ∧ ca.val < cst.val) ∨
      (ca.val + 1 = z.2.val ∧ cst.val < ca.val))
    (hz'1 : z'.1 = b) (hbk : b ≠ k)
    (hq : (b.val < k.val ∧ q.val = b.val + 1) ∨ (k.val < b.val ∧ q.val + 1 = b.val))
    (hqB : (q, z'.2) ∈ B) (hne : z ≠ z') :
    ∃ bb ∈ B, BetweenBox z z' bb := by
  obtain ⟨w, hcw, how⟩ := hco
  have hzx : z.1 = x.1 := by rw [hz1, hax]
  have hqx2 : ca = x.2 := by rw [C.hgraph a ca haB, hax, C.sigma_x]
  have hqz : z'.2 = σ q := C.hgraph q z'.2 hqB
  have hz'cross : CrossFlagF k B z' :=
    ⟨by rw [hz'1]; exact hbk, q, by rw [hz'1]; exact hq, hqB⟩
  have hzown : OwnFlagF k cst B z := by
    refine ⟨?_, ca, ?_, hown⟩
    · rw [hz1]; exact hak
    · rw [hz1]; exact haB
  by_cases hwx : w.1 = x.1
  · have hzw : z = w := C.own_cell_unique hzown how (by rw [hzx]; exact hwx.symm)
    have hzcross : CrossFlagF k B z := by rw [hzw]; exact hcw
    exact C.sep_cross_cross hzcross hz'cross hne
  by_cases hnear : (b.val < k.val ∧ b.val + 1 ≤ x.1.val) ∨
      (k.val < b.val ∧ x.1.val + 1 ≤ b.val)
  · exact C.sep_cross_of_near hzx hz'1 hq hqB hnear
  have hcases := C.coincide_row hcw how hwx
  rcases hcases with ⟨hwr_lt, hwr_x⟩ | ⟨hwr_gt, hwr_x⟩
  · -- the coincident row is `x.1 - 1`, above the cross row
    have hx1k : x.1.val < k.val := by omega
    have hw2 : w.2 = x.2 := by
      obtain ⟨-, q', hq', hq'B⟩ := hcw
      have hq'v : q'.val = x.1.val := by
        rcases hq' with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> omega
      rw [C.hgraph q' w.2 hq'B]
      rw [show q' = x.1 from Fin.ext hq'v]
      exact C.sigma_x
    obtain ⟨-, c, hcB, hcs⟩ := how
    have hc_eq : c = σ w.1 := C.hgraph w.1 c hcB
    obtain ⟨hbk', hbx⟩ : b.val < k.val ∧ x.1.val ≤ b.val := by
      rcases lt_or_gt_of_ne hbk with hb | hb
      · refine ⟨hb, ?_⟩
        by_contra h
        exact hnear (Or.inl ⟨hb, by omega⟩)
      · exact absurd (Or.inr ⟨hb, by omega⟩) hnear
    rcases hcs with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · -- the own column of the coincident row points left: `x.2 + 1 < cst`
      have hsw : (σ w.1).val = x.2.val + 1 := by rw [← hc_eq]; omega
      have hwI : w.1 ∈ chainRows row := by
        rcases C.row_cover w.1 hwx with h | h
        · exact h
        · have := C.side_J_lt h hwr_lt; omega
      by_cases hsq : x.2.val ≤ (σ q).val
      · exact C.sep_by_x_lo hzx (by omega) (by rw [hqz]; exact hsq)
      · exfalso
        have hsq' : (σ q).val < x.2.val := by omega
        have hqk : q ≠ k := by
          intro h
          rw [h, C.sigma_k] at hsq'
          omega
        have hq_lt : q.val < k.val := by
          rcases hq with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> omega
        have hqI : q ∈ chainRows row := by
          by_cases hqx : q = x.1
          · exfalso; rw [hqx, C.sigma_x] at hsq'; omega
          · rcases C.row_cover q hqx with h | h
            · exact h
            · have := C.side_J_lt h hq_lt; omega
        have hlt := C.mono_I hwI hqI (by omega : w.1 < q)
        omega
    · -- the own column of the coincident row points right: `cst < x.2 - 1`
      have hsw : (σ w.1).val + 1 = x.2.val := by rw [← hc_eq]; omega
      have hwJ : w.1 ∈ chainRows row2 := by
        rcases C.row_cover w.1 hwx with h | h
        · have := C.side_I_lt h hwr_lt; omega
        · exact h
      by_cases hsq : (σ q).val ≤ x.2.val
      · exact C.sep_by_x_hi hzx (by rw [hqz]; exact hsq) (by omega)
      · exfalso
        have hsq' : x.2.val < (σ q).val := by omega
        have hqk : q ≠ k := by
          intro h
          rw [h, C.sigma_k] at hsq'
          omega
        have hq_lt : q.val < k.val := by
          rcases hq with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> omega
        have hqJ : q ∈ chainRows row2 := by
          by_cases hqx : q = x.1
          · exfalso; rw [hqx, C.sigma_x] at hsq'; omega
          · rcases C.row_cover q hqx with h | h
            · have := C.side_I_lt h hq_lt; omega
            · exact h
        have hlt := C.mono_J hwJ hqJ (by omega : w.1 < q)
        omega
  · -- the coincident row is `x.1 + 1`, below the cross row
    have hx1k : k.val < x.1.val := by omega
    have hw2 : w.2 = x.2 := by
      obtain ⟨-, q', hq', hq'B⟩ := hcw
      have hq'v : q'.val = x.1.val := by
        rcases hq' with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> omega
      rw [C.hgraph q' w.2 hq'B]
      rw [show q' = x.1 from Fin.ext hq'v]
      exact C.sigma_x
    obtain ⟨-, c, hcB, hcs⟩ := how
    have hc_eq : c = σ w.1 := C.hgraph w.1 c hcB
    obtain ⟨hkb', hbx⟩ : k.val < b.val ∧ b.val ≤ x.1.val := by
      rcases lt_or_gt_of_ne hbk with hb | hb
      · exact absurd (Or.inl ⟨hb, by omega⟩) hnear
      · refine ⟨hb, ?_⟩
        by_contra h
        exact hnear (Or.inr ⟨hb, by omega⟩)
    rcases hcs with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · -- own column of the coincident row points left: `x.2 + 1 < cst`
      have hsw : (σ w.1).val = x.2.val + 1 := by rw [← hc_eq]; omega
      have hwJ : w.1 ∈ chainRows row2 := by
        rcases C.row_cover w.1 hwx with h | h
        · have := C.side_I_gt h hwr_gt; omega
        · exact h
      by_cases hsq : x.2.val ≤ (σ q).val
      · exact C.sep_by_x_lo hzx (by omega) (by rw [hqz]; exact hsq)
      · exfalso
        have hsq' : (σ q).val < x.2.val := by omega
        have hqk : q ≠ k := by
          intro h
          rw [h, C.sigma_k] at hsq'
          omega
        have hq_gt : k.val < q.val := by
          rcases hq with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> omega
        have hqJ : q ∈ chainRows row2 := by
          by_cases hqx : q = x.1
          · exfalso; rw [hqx, C.sigma_x] at hsq'; omega
          · rcases C.row_cover q hqx with h | h
            · have := C.side_I_gt h hq_gt; omega
            · exact h
        have hlt := C.mono_J hqJ hwJ (by omega : q < w.1)
        omega
    · -- own column of the coincident row points right: `cst < x.2 - 1`
      have hsw : (σ w.1).val + 1 = x.2.val := by rw [← hc_eq]; omega
      have hwI : w.1 ∈ chainRows row := by
        rcases C.row_cover w.1 hwx with h | h
        · exact h
        · have := C.side_J_gt h hwr_gt; omega
      by_cases hsq : (σ q).val ≤ x.2.val
      · exact C.sep_by_x_hi hzx (by rw [hqz]; exact hsq) (by omega)
      · exfalso
        have hsq' : x.2.val < (σ q).val := by omega
        have hqk : q ≠ k := by
          intro h
          rw [h, C.sigma_k] at hsq'
          omega
        have hq_gt : k.val < q.val := by
          rcases hq with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> omega
        have hqI : q ∈ chainRows row := by
          by_cases hqx : q = x.1
          · exfalso; rw [hqx, C.sigma_x] at hsq'; omega
          · rcases C.row_cover q hqx with h | h
            · exact h
            · have := C.side_J_gt h hq_gt; omega
        have hlt := C.mono_I hqI hwI (by omega : q < w.1)
        omega

/-- The black cell `x` lies in the box of `z` and `z'`. -/
theorem sep_by_x_box (C : Ctx B σ L D row col row2 col2 x k cst) {z z' : Point n}
    (hrow : (z.1.val ≤ x.1.val ∧ x.1.val ≤ z'.1.val) ∨
      (z'.1.val ≤ x.1.val ∧ x.1.val ≤ z.1.val))
    (hcol : (z.2.val ≤ x.2.val ∧ x.2.val ≤ z'.2.val) ∨
      (z'.2.val ≤ x.2.val ∧ x.2.val ≤ z.2.val)) :
    ∃ bb ∈ B, BetweenBox z z' bb := by
  refine ⟨x, C.hxB, ?_⟩
  simp only [BetweenBox]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rcases hrow with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- **Type B under a coincidence.** A cross flag whose source row is the row of `x` is
separated from every own flag when some cell is both a cross flag and an own flag. -/
theorem typeB_sep (C : Ctx B σ L D row col row2 col2 x k cst)
    (hco : ∃ w, CrossFlagF k B w ∧ OwnFlagF k cst B w)
    {z z' : Point n} {a ca b q : Fin n}
    (hz1 : z.1 = a) (haB : (a, ca) ∈ B) (hak : a ≠ k)
    (hown : (z.2.val + 1 = ca.val ∧ ca.val < cst.val) ∨
      (ca.val + 1 = z.2.val ∧ cst.val < ca.val))
    (hz'1 : z'.1 = b) (hbk : b ≠ k)
    (hq : (b.val < k.val ∧ q.val = b.val + 1) ∨ (k.val < b.val ∧ q.val + 1 = b.val))
    (hqB : (q, z'.2) ∈ B) (hne : z ≠ z') (hqx : q = x.1) :
    ∃ bb ∈ B, BetweenBox z z' bb := by
  obtain ⟨w, hcw, how⟩ := hco
  have hz'2 : z'.2 = x.2 := by
    rw [C.hgraph q z'.2 hqB, hqx, C.sigma_x]
  have hzown : OwnFlagF k cst B z :=
    ⟨by rw [hz1]; exact hak, ca, by rw [hz1]; exact haB, hown⟩
  have hz'cross : CrossFlagF k B z' :=
    ⟨by rw [hz'1]; exact hbk, q, by rw [hz'1]; exact hq, hqB⟩
  have hσa : (σ a).val = ca.val := by rw [← C.hgraph a ca haB]
  by_cases hhard : (x.2.val < ca.val ∧ ca.val < cst.val) ∨
      (cst.val < ca.val ∧ ca.val < x.2.val)
  · rcases hq with ⟨hb_lt, hq1⟩ | ⟨hb_gt, hq2⟩
    · -- `b < k`, so `x.1 = b + 1 < k`
      have hx1k : x.1.val < k.val := by
        have hne : x.1.val ≠ k.val := fun h => C.free_row_ne_k (Fin.ext h)
        omega
      by_cases hwx : w.1 = x.1
      · -- the coincidence is at the row of `x`
        obtain ⟨-, c, hcB, hcs⟩ := how
        have hc_eq : c = σ w.1 := C.hgraph w.1 c hcB
        have hcv : c.val = x.2.val := by rw [hc_eq, hwx]; exact congrArg Fin.val C.sigma_x
        -- the row `x.1 + 1`
        have hxn : x.1.val + 1 < n := by omega
        obtain ⟨s, hsv⟩ : ∃ s : Fin n, s.val = x.1.val + 1 := ⟨⟨_, hxn⟩, rfl⟩
        have hsne : s ≠ x.1 := by
          intro h; have hv := congrArg Fin.val h; rw [hsv] at hv; omega
        have hws : w.2 = σ s := by
          obtain ⟨-, q', hq', hq'B⟩ := hcw
          have hq'v : q'.val = s.val := by
            rcases hq' with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> omega
          rw [C.hgraph q' w.2 hq'B, show q' = s from Fin.ext hq'v]
        rcases hcs with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
        · -- `w.2 + 1 = c < cst`, so `x.2 + 1 < cst` and `σ s = x.2 - 1`
          have hxv : x.2.val + 1 < cst.val := by omega
          have hσs : (σ s).val + 1 = x.2.val := by rw [← hws]; omega
          have hsI : s ∈ chainRows row := by
            by_cases hsk : s = k
            · exfalso; have h2 := hσs; rw [hsk, C.sigma_k] at h2; omega
            · rcases C.row_cover s hsne with h | h
              · exact h
              · have hlt : s < k := by show s.val < k.val; rw [hsv]; omega
                have := C.side_J_lt h hlt
                omega
          have hca_lt : x.2.val < ca.val := by
            rcases hhard with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h1
            · omega
          by_cases hle : x.1.val ≤ a.val
          · refine C.sep_by_x_box (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
          · exfalso
            have hane : a ≠ x.1 := by intro h; have hv := congrArg Fin.val h; omega
            rcases C.row_cover a hane with h | h
            · have hlt : a < s := by show a.val < s.val; rw [hsv]; omega
              have := C.mono_I h hsI hlt
              omega
            · have hlt : a < k := by show a.val < k.val; omega
              have := C.side_J_lt h hlt
              omega
        · -- `c + 1 = w.2` with `cst < c`, so `cst < x.2` and `σ s = x.2 + 1`
          have hxv : cst.val < x.2.val := by omega
          have hσs : (σ s).val = x.2.val + 1 := by rw [← hws]; omega
          have hsJ : s ∈ chainRows row2 := by
            by_cases hsk : s = k
            · exfalso; have h2 := hσs; rw [hsk, C.sigma_k] at h2; omega
            · rcases C.row_cover s hsne with h | h
              · have hlt : s < k := by show s.val < k.val; rw [hsv]; omega
                have := C.side_I_lt h hlt
                omega
              · exact h
          have hca_gt : ca.val < x.2.val := by
            rcases hhard with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · omega
            · exact h2
          by_cases hle : x.1.val ≤ a.val
          · refine C.sep_by_x_box (Or.inr ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
          · exfalso
            have hane : a ≠ x.1 := by intro h; have hv := congrArg Fin.val h; omega
            rcases C.row_cover a hane with h | h
            · have hlt : a < k := by show a.val < k.val; omega
              have := C.side_I_lt h hlt
              omega
            · have hlt : a < s := by show a.val < s.val; rw [hsv]; omega
              have := C.mono_J h hsJ hlt
              omega
      · -- the coincidence is elsewhere: it is at `b`, and the two cells are own flags
        have hcases := C.coincide_row hcw how hwx
        rcases hcases with ⟨hwr_lt, hwr_x⟩ | ⟨hwr_gt, hwr_x⟩
        · have hwb : w.1 = b := by
            apply Fin.ext
            show w.1.val = b.val
            omega
          have hz'w : z' = w := by
            refine C.cross_cell_unique hz'cross hcw ?_
            rw [hz'1, hwb]
          exact C.sep_own_ownS hzown (by rw [hz'w]; exact how) hne
        · exfalso; omega
    · -- `k < b`, so `k < x.1`
      have hx1k : k.val < x.1.val := by
        have hne : x.1.val ≠ k.val := fun h => C.free_row_ne_k (Fin.ext h)
        omega
      have hxpos : 0 < x.1.val := by omega
      by_cases hwx : w.1 = x.1
      · -- the coincidence is at the row of `x`
        obtain ⟨-, c, hcB, hcs⟩ := how
        have hc_eq : c = σ w.1 := C.hgraph w.1 c hcB
        have hcv : c.val = x.2.val := by rw [hc_eq, hwx]; exact congrArg Fin.val C.sigma_x
        -- the row `x.1 - 1`
        have hxn' : x.1.val - 1 < n := by omega
        obtain ⟨t, htv⟩ : ∃ t : Fin n, t.val = x.1.val - 1 := ⟨⟨_, hxn'⟩, rfl⟩
        have htne : t ≠ x.1 := by
          intro h; have hv := congrArg Fin.val h; rw [htv] at hv; omega
        have hws : w.2 = σ t := by
          obtain ⟨-, q', hq', hq'B⟩ := hcw
          have hq'v : q'.val = t.val := by
            rcases hq' with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> omega
          rw [C.hgraph q' w.2 hq'B, show q' = t from Fin.ext hq'v]
        rcases hcs with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
        · -- `w.2 + 1 = c < cst`, so `x.2 + 1 < cst` and `σ t = x.2 - 1`
          have hxv : x.2.val + 1 < cst.val := by omega
          have hσs : (σ t).val + 1 = x.2.val := by rw [← hws]; omega
          have htJ : t ∈ chainRows row2 := by
            by_cases htk : t = k
            · exfalso; have h2 := hσs; rw [htk, C.sigma_k] at h2; omega
            · rcases C.row_cover t htne with h | h
              · have hlt : k < t := by show k.val < t.val; rw [htv]; omega
                have := C.side_I_gt h hlt
                omega
              · exact h
          have hca_lt : x.2.val < ca.val := by
            rcases hhard with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h1
            · omega
          by_cases hle : a.val ≤ x.1.val
          · refine C.sep_by_x_box (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
          · exfalso
            have hane : a ≠ x.1 := by intro h; have hv := congrArg Fin.val h; omega
            rcases C.row_cover a hane with h | h
            · have hlt : k < a := by show k.val < a.val; omega
              have := C.side_I_gt h hlt
              omega
            · have hlt : t < a := by show t.val < a.val; rw [htv]; omega
              have := C.mono_J htJ h hlt
              omega
        · -- `c + 1 = w.2` with `cst < c`, so `cst < x.2` and `σ t = x.2 + 1`
          have hxv : cst.val < x.2.val := by omega
          have hσs : (σ t).val = x.2.val + 1 := by rw [← hws]; omega
          have htI : t ∈ chainRows row := by
            by_cases htk : t = k
            · exfalso; have h2 := hσs; rw [htk, C.sigma_k] at h2; omega
            · rcases C.row_cover t htne with h | h
              · exact h
              · have hlt : k < t := by show k.val < t.val; rw [htv]; omega
                have := C.side_J_gt h hlt
                omega
          have hca_gt : ca.val < x.2.val := by
            rcases hhard with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · omega
            · exact h2
          by_cases hle : a.val ≤ x.1.val
          · refine C.sep_by_x_box (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
          · exfalso
            have hane : a ≠ x.1 := by intro h; have hv := congrArg Fin.val h; omega
            rcases C.row_cover a hane with h | h
            · have hlt : t < a := by show t.val < a.val; rw [htv]; omega
              have := C.mono_I htI h hlt
              omega
            · have hlt : k < a := by show k.val < a.val; omega
              have := C.side_J_gt h hlt
              omega
      · -- the coincidence is at `b`
        have hcases := C.coincide_row hcw how hwx
        rcases hcases with ⟨hwr_lt, hwr_x⟩ | ⟨hwr_gt, hwr_x⟩
        · exfalso; omega
        · have hwb : w.1 = b := by
            apply Fin.ext
            show w.1.val = b.val
            omega
          have hz'w : z' = w := by
            refine C.cross_cell_unique hz'cross hcw ?_
            rw [hz'1, hwb]
          exact C.sep_own_ownS hzown (by rw [hz'w]; exact how) hne
  · exact C.typeB_witness hz1 haB hak hown hz'1 hz'2 hhard

/-- The exceptional alternative of the statement, from an own flag in the row of `x`. -/
theorem exc_own (C : Ctx B σ L D row col row2 col2 x k cst) {z : Point n}
    (hz : OwnFlagF k cst B z) (h : z.1 = x.1) : ExcF k cst B x z := by
  obtain ⟨hzk, c, hcB, hcs⟩ := hz
  exact Or.inl ⟨h, hzk, c, hcB, hcs⟩

/-- The exceptional alternative of the statement, from a cross flag whose source row is the
row of `x`. -/
theorem exc_cross (C : Ctx B σ L D row col row2 col2 x k cst) {z : Point n} {q : Fin n}
    (hzk : z.1 ≠ k)
    (hq : (z.1.val < k.val ∧ q.val = z.1.val + 1) ∨ (k.val < z.1.val ∧ q.val + 1 = z.1.val))
    (hqB : (q, z.2) ∈ B) (hqx : q = x.1) : ExcF k cst B x z := by
  refine Or.inr ⟨hzk, z.1, rfl, ?_, ?_⟩
  · rw [← hqx]; exact hq
  · rw [← hqx]; exact hqB

/-- **The own/cross pair under a coincidence.** -/
theorem own_cross_coincide (C : Ctx B σ L D row col row2 col2 x k cst)
    (hco : ∃ w, CrossFlagF k B w ∧ OwnFlagF k cst B w)
    {z z' : Point n} {a ca b q : Fin n}
    (hz1 : z.1 = a) (haB : (a, ca) ∈ B) (hak : a ≠ k)
    (hown : (z.2.val + 1 = ca.val ∧ ca.val < cst.val) ∨
      (ca.val + 1 = z.2.val ∧ cst.val < ca.val))
    (hz'1 : z'.1 = b) (hbk : b ≠ k)
    (hq : (b.val < k.val ∧ q.val = b.val + 1) ∨ (k.val < b.val ∧ q.val + 1 = b.val))
    (hqB : (q, z'.2) ∈ B) (hne : z ≠ z') :
    ∃ bb ∈ B, BetweenBox z z' bb := by
  by_cases hax : a = x.1
  · exact C.typeA_sep hco hz1 hax haB hak hown hz'1 hbk hq hqB hne
  by_cases hqx : q = x.1
  · exact C.typeB_sep hco hz1 haB hak hown hz'1 hbk hq hqB hne hqx
  · rcases C.own_cross_core hz1 haB hak hown hz'1 hbk hq hqB hne with h | h | h
    · exact h
    · exact absurd h hax
    · exact absurd h hqx

end Ctx

end Submission.Obl.FreeSlack__classify
