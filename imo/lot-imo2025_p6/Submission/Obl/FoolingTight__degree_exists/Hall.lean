import Submission.Obl.FoolingTight__degree_exists.Supp

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Hall's condition for the slot graph: the deletion step

Given `σ : α ≃ β` between finite linear orders of the same size, the row slots
`(r,L)`/`(r,R)` and the column slots `(c,A)`/`(c,B)` form a bipartite graph (adjacency = a white
cell realising both slots).  We prove Hall's condition by induction on the size, deleting the
top row `m0 = sMin α` and its black column `c0 = σ m0`.

This file contains the analysis of the deletion step: the compressed selection `compSel`
(Basic.lean), the embedding `colSlotEmb` of the sub-board's column slots into the board's, and
the explicit "extra" column slots that pay for the deleted row slots.
-/

namespace Submission.Obl.FoolingTight__degree_exists
open Finset
attribute [local instance] rowSlotFintype colSlotFintype rowSlotDecEq colSlotDecEq

section Setup
variable {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
  [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
variable {σ : α ≃ β} {c0 : β} (hc : c0 = σ (sMin α))
variable [Nonempty {r : α // r ≠ sMin α}] [Nonempty {c : β // c ≠ c0}]

/-! ### Which slots are deleted by the compression -/

lemma keep_inl (r : α) (hr : σ r ≠ sMin β) :
    keep σ (sMin α) c0 (Sum.inl (⟨r, hr⟩ : {r : α // σ r ≠ sMin β})) ↔
      r ≠ sMin α ∧ ∃ c : β, c ≠ c0 ∧ c < σ r := Iff.rfl

lemma keep_inr (r : α) (hr : σ r ≠ sMax β) :
    keep σ (sMin α) c0 (Sum.inr (⟨r, hr⟩ : {r : α // σ r ≠ sMax β})) ↔
      r ≠ sMin α ∧ ∃ c : β, c ≠ c0 ∧ σ r < c := Iff.rfl

/-- The "is there a surviving column strictly to the left" test. -/
lemma exists_lt_ne_iff {x : β} (hx : x ≠ sMin β) :
    (∃ c : β, c ≠ c0 ∧ c < x) ↔
      ¬ (c0 = sMin β ∧ x = (sMin {c : β // c ≠ c0}).1) := by
  constructor
  · rintro ⟨c, hcne, hlt⟩ ⟨hmin, hxeq⟩
    have h1 : (sMin {c : β // c ≠ c0}).1 ≤ c := sMin_le {c : β // c ≠ c0} ⟨c, hcne⟩
    rw [hxeq] at hlt
    exact absurd hlt (not_lt.mpr h1)
  · intro h
    by_contra hcon
    push_neg at hcon
    obtain ⟨c, hlt⟩ := exists_lt_of_ne_sMin hx
    have hc0 : c = c0 := by
      by_contra hne
      exact absurd hlt (not_lt.mpr (hcon c hne))
    have hc0lt : c0 < x := by rw [← hc0]; exact hlt
    have hmin : c0 = sMin β := by
      refine le_antisymm ?_ (sMin_le β c0)
      by_contra hle
      rw [not_le] at hle
      have hxle : x ≤ sMin β := hcon (sMin β) (ne_of_lt hle)
      exact absurd hxle (not_le.mpr (lt_trans hle hc0lt))
    have hxne : x ≠ c0 := by rw [hmin]; exact hx
    refine h ⟨hmin, le_antisymm ?_ (sMin_le {c : β // c ≠ c0} ⟨x, hxne⟩)⟩
    exact hcon (sMin {c : β // c ≠ c0}).1 (sMin {c : β // c ≠ c0}).2

/-- The "is there a surviving column strictly to the right" test. -/
lemma exists_gt_ne_iff {x : β} (hx : x ≠ sMax β) :
    (∃ c : β, c ≠ c0 ∧ x < c) ↔
      ¬ (c0 = sMax β ∧ x = (sMax {c : β // c ≠ c0}).1) := by
  constructor
  · rintro ⟨c, hcne, hlt⟩ ⟨hmax, hxeq⟩
    have h1 : c ≤ (sMax {c : β // c ≠ c0}).1 := le_sMax {c : β // c ≠ c0} ⟨c, hcne⟩
    rw [hxeq] at hlt
    exact absurd hlt (not_lt.mpr h1)
  · intro h
    by_contra hcon
    push_neg at hcon
    obtain ⟨c, hlt⟩ := exists_gt_of_ne_sMax hx
    have hc0 : c = c0 := by
      by_contra hne
      exact absurd hlt (not_lt.mpr (hcon c hne))
    have hc0lt : x < c0 := by rw [← hc0]; exact hlt
    have hmax : c0 = sMax β := by
      refine le_antisymm (le_sMax β c0) ?_
      by_contra hle
      rw [not_le] at hle
      have hxge : sMax β ≤ x := hcon (sMax β) (ne_of_gt hle)
      exact absurd hxge (not_le.mpr (lt_trans hc0lt hle))
    have hxne : x ≠ c0 := by rw [hmax]; exact hx
    refine h ⟨hmax, le_antisymm (le_sMax {c : β // c ≠ c0} ⟨x, hxne⟩) ?_⟩
    exact hcon (sMax {c : β // c ≠ c0}).1 (sMax {c : β // c ≠ c0}).2

lemma not_keep_inl {r : α} (hr : σ r ≠ sMin β) :
    ¬ keep σ (sMin α) c0 (Sum.inl (⟨r, hr⟩ : {r : α // σ r ≠ sMin β})) ↔
      r = sMin α ∨ (c0 = sMin β ∧ σ r = (sMin {c : β // c ≠ c0}).1) := by
  rw [keep_inl]
  constructor
  · intro h
    by_cases hrm : r = sMin α
    · exact Or.inl hrm
    · refine Or.inr ?_
      have h' : ¬ ∃ c : β, c ≠ c0 ∧ c < σ r := fun hc' => h ⟨hrm, hc'⟩
      have hiff := exists_lt_ne_iff (c0 := c0) hr
      exact Classical.not_not.mp (fun hn => h' (hiff.mpr hn))
  · rintro (rfl | ⟨hmin, hval⟩) ⟨hrm, c, hcne, hlt⟩
    · exact hrm rfl
    · rw [hval] at hlt
      exact absurd hlt (not_lt.mpr (sMin_le {c : β // c ≠ c0} ⟨c, hcne⟩))

lemma not_keep_inr {r : α} (hr : σ r ≠ sMax β) :
    ¬ keep σ (sMin α) c0 (Sum.inr (⟨r, hr⟩ : {r : α // σ r ≠ sMax β})) ↔
      r = sMin α ∨ (c0 = sMax β ∧ σ r = (sMax {c : β // c ≠ c0}).1) := by
  rw [keep_inr]
  constructor
  · intro h
    by_cases hrm : r = sMin α
    · exact Or.inl hrm
    · refine Or.inr ?_
      have h' : ¬ ∃ c : β, c ≠ c0 ∧ σ r < c := fun hc' => h ⟨hrm, hc'⟩
      have hiff := exists_gt_ne_iff (c0 := c0) hr
      exact Classical.not_not.mp (fun hn => h' (hiff.mpr hn))
  · rintro (rfl | ⟨hmax, hval⟩) ⟨hrm, c, hcne, hlt⟩
    · exact hrm rfl
    · rw [hval] at hlt
      exact absurd hlt (not_lt.mpr (le_sMax {c : β // c ≠ c0} ⟨c, hcne⟩))

include hc in
/-- There is at most one deleted left slot. -/
lemma deleted_inl_eq {r r' : α} (hr : σ r ≠ sMin β) (hr' : σ r' ≠ sMin β)
    (hx : ¬ keep σ (sMin α) c0 (Sum.inl (⟨r, hr⟩ : {r : α // σ r ≠ sMin β})))
    (hy : ¬ keep σ (sMin α) c0 (Sum.inl (⟨r', hr'⟩ : {r : α // σ r ≠ sMin β}))) :
    r = r' := by
  rw [not_keep_inl] at hx hy
  rcases hx with hx | ⟨hmin, hx⟩
  · rcases hy with hy | ⟨hy, -⟩
    · exact hx.trans hy.symm
    · exfalso
      subst hx
      rw [hy] at hc
      exact hr hc.symm
  · rcases hy with hy | ⟨-, hy⟩
    · subst hy
      exfalso
      rw [hmin] at hc
      exact hr' hc.symm
    · exact σ.injective (hx.trans hy.symm)

include hc in
/-- There is at most one deleted right slot. -/
lemma deleted_inr_eq {r r' : α} (hr : σ r ≠ sMax β) (hr' : σ r' ≠ sMax β)
    (hx : ¬ keep σ (sMin α) c0 (Sum.inr (⟨r, hr⟩ : {r : α // σ r ≠ sMax β})))
    (hy : ¬ keep σ (sMin α) c0 (Sum.inr (⟨r', hr'⟩ : {r : α // σ r ≠ sMax β}))) :
    r = r' := by
  rw [not_keep_inr] at hx hy
  rcases hx with hx | ⟨hmax, hx⟩
  · rcases hy with hy | ⟨hy, -⟩
    · exact hx.trans hy.symm
    · exfalso
      subst hx
      rw [hy] at hc
      exact hr hc.symm
  · rcases hy with hy | ⟨-, hy⟩
    · subst hy
      exfalso
      rw [hmax] at hc
      exact hr' hc.symm
    · exact σ.injective (hx.trans hy.symm)


end Setup

/-! ### The embedding of the sub-board's column slots into the board's -/

section Embed
variable {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
  [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
variable {σ : α ≃ β} {c0 : β} (hc : c0 = σ (sMin α))
variable [Nonempty {r : α // r ≠ sMin α}] [Nonempty {c : β // c ≠ c0}]

/-- A column slot of the sub-board, read in the board: the column and its tag are unchanged. -/
noncomputable def colSlotEmb (hne : sMin α ≠ sMax α) :
    ColSlot (restrictEquiv σ (sMin α) c0 hc) → ColSlot σ
  | Sum.inl c => Sum.inl ⟨c.1.1, by
      intro h
      have h2 : c.1.1 = σ (sMin α) := by
        rw [← Equiv.apply_symm_apply σ c.1.1, h]
      exact c.1.2 (h2.trans hc.symm)⟩
  | Sum.inr c => Sum.inr ⟨c.1.1, by
      intro h
      apply c.2
      apply Subtype.ext
      show ((restrictEquiv σ (sMin α) c0 hc).symm c.1).1 = (sMax {r : α // r ≠ sMin α}).1
      rw [show ((restrictEquiv σ (sMin α) c0 hc).symm c.1).1 = σ.symm c.1.1 from rfl]
      have hval : (sMax {r : α // r ≠ sMin α}).1 = sMax α := by
        refine le_antisymm (le_sMax α _) ?_
        exact le_sMax {r : α // r ≠ sMin α} ⟨sMax α, Ne.symm hne⟩
      rw [hval]
      exact h⟩

lemma colSlotEmb_inj (hne : sMin α ≠ sMax α) :
    Function.Injective (colSlotEmb (σ := σ) (c0 := c0) hc hne) := by
  intro x y h
  cases x with
  | inl cx =>
    cases y with
    | inl cy =>
      simp only [ColSlot, colSlotEmb] at h
      rw [Sum.inl.injEq] at h
      have h1 : cx.1.1 = cy.1.1 :=
        congrArg (fun z : {c : β // σ.symm c ≠ sMin α} => z.1) h
      have h2 : cx.1 = cy.1 := Subtype.ext h1
      exact congrArg Sum.inl (Subtype.ext h2)
    | inr cy => simp only [ColSlot, colSlotEmb] at h; exact absurd h (by simp)
  | inr cx =>
    cases y with
    | inl cy => simp only [ColSlot, colSlotEmb] at h; exact absurd h (by simp)
    | inr cy =>
      simp only [ColSlot, colSlotEmb] at h
      rw [Sum.inr.injEq] at h
      have h1 : cx.1.1 = cy.1.1 :=
        congrArg (fun z : {c : β // σ.symm c ≠ sMax α} => z.1) h
      have h2 : cx.1 = cy.1 := Subtype.ext h1
      exact congrArg Sum.inr (Subtype.ext h2)

/-- Adjacency of a compressed row slot and a column slot transfers to the board. -/
lemma adj_compSlot_emb (hne : sMin α ≠ sMax α) {x : RowSlot σ} (hx : keep σ (sMin α) c0 x)
    {y' : ColSlot (restrictEquiv σ (sMin α) c0 hc)}
    (h : Adj (restrictEquiv σ (sMin α) c0 hc) (compSlot σ (sMin α) c0 hc x hx) y') :
    Adj σ x (colSlotEmb (σ := σ) (c0 := c0) hc hne y') := by
  cases x with
  | inl r =>
    cases y' with
    | inl c =>
      simp only [compSlot, Adj, colSlotEmb, restrictEquiv] at h ⊢
      exact h
    | inr c =>
      simp only [compSlot, Adj, colSlotEmb, restrictEquiv] at h ⊢
      exact h
  | inr r =>
    cases y' with
    | inl c =>
      simp only [compSlot, Adj, colSlotEmb, restrictEquiv] at h ⊢
      exact h
    | inr c =>
      simp only [compSlot, Adj, colSlotEmb, restrictEquiv] at h ⊢
      exact h


end Embed
/-! ### The extra column slots -/

section Extras
variable {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
  [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
variable {σ : α ≃ β} {c0 : β}
variable [Nonempty {r : α // r ≠ sMin α}] [Nonempty {c : β // c ≠ c0}]

/-- The column of the least row of the sub-board. -/
noncomputable def cstar : β := σ (sMin {r : α // r ≠ sMin α}).1

lemma symm_cstar : σ.symm (cstar (σ := σ)) = (sMin {r : α // r ≠ sMin α}).1 := by
  rw [cstar, Equiv.symm_apply_apply]

lemma minrow_ne : (sMin {r : α // r ≠ sMin α}).1 ≠ sMin α :=
  (sMin {r : α // r ≠ sMin α}).2

lemma minrow_le {r : α} (hr : r ≠ sMin α) : (sMin {r : α // r ≠ sMin α}).1 ≤ r :=
  sMin_le {r : α // r ≠ sMin α} ⟨r, hr⟩

lemma lt_minrow : sMin α < (sMin {r : α // r ≠ sMin α}).1 :=
  lt_of_le_of_ne (sMin_le α _) (Ne.symm minrow_ne)

lemma cstar_ne_c0 (hc : c0 = σ (sMin α)) : cstar (σ := σ) ≠ c0 := by
  intro h
  have h2 : σ.symm c0 = sMin α := by rw [hc, Equiv.symm_apply_apply]
  have h3 : σ.symm (cstar (σ := σ)) = σ.symm c0 := by rw [h]
  rw [symm_cstar] at h3
  exact minrow_ne (h3.trans h2)

lemma cstar_ne_sMin : σ.symm (cstar (σ := σ)) ≠ sMin α := by
  rw [symm_cstar]; exact minrow_ne

noncomputable def Astar : ColSlot σ := Sum.inl ⟨cstar (σ := σ), cstar_ne_sMin (σ := σ)⟩

lemma colOf_Astar : colOf σ (Astar (σ := σ)) = cstar (σ := σ) := rfl

lemma c0_ne_sMax (hc : c0 = σ (sMin α)) (hne : sMin α ≠ sMax α) : σ.symm c0 ≠ sMax α := by
  rw [hc, Equiv.symm_apply_apply]; exact hne

noncomputable def Bc0 (hc : c0 = σ (sMin α)) (hne : sMin α ≠ sMax α) : ColSlot σ :=
  Sum.inr ⟨c0, c0_ne_sMax hc hne⟩

lemma colOf_Bc0 (hc : c0 = σ (sMin α)) (hne : sMin α ≠ sMax α) :
    colOf σ (Bc0 (σ := σ) hc hne) = c0 := rfl

lemma Astar_ne_Bc0 (hc : c0 = σ (sMin α)) (hne : sMin α ≠ sMax α) :
    Astar (σ := σ) ≠ Bc0 (σ := σ) hc hne := by
  intro h
  have h' := congrArg (colOf σ) h
  rw [colOf_Astar, colOf_Bc0] at h'
  exact cstar_ne_c0 hc h'

lemma Bc0_ne_Astar (hc : c0 = σ (sMin α)) (hne : sMin α ≠ sMax α) :
    Bc0 (σ := σ) hc hne ≠ Astar (σ := σ) :=
  (Astar_ne_Bc0 hc hne).symm

/-! #### Membership of the extras in the neighbourhood -/

lemma mem_biUnion_of_adj {X : Finset (RowSlot σ)} {x : RowSlot σ} (hx : x ∈ X)
    {y : ColSlot σ} (h : Adj σ x y) : y ∈ X.biUnion (nbrs σ) := by
  rw [Finset.mem_biUnion]
  exact ⟨x, hx, by rwa [mem_nbrs]⟩

lemma adj_inl_inl {r : {r : α // σ r ≠ sMin β}} {c : {c : β // σ.symm c ≠ sMin α}} :
    Adj σ (Sum.inl r) (Sum.inl c) ↔ c.1 < σ r.1 ∧ r.1 < σ.symm c.1 := Iff.rfl

lemma adj_inl_inr {r : {r : α // σ r ≠ sMin β}} {c : {c : β // σ.symm c ≠ sMax α}} :
    Adj σ (Sum.inl r) (Sum.inr c) ↔ c.1 < σ r.1 ∧ σ.symm c.1 < r.1 := Iff.rfl

lemma adj_inr_inl {r : {r : α // σ r ≠ sMax β}} {c : {c : β // σ.symm c ≠ sMin α}} :
    Adj σ (Sum.inr r) (Sum.inl c) ↔ σ r.1 < c.1 ∧ r.1 < σ.symm c.1 := Iff.rfl

lemma adj_inr_inr {r : {r : α // σ r ≠ sMax β}} {c : {c : β // σ.symm c ≠ sMax α}} :
    Adj σ (Sum.inr r) (Sum.inr c) ↔ σ r.1 < c.1 ∧ σ.symm c.1 < r.1 := Iff.rfl

lemma Astar_mem_of_R {X : Finset (RowSlot σ)} {hc : c0 = σ (sMin α)}
    (hR0 : σ (sMin α) ≠ sMax β)
    (hR : (Sum.inr (⟨sMin α, hR0⟩ : {r : α // σ r ≠ sMax β})) ∈ X)
    (hlt : c0 < cstar (σ := σ)) : Astar (σ := σ) ∈ X.biUnion (nbrs σ) := by
  refine mem_biUnion_of_adj hR ?_
  simp only [Astar]
  rw [adj_inr_inl]
  constructor
  · rw [← hc]; exact hlt
  · rw [symm_cstar]; exact lt_minrow

lemma Astar_mem_of_L {X : Finset (RowSlot σ)} {hc : c0 = σ (sMin α)}
    (hL0 : σ (sMin α) ≠ sMin β)
    (hL : (Sum.inl (⟨sMin α, hL0⟩ : {r : α // σ r ≠ sMin β})) ∈ X)
    (hlt : cstar (σ := σ) < c0) : Astar (σ := σ) ∈ X.biUnion (nbrs σ) := by
  refine mem_biUnion_of_adj hL ?_
  simp only [Astar]
  rw [adj_inl_inl]
  constructor
  · rw [← hc]; exact hlt
  · rw [symm_cstar]; exact lt_minrow

lemma Bc0_mem_of_L_r2 {X : Finset (RowSlot σ)} {hc : c0 = σ (sMin α)}
    (hne : sMin α ≠ sMax α) (hmin : c0 = sMin β)
    (hL : (Sum.inl (⟨σ.symm (sMin {c : β // c ≠ c0}).1, by
      rw [Equiv.apply_symm_apply, ← hmin]; exact (sMin {c : β // c ≠ c0}).2⟩ :
      {r : α // σ r ≠ sMin β})) ∈ X) :
    Bc0 (σ := σ) hc hne ∈ X.biUnion (nbrs σ) := by
  have hsymm : σ.symm c0 = sMin α := by rw [hc, Equiv.symm_apply_apply]
  refine mem_biUnion_of_adj hL ?_
  simp only [Bc0]
  rw [adj_inl_inr]
  simp only [Subtype.coe_mk, Equiv.apply_symm_apply]
  constructor
  · have hle : sMin β ≤ (sMin {c : β // c ≠ c0}).1 := sMin_le β _
    rw [← hmin] at hle
    exact lt_of_le_of_ne hle (Ne.symm (sMin {c : β // c ≠ c0}).2)
  · rw [hsymm]
    have hle : sMin α ≤ σ.symm (sMin {c : β // c ≠ c0}).1 := sMin_le α _
    have hne' : σ.symm (sMin {c : β // c ≠ c0}).1 ≠ sMin α := by
      intro hh
      have hx : (sMin {c : β // c ≠ c0}).1 = c0 := by
        rw [← Equiv.apply_symm_apply σ (sMin {c : β // c ≠ c0}).1, hh]
        exact hc.symm
      exact (sMin {c : β // c ≠ c0}).2 hx
    exact lt_of_le_of_ne hle (Ne.symm hne')

lemma Bc0_mem_of_R_r2 {X : Finset (RowSlot σ)} {hc : c0 = σ (sMin α)}
    (hne : sMin α ≠ sMax α) (hmax : c0 = sMax β)
    (hR : (Sum.inr (⟨σ.symm (sMax {c : β // c ≠ c0}).1, by
      rw [Equiv.apply_symm_apply, ← hmax]; exact (sMax {c : β // c ≠ c0}).2⟩ :
      {r : α // σ r ≠ sMax β})) ∈ X) :
    Bc0 (σ := σ) hc hne ∈ X.biUnion (nbrs σ) := by
  have hsymm : σ.symm c0 = sMin α := by rw [hc, Equiv.symm_apply_apply]
  refine mem_biUnion_of_adj hR ?_
  simp only [Bc0]
  rw [adj_inr_inr]
  simp only [Subtype.coe_mk, Equiv.apply_symm_apply]
  constructor
  · have hle : (sMax {c : β // c ≠ c0}).1 ≤ sMax β := le_sMax β _
    rw [← hmax] at hle
    exact lt_of_le_of_ne hle (sMax {c : β // c ≠ c0}).2
  · rw [hsymm]
    have hle : sMin α ≤ σ.symm (sMax {c : β // c ≠ c0}).1 := sMin_le α _
    have hne' : σ.symm (sMax {c : β // c ≠ c0}).1 ≠ sMin α := by
      intro hh
      have hx : (sMax {c : β // c ≠ c0}).1 = c0 := by
        rw [← Equiv.apply_symm_apply σ (sMax {c : β // c ≠ c0}).1, hh]
        exact hc.symm
      exact (sMax {c : β // c ≠ c0}).2 hx
    exact lt_of_le_of_ne hle (Ne.symm hne')

/-! #### The interior extras -/

section Interior
variable {hmin : c0 ≠ sMin β} {hmax : c0 ≠ sMax β}

lemma sPred_ne_sMin (hc : c0 = σ (sMin α)) (hmin : c0 ≠ sMin β) :
    σ.symm (sPred c0 hmin) ≠ sMin α := by
  intro h
  have h2 : sPred c0 hmin = c0 := by
    rw [← Equiv.apply_symm_apply σ (sPred c0 hmin), h]
    exact hc.symm
  exact absurd h2 (ne_of_lt (sPred_lt c0 hmin))

lemma sSucc_ne_sMin (hc : c0 = σ (sMin α)) (hmax : c0 ≠ sMax β) :
    σ.symm (sSucc c0 hmax) ≠ sMin α := by
  intro h
  have h2 : sSucc c0 hmax = c0 := by
    rw [← Equiv.apply_symm_apply σ (sSucc c0 hmax), h]
    exact hc.symm
  exact absurd h2 (ne_of_gt (sSucc_gt c0 hmax))

noncomputable def Apred (hc : c0 = σ (sMin α)) (hmin : c0 ≠ sMin β) : ColSlot σ :=
  Sum.inl ⟨sPred c0 hmin, sPred_ne_sMin hc hmin⟩

noncomputable def Asucc (hc : c0 = σ (sMin α)) (hmax : c0 ≠ sMax β) : ColSlot σ :=
  Sum.inl ⟨sSucc c0 hmax, sSucc_ne_sMin hc hmax⟩

lemma colOf_Apred (hc : c0 = σ (sMin α)) (hmin : c0 ≠ sMin β) :
    colOf σ (Apred (σ := σ) hc hmin) = sPred c0 hmin := rfl

lemma colOf_Asucc (hc : c0 = σ (sMin α)) (hmax : c0 ≠ sMax β) :
    colOf σ (Asucc (σ := σ) hc hmax) = sSucc c0 hmax := rfl

lemma Apred_ne_Asucc (hc : c0 = σ (sMin α)) (hmin : c0 ≠ sMin β) (hmax : c0 ≠ sMax β) :
    Apred (σ := σ) hc hmin ≠ Asucc (σ := σ) hc hmax := by
  intro h
  have h' := congrArg (colOf σ) h
  rw [colOf_Apred, colOf_Asucc] at h'
  have h1 : sPred c0 hmin < c0 := sPred_lt c0 hmin
  have h2 : c0 < sSucc c0 hmax := sSucc_gt c0 hmax
  rw [h'] at h1
  exact absurd h1 (not_lt.mpr (le_of_lt h2))

lemma Apred_mem_of_L {X : Finset (RowSlot σ)} {hc : c0 = σ (sMin α)} {hmin : c0 ≠ sMin β}
    (hL0 : σ (sMin α) ≠ sMin β)
    (hL : (Sum.inl (⟨sMin α, hL0⟩ : {r : α // σ r ≠ sMin β})) ∈ X) :
    Apred (σ := σ) hc hmin ∈ X.biUnion (nbrs σ) := by
  refine mem_biUnion_of_adj hL ?_
  simp only [Adj, Apred]
  constructor
  · rw [← hc]; exact sPred_lt c0 hmin
  · exact lt_of_le_of_ne (sMin_le α _) (Ne.symm (sPred_ne_sMin hc hmin))

lemma Asucc_mem_of_R {X : Finset (RowSlot σ)} {hc : c0 = σ (sMin α)} {hmax : c0 ≠ sMax β}
    (hR0 : σ (sMin α) ≠ sMax β)
    (hR : (Sum.inr (⟨sMin α, hR0⟩ : {r : α // σ r ≠ sMax β})) ∈ X) :
    Asucc (σ := σ) hc hmax ∈ X.biUnion (nbrs σ) := by
  refine mem_biUnion_of_adj hR ?_
  simp only [Adj, Asucc]
  constructor
  · rw [← hc]; exact sSucc_gt c0 hmax
  · exact lt_of_le_of_ne (sMin_le α _) (Ne.symm (sSucc_ne_sMin hc hmax))

end Interior

/-! #### The sub-board neighbourhood and non-membership in the image -/

lemma mem_N' {X : Finset (RowSlot σ)} {hc : c0 = σ (sMin α)}
    {y' : ColSlot (restrictEquiv σ (sMin α) c0 hc)} :
    y' ∈ (compSel σ (sMin α) c0 hc X).biUnion (nbrs (restrictEquiv σ (sMin α) c0 hc)) ↔
      ∃ (x : RowSlot σ) (hxX : x ∈ X) (hx : keep σ (sMin α) c0 x),
        Adj (restrictEquiv σ (sMin α) c0 hc) (compSlot σ (sMin α) c0 hc x hx) y' := by
  classical
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨x', hx', hadj⟩
    unfold compSel at hx'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hx'
    refine ⟨x.1, (Finset.mem_filter.mp x.2).1, (Finset.mem_filter.mp x.2).2, ?_⟩
    rwa [mem_nbrs] at hadj
  · rintro ⟨x, hxX, hx, hadj⟩
    refine ⟨compSlot σ (sMin α) c0 hc x hx, ?_, ?_⟩
    · unfold compSel
      exact Finset.mem_image.mpr ⟨⟨x, Finset.mem_filter.mpr ⟨hxX, hx⟩⟩, by simp, rfl⟩
    · rwa [mem_nbrs]

lemma Astar_not_mem_image {X : Finset (RowSlot σ)} {hc : c0 = σ (sMin α)}
    (hne : sMin α ≠ sMax α) :
    Astar (σ := σ) ∉ Finset.image (colSlotEmb (σ := σ) (c0 := c0) hc hne)
      ((compSel σ (sMin α) c0 hc X).biUnion (nbrs (restrictEquiv σ (sMin α) c0 hc))) := by
  intro h
  obtain ⟨y', -, hy'⟩ := Finset.mem_image.mp h
  cases y' with
  | inl c =>
    simp only [ColSlot, colSlotEmb, Astar] at hy'
    rw [Sum.inl.injEq] at hy'
    have hcol : c.1.1 = cstar (σ := σ) :=
      congrArg (fun z : {c : β // σ.symm c ≠ sMin α} => z.1) hy'
    have hsymm : ((restrictEquiv σ (sMin α) c0 hc).symm c.1).1 =
        (sMin {r : α // r ≠ sMin α}).1 := by
      rw [show ((restrictEquiv σ (sMin α) c0 hc).symm c.1).1 = σ.symm c.1.1 from rfl, hcol]
      exact symm_cstar
    exact c.2 (Subtype.ext hsymm)
  | inr c =>
    simp only [ColSlot, colSlotEmb, Astar] at hy'
    exact absurd hy' (by simp)

lemma Bc0_not_mem_image {X : Finset (RowSlot σ)} {hc : c0 = σ (sMin α)}
    (hne : sMin α ≠ sMax α) :
    Bc0 (σ := σ) hc hne ∉ Finset.image (colSlotEmb (σ := σ) (c0 := c0) hc hne)
      ((compSel σ (sMin α) c0 hc X).biUnion (nbrs (restrictEquiv σ (sMin α) c0 hc))) := by
  intro h
  obtain ⟨y', -, hy'⟩ := Finset.mem_image.mp h
  cases y' with
  | inl c =>
    simp only [ColSlot, colSlotEmb, Bc0] at hy'
    exact absurd hy' (by simp)
  | inr c =>
    simp only [ColSlot, colSlotEmb, Bc0] at hy'
    rw [Sum.inr.injEq] at hy'
    have hcol : c.1.1 = c0 :=
      congrArg (fun z : {c : β // σ.symm c ≠ sMax α} => z.1) hy'
    exact c.1.2 hcol

/-- The predecessor lemma: an uncovered `B_{c0}` forces `A_{pred c0}` outside the image. -/
lemma Apred_not_mem_image {X : Finset (RowSlot σ)} {hc : c0 = σ (sMin α)}
    (hne : sMin α ≠ sMax α) (hmin : c0 ≠ sMin β)
    (hL0 : σ (sMin α) ≠ sMin β)
    (hL : (Sum.inl (⟨sMin α, hL0⟩ : {r : α // σ r ≠ sMin β})) ∈ X)
    (hB : Bc0 (σ := σ) hc hne ∉ X.biUnion (nbrs σ)) :
    Apred (σ := σ) hc hmin ∉ Finset.image (colSlotEmb (σ := σ) (c0 := c0) hc hne)
      ((compSel σ (sMin α) c0 hc X).biUnion (nbrs (restrictEquiv σ (sMin α) c0 hc))) := by
  intro hmem
  obtain ⟨y', hy'N', hy'eq⟩ := Finset.mem_image.mp hmem
  cases y' with
  | inr c =>
    simp only [ColSlot, colSlotEmb, Apred] at hy'eq
    exact absurd hy'eq (by simp)
  | inl c =>
    simp only [ColSlot, colSlotEmb, Apred] at hy'eq
    rw [Sum.inl.injEq] at hy'eq
    have hcol : c.1.1 = sPred c0 hmin :=
      congrArg (fun z : {c : β // σ.symm c ≠ sMin α} => z.1) hy'eq
    have hyw := (mem_N' (σ := σ) (c0 := c0) (hc := hc) (X := X)).mp hy'N'
    obtain ⟨x, hxX, hxkeep, hadj⟩ := hyw
    have hadj' : Adj σ x (colSlotEmb (σ := σ) (c0 := c0) hc hne (Sum.inl c)) :=
      adj_compSlot_emb (σ := σ) (c0 := c0) hc hne hxkeep hadj
    simp only [colSlotEmb] at hadj'
    cases x with
    | inl r =>
      rw [adj_inl_inl] at hadj'
      rw [hcol] at hadj'
      obtain ⟨h1, h2⟩ := hadj'
      have hrm : r.1 ≠ sMin α := ((keep_inl (σ := σ) (c0 := c0) r.1 r.2).mp hxkeep).1
      have hsymm : σ.symm c0 = sMin α := by rw [hc, Equiv.symm_apply_apply]
      by_cases hlt : c0 < σ r.1
      · exact hB (mem_biUnion_of_adj hxX (by
          simp only [Bc0]
          rw [adj_inl_inr]
          exact ⟨hlt, by
            rw [hsymm]
            exact lt_of_le_of_ne (sMin_le α _) (Ne.symm hrm)⟩))
      · have hle : σ r.1 ≤ c0 := le_of_not_gt hlt
        have hne2 : σ r.1 ≠ c0 := by
          intro hh
          exact hrm (σ.injective (hh.trans hc))
        have hlt2 : σ r.1 < c0 := lt_of_le_of_ne hle hne2
        exact absurd h1 (not_lt.mpr (le_sPred c0 hmin hlt2))
    | inr r =>
      rw [adj_inr_inl] at hadj'
      rw [hcol] at hadj'
      obtain ⟨h1, h2⟩ := hadj'
      have hrm : r.1 ≠ sMin α := ((keep_inr (σ := σ) (c0 := c0) r.1 r.2).mp hxkeep).1
      have hsymm : σ.symm c0 = sMin α := by rw [hc, Equiv.symm_apply_apply]
      exact hB (mem_biUnion_of_adj hxX (by
        simp only [Bc0]
        rw [adj_inr_inr]
        exact ⟨lt_trans h1 (sPred_lt c0 hmin), by
          rw [hsymm]
          exact lt_of_le_of_ne (sMin_le α _) (Ne.symm hrm)⟩))

/-- The successor lemma: an uncovered `B_{c0}` forces `A_{succ c0}` outside the image. -/
lemma Asucc_not_mem_image {X : Finset (RowSlot σ)} {hc : c0 = σ (sMin α)}
    (hne : sMin α ≠ sMax α) (hmax : c0 ≠ sMax β)
    (hR0 : σ (sMin α) ≠ sMax β)
    (hR : (Sum.inr (⟨sMin α, hR0⟩ : {r : α // σ r ≠ sMax β})) ∈ X)
    (hB : Bc0 (σ := σ) hc hne ∉ X.biUnion (nbrs σ)) :
    Asucc (σ := σ) hc hmax ∉ Finset.image (colSlotEmb (σ := σ) (c0 := c0) hc hne)
      ((compSel σ (sMin α) c0 hc X).biUnion (nbrs (restrictEquiv σ (sMin α) c0 hc))) := by
  intro hmem
  obtain ⟨y', hy'N', hy'eq⟩ := Finset.mem_image.mp hmem
  cases y' with
  | inr c =>
    simp only [ColSlot, colSlotEmb, Asucc] at hy'eq
    exact absurd hy'eq (by simp)
  | inl c =>
    simp only [ColSlot, colSlotEmb, Asucc] at hy'eq
    rw [Sum.inl.injEq] at hy'eq
    have hcol : c.1.1 = sSucc c0 hmax :=
      congrArg (fun z : {c : β // σ.symm c ≠ sMin α} => z.1) hy'eq
    have hyw := (mem_N' (σ := σ) (c0 := c0) (hc := hc) (X := X)).mp hy'N'
    obtain ⟨x, hxX, hxkeep, hadj⟩ := hyw
    have hadj' : Adj σ x (colSlotEmb (σ := σ) (c0 := c0) hc hne (Sum.inl c)) :=
      adj_compSlot_emb (σ := σ) (c0 := c0) hc hne hxkeep hadj
    simp only [colSlotEmb] at hadj'
    cases x with
    | inl r =>
      rw [adj_inl_inl] at hadj'
      rw [hcol] at hadj'
      obtain ⟨h1, h2⟩ := hadj'
      have hrm : r.1 ≠ sMin α := ((keep_inl (σ := σ) (c0 := c0) r.1 r.2).mp hxkeep).1
      have hsymm : σ.symm c0 = sMin α := by rw [hc, Equiv.symm_apply_apply]
      exact hB (mem_biUnion_of_adj hxX (by
        simp only [Bc0]
        rw [adj_inl_inr]
        exact ⟨lt_trans (sSucc_gt c0 hmax) h1, by
          rw [hsymm]
          exact lt_of_le_of_ne (sMin_le α _) (Ne.symm hrm)⟩))
    | inr r =>
      rw [adj_inr_inl] at hadj'
      rw [hcol] at hadj'
      obtain ⟨h1, h2⟩ := hadj'
      have hrm : r.1 ≠ sMin α := ((keep_inr (σ := σ) (c0 := c0) r.1 r.2).mp hxkeep).1
      have hsymm : σ.symm c0 = sMin α := by rw [hc, Equiv.symm_apply_apply]
      by_cases hlt : σ r.1 < c0
      · exact hB (mem_biUnion_of_adj hxX (by
          simp only [Bc0]
          rw [adj_inr_inr]
          exact ⟨hlt, by
            rw [hsymm]
            exact lt_of_le_of_ne (sMin_le α _) (Ne.symm hrm)⟩))
      · have hle : c0 ≤ σ r.1 := le_of_not_gt hlt
        have hne2 : σ r.1 ≠ c0 := by
          intro hh
          exact hrm (σ.injective (hh.trans hc))
        have hlt2 : c0 < σ r.1 := lt_of_le_of_ne hle (Ne.symm hne2)
        exact absurd h1 (not_lt.mpr (sSucc_le c0 hmax hlt2))

end Extras

/-! ### The deletion step and the induction -/

section HallStep
variable {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
  [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
variable {σ : α ≃ β} {c0 : β}
variable [Nonempty {r : α // r ≠ sMin α}] [Nonempty {c : β // c ≠ c0}]

lemma card_le_of_step (hc : c0 = σ (sMin α)) (hne : sMin α ≠ sMax α)
    (hneβ : sMin β ≠ sMax β) (X : Finset (RowSlot σ))
    (hIH : ∀ X' : Finset (RowSlot (restrictEquiv σ (sMin α) c0 hc)),
      X'.card ≤ (X'.biUnion (nbrs (restrictEquiv σ (sMin α) c0 hc))).card) :
    X.card ≤ (X.biUnion (nbrs σ)).card := by
  classical
  set K := keepSet σ (sMin α) c0 X with hK
  set N := X.biUnion (nbrs σ) with hN
  set N' := (compSel σ (sMin α) c0 hc X).biUnion
    (nbrs (restrictEquiv σ (sMin α) c0 hc)) with hN'
  have hcomp : (compSel σ (sMin α) c0 hc X).card = K.card :=
    compSel_card (σ := σ) (m0 := sMin α) (c0 := c0) hc X
  have hIH' : (compSel σ (sMin α) c0 hc X).card ≤ N'.card := hIH _
  have hKsub : K ⊆ X := by rw [hK]; exact Finset.filter_subset _ _
  have hsplit : X.card = (X \ K).card + K.card := (Finset.card_sdiff_add_card_eq_card hKsub).symm
  have himg_sub : Finset.image (colSlotEmb (σ := σ) (c0 := c0) hc hne) N' ⊆ N := by
    intro y hy
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    have hyw := (mem_N' (σ := σ) (c0 := c0) (hc := hc) (X := X)).mp hy'
    obtain ⟨x, hxX, hxkeep, hadj⟩ := hyw
    exact mem_biUnion_of_adj hxX (adj_compSlot_emb (σ := σ) (c0 := c0) hc hne hxkeep hadj)
  have finish : ∀ (φ : RowSlot σ → ColSlot σ),
      (∀ x ∈ X \ K, φ x ∈ N) →
      (∀ x ∈ X \ K, φ x ∉ Finset.image (colSlotEmb (σ := σ) (c0 := c0) hc hne) N') →
      (∀ x ∈ X \ K, ∀ y ∈ X \ K, φ x = φ y → x = y) →
      X.card ≤ N.card := by
    intro φ hsub himg hinj
    have hinjOn : Set.InjOn φ ↑(X \ K) := by
      intro x hx y hy hxy
      exact hinj x hx y hy hxy
    have hcard_image : (Finset.image φ (X \ K)).card = (X \ K).card :=
      Finset.card_image_of_injOn hinjOn
    have hdisj : Disjoint (Finset.image (colSlotEmb (σ := σ) (c0 := c0) hc hne) N')
        (Finset.image φ (X \ K)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy2
      exact himg x hx hy1
    have hunion_sub : Finset.image (colSlotEmb (σ := σ) (c0 := c0) hc hne) N' ∪
        Finset.image φ (X \ K) ⊆ N := by
      intro y hy
      rcases Finset.mem_union.mp hy with h | h
      · exact himg_sub h
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        exact hsub x hx
    have hNcard : N'.card + (X \ K).card ≤ N.card := by
      have h := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj, hcard_image,
          Finset.card_image_of_injective _ (colSlotEmb_inj (σ := σ) (c0 := c0) hc hne)] at h
      exact h
    omega
  by_cases hmin : c0 = sMin β
  · -- Case A: c0 is the least column
    have hR0 : σ (sMin α) ≠ sMax β := by
      rw [← hc, hmin]; exact hneβ
    have hr2 : σ (σ.symm (sMin {c : β // c ≠ c0}).1) ≠ sMin β := by
      rw [Equiv.apply_symm_apply]
      intro h
      exact (sMin {c : β // c ≠ c0}).2 (h.trans hmin.symm)
    let xR : RowSlot σ := Sum.inr ⟨sMin α, hR0⟩
    let xL : RowSlot σ := Sum.inl ⟨σ.symm (sMin {c : β // c ≠ c0}).1, hr2⟩
    have hcases : ∀ x ∈ X \ K, x = xR ∨ x = xL := by
      intro x hx
      have hxX : x ∈ X := (Finset.mem_sdiff.mp hx).1
      have hxK : x ∉ K := (Finset.mem_sdiff.mp hx).2
      have hnk : ¬ keep σ (sMin α) c0 x := by
        intro hk
        exact hxK (by rw [hK]; exact Finset.mem_filter.mpr ⟨hxX, hk⟩)
      cases x with
      | inl r =>
        rcases (not_keep_inl (σ := σ) (c0 := c0) r.2).mp hnk with hr | ⟨-, hval⟩
        · exfalso
          exact r.2 (by rw [hr, ← hc]; exact hmin)
        · refine Or.inr ?_
          have hrr : r.1 = σ.symm (sMin {c : β // c ≠ c0}).1 := by
            apply σ.injective
            rw [hval, Equiv.apply_symm_apply]
          exact rowSlot_inl_congr hrr r.2 hr2
      | inr r =>
        rcases (not_keep_inr (σ := σ) (c0 := c0) r.2).mp hnk with hr | ⟨hmax', -⟩
        · refine Or.inl ?_
          exact rowSlot_inr_congr hr r.2 hR0
        · exfalso
          exact hneβ (hmax'.symm.trans hmin).symm
    let φ : RowSlot σ → ColSlot σ := fun x =>
      if x = xR then Astar (σ := σ) else Bc0 (σ := σ) hc hne
    refine finish φ ?_ ?_ ?_
    · intro x hx
      rcases hcases x hx with rfl | rfl
      · have hxX : xR ∈ X := (Finset.mem_sdiff.mp hx).1
        have hlt : c0 < cstar (σ := σ) :=
          lt_of_le_of_ne (by rw [hmin]; exact sMin_le β _) (Ne.symm (cstar_ne_c0 hc))
        have hφ : φ xR = Astar (σ := σ) := by simp [φ]
        rw [hφ]
        exact Astar_mem_of_R (σ := σ) (c0 := c0) (hc := hc) hR0 hxX hlt
      · have hxX : xL ∈ X := (Finset.mem_sdiff.mp hx).1
        have hφ : φ xL = Bc0 (σ := σ) hc hne := by simp [φ]
        rw [hφ]
        exact Bc0_mem_of_L_r2 (σ := σ) (c0 := c0) (X := X) (hc := hc) hne hmin hxX
    · intro x hx
      rcases hcases x hx with rfl | rfl
      · have hφ : φ xR = Astar (σ := σ) := by simp [φ]
        rw [hφ]
        exact Astar_not_mem_image (σ := σ) (c0 := c0) (hc := hc) hne (X := X)
      · have hφ : φ xL = Bc0 (σ := σ) hc hne := by simp [φ]
        rw [hφ]
        exact Bc0_not_mem_image (σ := σ) (c0 := c0) (hc := hc) hne (X := X)
    · intro x hx y hy hxy
      rcases hcases x hx with rfl | rfl <;> rcases hcases y hy with rfl | rfl
      · rfl
      · exfalso
        have h1 : φ xR = Astar (σ := σ) := by simp [φ]
        have h2 : φ xL = Bc0 (σ := σ) hc hne := by simp [φ]
        rw [h1, h2] at hxy
        exact Astar_ne_Bc0 hc hne hxy
      · exfalso
        have h1 : φ xR = Astar (σ := σ) := by simp [φ]
        have h2 : φ xL = Bc0 (σ := σ) hc hne := by simp [φ]
        rw [h1, h2] at hxy
        exact Bc0_ne_Astar hc hne hxy
      · rfl
  · by_cases hmax : c0 = sMax β
    · -- Case B: c0 is the greatest column
      have hL0 : σ (sMin α) ≠ sMin β := by
        rw [← hc, hmax]; exact hneβ.symm
      have hr2 : σ (σ.symm (sMax {c : β // c ≠ c0}).1) ≠ sMax β := by
        rw [Equiv.apply_symm_apply]
        intro h
        exact (sMax {c : β // c ≠ c0}).2 (h.trans hmax.symm)
      let xL : RowSlot σ := Sum.inl ⟨sMin α, hL0⟩
      let xR2 : RowSlot σ := Sum.inr ⟨σ.symm (sMax {c : β // c ≠ c0}).1, hr2⟩
      have hcases : ∀ x ∈ X \ K, x = xL ∨ x = xR2 := by
        intro x hx
        have hxX : x ∈ X := (Finset.mem_sdiff.mp hx).1
        have hxK : x ∉ K := (Finset.mem_sdiff.mp hx).2
        have hnk : ¬ keep σ (sMin α) c0 x := by
          intro hk
          exact hxK (by rw [hK]; exact Finset.mem_filter.mpr ⟨hxX, hk⟩)
        cases x with
        | inl r =>
          rcases (not_keep_inl (σ := σ) (c0 := c0) r.2).mp hnk with hr | ⟨hmin', -⟩
          · refine Or.inl ?_
            exact rowSlot_inl_congr hr r.2 hL0
          · exfalso
            exact hmin hmin'
        | inr r =>
          rcases (not_keep_inr (σ := σ) (c0 := c0) r.2).mp hnk with hr | ⟨-, hval⟩
          · exfalso
            exact r.2 (by rw [hr, ← hc]; exact hmax)
          · refine Or.inr ?_
            have hrr : r.1 = σ.symm (sMax {c : β // c ≠ c0}).1 := by
              apply σ.injective
              rw [hval, Equiv.apply_symm_apply]
            exact rowSlot_inr_congr hrr r.2 hr2
      let φ : RowSlot σ → ColSlot σ := fun x =>
        if x = xL then Astar (σ := σ) else Bc0 (σ := σ) hc hne
      refine finish φ ?_ ?_ ?_
      · intro x hx
        rcases hcases x hx with rfl | rfl
        · have hxX : xL ∈ X := (Finset.mem_sdiff.mp hx).1
          have hlt : cstar (σ := σ) < c0 :=
            lt_of_le_of_ne (by rw [hmax]; exact le_sMax β _) (cstar_ne_c0 hc)
          have hφ : φ xL = Astar (σ := σ) := by simp [φ]
          rw [hφ]
          exact Astar_mem_of_L (σ := σ) (c0 := c0) (hc := hc) hL0 hxX hlt
        · have hxX : xR2 ∈ X := (Finset.mem_sdiff.mp hx).1
          have hφ : φ xR2 = Bc0 (σ := σ) hc hne := by simp [φ]
          rw [hφ]
          exact Bc0_mem_of_R_r2 (σ := σ) (c0 := c0) (X := X) (hc := hc) hne hmax hxX
      · intro x hx
        rcases hcases x hx with rfl | rfl
        · have hφ : φ xL = Astar (σ := σ) := by simp [φ]
          rw [hφ]
          exact Astar_not_mem_image (σ := σ) (c0 := c0) (hc := hc) hne (X := X)
        · have hφ : φ xR2 = Bc0 (σ := σ) hc hne := by simp [φ]
          rw [hφ]
          exact Bc0_not_mem_image (σ := σ) (c0 := c0) (hc := hc) hne (X := X)
      · intro x hx y hy hxy
        rcases hcases x hx with rfl | rfl <;> rcases hcases y hy with rfl | rfl
        · rfl
        · exfalso
          have h1 : φ xL = Astar (σ := σ) := by simp [φ]
          have h2 : φ xR2 = Bc0 (σ := σ) hc hne := by simp [φ]
          rw [h1, h2] at hxy
          exact Astar_ne_Bc0 hc hne hxy
        · exfalso
          have h1 : φ xL = Astar (σ := σ) := by simp [φ]
          have h2 : φ xR2 = Bc0 (σ := σ) hc hne := by simp [φ]
          rw [h1, h2] at hxy
          exact Bc0_ne_Astar hc hne hxy
        · rfl
    · -- Case C: c0 is an interior column
      have hL0 : σ (sMin α) ≠ sMin β := by rw [← hc]; exact hmin
      have hR0 : σ (sMin α) ≠ sMax β := by rw [← hc]; exact hmax
      let xL : RowSlot σ := Sum.inl ⟨sMin α, hL0⟩
      let xR : RowSlot σ := Sum.inr ⟨sMin α, hR0⟩
      have hcases : ∀ x ∈ X \ K, x = xL ∨ x = xR := by
        intro x hx
        have hxX : x ∈ X := (Finset.mem_sdiff.mp hx).1
        have hxK : x ∉ K := (Finset.mem_sdiff.mp hx).2
        have hnk : ¬ keep σ (sMin α) c0 x := by
          intro hk
          exact hxK (by rw [hK]; exact Finset.mem_filter.mpr ⟨hxX, hk⟩)
        cases x with
        | inl r =>
          rcases (not_keep_inl (σ := σ) (c0 := c0) r.2).mp hnk with hr | ⟨hmin', -⟩
          · refine Or.inl ?_
            exact rowSlot_inl_congr hr r.2 hL0
          · exfalso
            exact hmin hmin'
        | inr r =>
          rcases (not_keep_inr (σ := σ) (c0 := c0) r.2).mp hnk with hr | ⟨hmax', -⟩
          · refine Or.inr ?_
            exact rowSlot_inr_congr hr r.2 hR0
          · exfalso
            exact hmax hmax'
      let φ : RowSlot σ → ColSlot σ := fun x =>
        if x = xL then
          (if Bc0 (σ := σ) hc hne ∈ N then Bc0 (σ := σ) hc hne
           else Apred (σ := σ) hc hmin)
        else
          (if Bc0 (σ := σ) hc hne ∈ N then
             (if xL ∈ X then Astar (σ := σ) else Bc0 (σ := σ) hc hne)
           else Asucc (σ := σ) hc hmax)
      refine finish φ ?_ ?_ ?_
      · intro x hx
        rcases hcases x hx with rfl | rfl
        · have hxX : xL ∈ X := (Finset.mem_sdiff.mp hx).1
          by_cases hB : Bc0 (σ := σ) hc hne ∈ N
          · have hφ : φ xL = Bc0 (σ := σ) hc hne := by simp [φ, hB]
            rw [hφ]; exact hB
          · have hAp := Apred_mem_of_L (σ := σ) (c0 := c0) (X := X) (hc := hc)
              (hmin := hmin) hL0 hxX
            have hφ : φ xL = Apred (σ := σ) hc hmin := by simp [φ, hB]
            rw [hφ]; exact hAp
        · have hxX : xR ∈ X := (Finset.mem_sdiff.mp hx).1
          by_cases hB : Bc0 (σ := σ) hc hne ∈ N
          · by_cases hL : xL ∈ X
            · have hA : Astar (σ := σ) ∈ N := by
                by_cases hlt : cstar (σ := σ) < c0
                · exact Astar_mem_of_L (σ := σ) (c0 := c0) (hc := hc) hL0 hL hlt
                · have hgt : c0 < cstar (σ := σ) :=
                    lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (cstar_ne_c0 hc))
                  exact Astar_mem_of_R (σ := σ) (c0 := c0) (hc := hc) hR0 hxX hgt
              have hφ : φ xR = Astar (σ := σ) := by simp [φ, hB, hL]
              rw [hφ]; exact hA
            · have hφ : φ xR = Bc0 (σ := σ) hc hne := by simp [φ, hB, hL]
              rw [hφ]; exact hB
          · have hAs := Asucc_mem_of_R (σ := σ) (c0 := c0) (X := X) (hc := hc)
              (hmax := hmax) hR0 hxX
            have hφ : φ xR = Asucc (σ := σ) hc hmax := by simp [φ, hB]
            rw [hφ]; exact hAs
      · intro x hx
        rcases hcases x hx with rfl | rfl
        · have hxX : xL ∈ X := (Finset.mem_sdiff.mp hx).1
          by_cases hB : Bc0 (σ := σ) hc hne ∈ N
          · have hφ : φ xL = Bc0 (σ := σ) hc hne := by simp [φ, hB]
            rw [hφ]
            exact Bc0_not_mem_image (σ := σ) (c0 := c0) (hc := hc) hne (X := X)
          · have hAp := Apred_not_mem_image (σ := σ) (c0 := c0) (X := X) (hc := hc)
              hne hmin hL0 hxX hB
            have hφ : φ xL = Apred (σ := σ) hc hmin := by simp [φ, hB]
            rw [hφ]; exact hAp
        · have hxX : xR ∈ X := (Finset.mem_sdiff.mp hx).1
          by_cases hB : Bc0 (σ := σ) hc hne ∈ N
          · by_cases hL : xL ∈ X
            · have hφ : φ xR = Astar (σ := σ) := by simp [φ, hB, hL]
              rw [hφ]
              exact Astar_not_mem_image (σ := σ) (c0 := c0) (hc := hc) hne (X := X)
            · have hφ : φ xR = Bc0 (σ := σ) hc hne := by simp [φ, hB, hL]
              rw [hφ]
              exact Bc0_not_mem_image (σ := σ) (c0 := c0) (hc := hc) hne (X := X)
          · have hAs := Asucc_not_mem_image (σ := σ) (c0 := c0) (X := X) (hc := hc)
              hne hmax hR0 hxX hB
            have hφ : φ xR = Asucc (σ := σ) hc hmax := by simp [φ, hB]
            rw [hφ]; exact hAs
      · intro x hx y hy hxy
        rcases hcases x hx with hx1 | hx1
        · rcases hcases y hy with hy1 | hy1
          · rw [hx1, hy1]
          · exfalso
            have hxL : xL ∈ X := by
              have h := (Finset.mem_sdiff.mp hx).1
              rwa [hx1] at h
            by_cases hB : Bc0 (σ := σ) hc hne ∈ N
            · have h1 : φ x = Bc0 (σ := σ) hc hne := by rw [hx1]; simp [φ, hB]
              have h2 : φ y = Astar (σ := σ) := by rw [hy1]; simp [φ, hB, hxL]
              rw [h1, h2] at hxy
              exact Bc0_ne_Astar hc hne hxy
            · have h1 : φ x = Apred (σ := σ) hc hmin := by rw [hx1]; simp [φ, hB]
              have h2 : φ y = Asucc (σ := σ) hc hmax := by rw [hy1]; simp [φ, hB]
              rw [h1, h2] at hxy
              exact Apred_ne_Asucc hc hmin hmax hxy
        · rcases hcases y hy with hy1 | hy1
          · exfalso
            have hxL : xL ∈ X := by
              have h := (Finset.mem_sdiff.mp hy).1
              rwa [hy1] at h
            by_cases hB : Bc0 (σ := σ) hc hne ∈ N
            · have h1 : φ x = Astar (σ := σ) := by rw [hx1]; simp [φ, hB, hxL]
              have h2 : φ y = Bc0 (σ := σ) hc hne := by rw [hy1]; simp [φ, hB]
              rw [h1, h2] at hxy
              exact Astar_ne_Bc0 hc hne hxy
            · have h1 : φ x = Asucc (σ := σ) hc hmax := by rw [hx1]; simp [φ, hB]
              have h2 : φ y = Apred (σ := σ) hc hmin := by rw [hy1]; simp [φ, hB]
              rw [h1, h2] at hxy
              exact Apred_ne_Asucc hc hmin hmax hxy.symm
          · rw [hx1, hy1]

end HallStep

/-! ### Hall's condition for the slot graph -/

theorem hall_cond_all : ∀ n : ℕ,
    ∀ (α β : Type*) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
      [LinearOrder α] [LinearOrder β] [DecidableEq α] [DecidableEq β],
      Fintype.card α = n → Fintype.card β = n →
      ∀ (σ : α ≃ β) (X : Finset (RowSlot σ)), X.card ≤ (X.biUnion (nbrs σ)).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro α β _ _ _ _ _ _ _ _ hα hβ σ X
    classical
    by_cases hn : n ≤ 1
    · have hcard : Fintype.card (RowSlot σ) = Fintype.card α + Fintype.card β - 2 :=
        card_rowSlot σ
      have hX0 : X.card = 0 := by
        have h := Finset.card_le_univ X
        rw [hcard, hα, hβ] at h
        omega
      rw [hX0]
      exact Nat.zero_le _
    · have hn2 : 2 ≤ n := by omega
      have hne : sMin α ≠ sMax α := by
        apply sMin_ne_sMax_of_two_le
        rw [hα]; exact hn2
      have hneβ : sMin β ≠ sMax β := by
        apply sMin_ne_sMax_of_two_le
        rw [hβ]; exact hn2
      haveI hα' : Nonempty {r : α // r ≠ sMin α} :=
        Fintype.card_pos_iff.mp (by rw [card_subtype_ne (a := sMin α), hα]; omega)
      haveI hβ' : Nonempty {c : β // c ≠ σ (sMin α)} :=
        Fintype.card_pos_iff.mp (by rw [card_subtype_ne (a := σ (sMin α)), hβ]; omega)
      exact card_le_of_step (σ := σ) (c0 := σ (sMin α)) rfl hne hneβ X (by
        intro X'
        exact ih (n - 1) (by omega) {r : α // r ≠ sMin α} {c : β // c ≠ σ (sMin α)}
          (by rw [card_subtype_ne (a := sMin α), hα])
          (by rw [card_subtype_ne (a := σ (sMin α)), hβ])
          (restrictEquiv σ (sMin α) (σ (sMin α)) rfl) X')

end Submission.Obl.FoolingTight__degree_exists