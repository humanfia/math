import Submission.Lib.RectangularDiagrams

/-! A block of columns moves a whole ordered set of strands, one strand at a
time, from one frame of rows to the following frame. -/

namespace Submission.Obl.Piccirillo__gridReadingRealizesWord

open Submission.Lib.RectangularDiagrams
set_option backward.isDefEq.respectTransparency false

variable {n k : ℕ}

structure Pages (n k : ℕ) where
  pos : 0 < n
  offset : Equiv.Perm (Fin (k + 2))
  strands : Fin (k + 2) → Equiv.Perm (Fin n)

namespace Pages

abbrev Time (k : ℕ) := Fin (k + 2)
abbrev Cell (n k : ℕ) := Fin ((k + 2) * n)

def col : Time k × Fin n ≃ Cell n k := finProdFinEquiv

private theorem pair_lt {m l : ℕ} (i i' : Fin m) (j j' : Fin l) :
    finProdFinEquiv (i, j) < finProdFinEquiv (i', j') ↔ i < i' ∨ i = i' ∧ j < j' := by
  change j.val + l * i.val < j'.val + l * i'.val ↔ _
  have h₁ (h : i < i') : l * (i.val + 1) ≤ l * i'.val :=
    Nat.mul_le_mul_left _ h
  have h₂ (h : i' < i) : l * (i'.val + 1) ≤ l * i.val :=
    Nat.mul_le_mul_left _ h
  rcases lt_trichotomy i i' with h | rfl | h
  · have := h₁ h
    simp only [Nat.mul_add, Nat.mul_one] at this
    simp [h, show j.val + l * i.val < j'.val + l * i'.val by omega]
  · simp only [lt_self_iff_false, true_and, false_or, Nat.add_lt_add_iff_right]
    rfl
  · have := h₂ h
    simp only [Nat.mul_add, Nat.mul_one] at this
    simp [h.ne', h.not_gt, show ¬j.val + l * i.val < j'.val + l * i'.val by omega]

theorem col_lt (t u : Time k) (r s : Fin n) :
    col (t,r) < col (u,s) ↔ t < u ∨ t = u ∧ r < s := pair_lt ..

variable (P : Pages n k)

/-- Row order is first by strand position, then by the offset assigned to the frame. -/
def row : Time k × Fin n ≃ Cell n k :=
  (P.offset.prodCongr (Equiv.refl _)).trans <| (Equiv.prodComm _ _).trans <|
    finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))

theorem row_lt (t u : Time k) (r s : Fin n) :
    P.row (t,r) < P.row (u,s) ↔ r < s ∨ r = s ∧ P.offset t < P.offset u :=
  pair_lt ..

abbrev next (t : Time k) := finRotate (k+2) t
abbrev prev (t : Time k) := (finRotate (k+2)).symm t

private theorem next_ne (t : Time k) : next t ≠ t := by
  intro h
  have he := congrArg Fin.val h
  change (finRotate (k+2) t).val = t.val at he
  rw [coe_finRotate] at he
  split at he
  · subst t
    simp at he
  · omega

def transition : Equiv.Perm (Time k × Fin n) where
  toFun p := (next p.1, P.strands p.1 p.2)
  invFun q := (prev q.1, (P.strands (prev q.1)).symm q.2)
  left_inv := by rintro ⟨t,r⟩; simp [next, prev, -finRotate_apply, -finRotate_symm_apply]
  right_inv := by rintro ⟨t,r⟩; simp [next, prev, -finRotate_apply, -finRotate_symm_apply]

abbrev grid : Grid where
  size := ⟨(k+2)*n, Nat.mul_pos (by omega) P.pos⟩
  xRow := col.symm.trans (P.transition.trans P.row)
  oRow := col.symm.trans P.row
  separate := by
    intro c h
    obtain ⟨⟨t,r⟩,rfl⟩ := col.surjective c
    change P.row (P.transition (col.symm (col (t,r)))) = P.row (col.symm (col (t,r))) at h
    rw [Equiv.symm_apply_apply] at h
    exact (next_ne t) (congrArg Prod.fst (P.row.injective h))

theorem x_col (t : Time k) (r : Fin n) :
    P.grid.xRow (col (t,r)) = P.row (next t, P.strands t r) := by
  change P.row (P.transition (col.symm (col (t,r)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem o_col (t : Time k) (r : Fin n) :
    P.grid.oRow (col (t,r)) = P.row (t,r) := by
  change P.row (col.symm (col (t,r))) = _
  rw [Equiv.symm_apply_apply]

private theorem prev_next (t : Time k) : prev (next t) = t :=
  (finRotate _).symm_apply_apply _

private theorem next_prev (t : Time k) : next (prev t) = t :=
  (finRotate _).apply_symm_apply _

private theorem prev_ne (t : Time k) : prev t ≠ t := by
  intro h
  exact next_ne t ((congrArg next h).symm.trans (next_prev t))

private theorem active_iff (t : Time k) (r : Fin n) (c : Cell n k) :
    P.row (t,r) ∈ P.grid.active c.val ↔
      let x := col (prev t, (P.strands (prev t)).symm r)
      let o := col (t,r)
      if x < o then x < c ∧ c ≤ o else x < c ∨ c ≤ o := by
  have hx : P.grid.xRow.symm (P.row (t,r)) =
      col (prev t, (P.strands (prev t)).symm r) := by
    apply P.grid.xRow.symm_apply_eq.mpr
    rw [P.x_col, next_prev, Equiv.apply_symm_apply]
  have ho := P.grid.oRow.symm_apply_eq.mpr (P.o_col t r).symm
  simp only [Grid.active, Finset.mem_filter, Finset.mem_univ, true_and, hx, ho]
  rfl

theorem index_grid : P.grid.index = n := by
  classical
  let z : Fin n := ⟨0,P.pos⟩
  have hz : (col ((0 : Time k),z)).val = 0 := by simp [col, z]
  have act : P.grid.active 0 = Finset.univ.image (fun r : Fin n => P.row (0,r)) := by
    ext a
    obtain ⟨⟨t,r⟩,rfl⟩ := P.row.surjective a
    rw [← hz, P.active_iff]
    dsimp only
    by_cases h : t = 0
    · subst t
      have lt : ¬ col (prev (0 : Time k), (P.strands (prev 0)).symm r) < col (0,r) := by
        rw [col_lt]
        simp
      have le : col ((0 : Time k),z) ≤ col (0,r) := by
        change (col ((0 : Time k),z)).val ≤ _
        rw [hz]
        exact Nat.zero_le _
      rw [ite_eq_right lt]
      exact iff_of_true (Or.inr le) (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩)
    · have lt : col (prev t, (P.strands (prev t)).symm r) < col (t,r) := by
        rw [col_lt]
        exact Or.inl ((finRotate_symm_lt_iff_ne_zero t).mpr h)
      have no : ¬ col (prev t, (P.strands (prev t)).symm r) < col (0,z) := by
        change ¬ _ < (col ((0 : Time k),z)).val
        rw [hz]
        exact Nat.not_lt_zero _
      rw [ite_eq_left lt]
      apply iff_of_false (fun e => no e.1)
      intro he
      obtain ⟨a, _, eq⟩ := Finset.mem_image.mp he
      exact h (congrArg Prod.fst (P.row.injective eq)).symm
  unfold Grid.index
  rw [act, Finset.card_image_of_injective]
  · simp
  · intro a b e
    exact congrArg Prod.snd (P.row.injective e)

/-- At the column indexed by j, earlier strands have reached the new frame
and the others still occupy their source rows. -/
def live (t : Time k) (j r : Fin n) : Cell n k :=
  if r < j then P.row (next t, P.strands t r) else P.row (t,r)

theorem live_injective (t : Time k) (j : Fin n) : Function.Injective (P.live t j) := by
  intro r s h
  unfold live at h
  split at h <;> split at h <;>
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, true_and, next_ne, (next_ne t).symm,
      false_and] at h <;> simp_all

theorem live_active (t : Time k) (j : Fin n) :
    P.grid.active (col (t,j)).val = Finset.univ.image (P.live t j) := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
    unfold live
    split
    next h =>
      rw [P.active_iff, prev_next, Equiv.symm_apply_apply]
      have h₁ : col (t,r) < col (t,j) := (col_lt ..).mpr (Or.inr ⟨rfl,h⟩)
      dsimp only
      split
      next h₂ =>
        have ht : t < next t := ((col_lt ..).mp h₂).resolve_right (fun h => next_ne t h.1.symm)
        exact ⟨h₁, ((col_lt ..).mpr (Or.inl ht)).le⟩
      next => exact Or.inl h₁
    next h =>
      rw [P.active_iff]
      have h₁ : col (t,j) ≤ col (t,r) := by
        rw [← not_lt, col_lt]
        simp [h]
      dsimp only
      split
      next h₂ =>
        have ht : prev t < t := ((col_lt ..).mp h₂).resolve_right (fun h => prev_ne t h.1)
        exact ⟨(col_lt ..).mpr (Or.inl ht), h₁⟩
      next => exact Or.inr h₁
  · rw [P.grid.active_card _ (col (t,j)).isLt.le, index_grid,
      Finset.card_image_of_injective _ (P.live_injective t j)]
    simp

end Pages
end Submission.Obl.Piccirillo__gridReadingRealizesWord
