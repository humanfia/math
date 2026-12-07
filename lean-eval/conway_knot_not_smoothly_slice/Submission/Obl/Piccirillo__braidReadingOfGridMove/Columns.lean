import Submission.Obl.Piccirillo__braidReadingOfGridMove.Square
import Submission.Obl.Piccirillo__braidReadingOfGridMove.Cycle

namespace Submission.Obl.Piccirillo__braidReadingOfGridMove

open Submission.Lib.RectangularDiagrams Submission.Lib.ArtinMarkov

theorem swap_val {m : ℕ} (i j k : Fin m) :
    (Equiv.swap i j k).val = Equiv.swap i.val j.val k.val := by
  simp [Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> rfl

def colSwap (G : Grid) (i j : G.Slot) := reindex G (Equiv.swap i j) (Equiv.refl _)

private theorem arc_swap {m : ℕ} (i j a b : Fin m) (k : ℕ) (hij : i.val+1 = j.val)
    (hk : k ≠ j.val) (h₁ : ¬ (a = i ∧ b = j)) (h₂ : ¬ (a = j ∧ b = i)) :
    inArc (Equiv.swap i j a).val (Equiv.swap i j b).val k ↔ inArc a.val b.val k := by
  simp only [Fin.ext_iff] at h₁ h₂
  rw [swap_val,swap_val]
  unfold inArc
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

theorem colSwap_active (G : Grid) (i j : G.Slot) (hij : i.val+1 = j.val)
    (ord : noninterleaved (G.xRow i).val (G.oRow i).val (G.xRow j).val (G.oRow j).val)
    (k : ℕ) (hk : k ≠ j.val) : (colSwap G i j).active k = G.active k := by
  ext r
  refine (active_iff _ _ _).trans ((arc_swap i j (G.xRow.symm r) (G.oRow.symm r) k hij hk ?_ ?_).trans
    (active_iff G k r).symm)
  all_goals
    rintro ⟨ha,hb⟩
    have ea := congrArg Fin.val (G.xRow.symm_apply_eq.mp ha)
    have eb := congrArg Fin.val (G.oRow.symm_apply_eq.mp hb)
    unfold noninterleaved at ord
    omega

private theorem swap_product (G : Grid) (i j : G.Slot) (hij : i.val+1 = j.val)
    (ord : noninterleaved (G.xRow i).val (G.oRow i).val (G.xRow j).val (G.oRow j).val) :
    (factors G.index G).prod = (factors G.index (colSwap G i j)).prod := by
  let H := colSwap G i j
  let a := G.oRow i
  let a' := G.xRow i
  let b := G.oRow j
  let b' := G.xRow j
  let S := G.active i.val
  let T := (S.erase a).erase b
  have ne : i ≠ j := by intro e; have := congrArg Fin.val e; omega
  have ha : a ∈ S := G.oRow_mem_active i
  have ha' : a' ∉ S := G.xRow_notMem_active i
  have e₁ : a ≠ b := fun e => ne (G.oRow.injective e)
  have e₂ : a' ≠ b := by
    intro e; have := congrArg Fin.val e
    unfold noninterleaved at ord
    dsimp [a',b] at *
    omega
  have e₃ : a ≠ b' := by
    intro e; have := congrArg Fin.val e
    unfold noninterleaved at ord
    dsimp [a,b'] at *
    omega
  have second : G.active j.val = insert a' (S.erase a) := hij ▸ G.active_succ i
  have hb : b ∈ S.erase a := by
    have hh := G.oRow_mem_active j
    rw [second] at hh
    exact (Finset.mem_insert.mp hh).resolve_left e₂.symm
  have eb' : b' ∉ S.erase a := by
    intro hh; exact G.xRow_notMem_active j (second ▸ Finset.mem_insert_of_mem hh)
  have oldA : a ∉ T := by simp [T]
  have newA : a' ∉ T := fun hh => ha' (Finset.erase_subset _ _ (Finset.erase_subset _ _ hh))
  have oldB : b ∉ T := Finset.notMem_erase _ _
  have newB : b' ∉ T := fun hh => eb' (Finset.erase_subset _ _ hh)
  have sa : S.erase a = insert b T := (Finset.insert_erase hb).symm
  have sb : S.erase b = insert a T := by
    have he : S = insert a (S.erase a) := (Finset.insert_erase ha).symm
    conv_lhs => rw [he, Finset.erase_insert_of_ne e₁]
  have ht : T.card+2 ≤ G.index := by
    have hs : S.card = G.index := G.active_card _ i.isLt.le
    have := Finset.card_pos.mpr ⟨_,hb⟩
    dsimp [T]
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha] at *
    omega
  have hi : H.active i.val = S := colSwap_active G i j hij ord _ (by omega)
  have oi : H.oRow i = b := Equiv.swap_apply_left i j |> congrArg G.oRow
  have xi : H.xRow i = b' := Equiv.swap_apply_left i j |> congrArg G.xRow
  have oj : H.oRow j = a := Equiv.swap_apply_right i j |> congrArg G.oRow
  have xj : H.xRow j = a' := Equiv.swap_apply_right i j |> congrArg G.xRow
  have hj : H.active j.val = insert b' (S.erase b) := by
    rw [← hij, H.active_succ i, hi, oi, xi]
    rfl
  have sj : (G.active j.val).erase b = insert a' T := by
    rw [second, Finset.erase_insert_of_ne e₂]
  have sj' : (H.active j.val).erase a = insert b' T := by
    rw [hj]
    change (insert b' (S.erase b)).erase a = insert b' T
    rw [Finset.erase_insert_of_ne e₃.symm, sb, Finset.erase_insert oldA]
  apply prod_adjacent _ _ i j hij
  · rw [column_sweep G _ i, column_sweep G _ j, column_sweep H _ i, column_sweep H _ j]
    change sweep G.index (S.erase a) a a' * sweep G.index ((G.active j.val).erase b) b b' =
      sweep G.index ((H.active i.val).erase (H.oRow i)) (H.oRow i) (H.xRow i) *
      sweep G.index ((H.active j.val).erase (H.oRow j)) (H.oRow j) (H.xRow j)
    erw [oi,xi,oj,xj,hi,sa,sb,sj,sj']
    apply sweep_square ht oldA newA oldB newB
    simp only [apart, Fin.lt_def, a, a', b, b']
    unfold noninterleaved at ord
    omega
  · intro k hki hkj
    have ha := colSwap_active G i j hij ord k.val (fun e => hkj (Fin.ext e))
    have ek := Equiv.swap_apply_of_ne_of_ne hki hkj
    have ho : H.oRow k = G.oRow k := congrArg G.oRow ek
    have hx : H.xRow k = G.xRow k := congrArg G.xRow ek
    rw [column_sweep G _ k, column_sweep H _ k, ho,hx,ha]
    rfl

theorem column_commute (G H : Grid) (i j : G.Slot) (hij : i.val+1 = j.val)
    (ord : noninterleaved (G.xRow i).val (G.oRow i).val (G.xRow j).val (G.oRow j).val)
    (hs : H.size = G.size) (hm : ∀ b, H.marks b =
      (fun p : ℕ × ℕ => (Equiv.swap i.val j.val p.1,p.2)) '' G.marks b) : G.value = H.value := by
  have he : H = colSwap G i j := marks_ext hs (fun b => (hm b).trans
    (reindex_marks G _ (Equiv.refl _) _ id (swap_val i j) (fun _ => rfl) b).symm)
  subst H
  have hi : (colSwap G i j).index = G.index :=
    congrArg Finset.card (colSwap_active _ _ _ hij ord 0 (by omega))
  let n : ℕ+ := ⟨G.index,G.index_pos⟩
  rw [grid_value G n rfl, grid_value _ n hi]
  exact congrArg (Sigma.mk n) (swap_product G i j hij ord)

theorem columns_related (G H : Grid) (h : ColumnMove G H) : Related G.value H.value := by
  cases h with
  | cycle k hs hm => exact column_cycle G H k hs hm
  | commute i j adj ord hs hm => rw [column_commute G H i j adj ord hs hm]; exact .refl _

end Submission.Obl.Piccirillo__braidReadingOfGridMove
