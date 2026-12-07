import Submission.Obl.Piccirillo__braidReadingOfGridMove.Cycle
import Submission.Obl.Piccirillo__braidReadingOfGridMove.Square

namespace Submission.Obl.Piccirillo__braidReadingOfGridMove

open Submission.Lib.RectangularDiagrams Submission.Lib.ArtinMarkov

def rowPerm (G : Grid) (R : Equiv.Perm G.Slot) := reindex G (Equiv.refl _) R

theorem rowPerm_active (G : Grid) (R : Equiv.Perm G.Slot) (j : ℕ) :
    (rowPerm G R).active j = (G.active j).map R.toEmbedding := by
  ext r
  rw [active_iff]
  constructor
  · intro h
    exact Finset.mem_map.mpr ⟨R.symm r, (active_iff G _ _).mpr h, R.apply_symm_apply _⟩
  · rintro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
    change inArc (G.xRow.symm (R.symm (R a))).val (G.oRow.symm (R.symm (R a))).val j
    rw [R.symm_apply_apply]
    exact (active_iff G j a).mp ha

theorem rowPerm_index (G : Grid) (R : Equiv.Perm G.Slot) : (rowPerm G R).index = G.index :=
  (congrArg Finset.card (rowPerm_active _ _ 0)).trans (Finset.card_map _)

def rest (G : Grid) (c : G.Slot) := (G.active c.val).erase (G.oRow c)

theorem rest_card (G : Grid) (c : G.Slot) : (rest G c).card+1 = G.index := by
  unfold rest
  rw [Finset.card_erase_of_mem (G.oRow_mem_active _), G.active_card _ c.isLt.le]
  have := G.index_pos
  omega

theorem rowPerm_sweep (G : Grid) (R : Equiv.Perm G.Slot) (n : ℕ) (c : G.Slot) :
    word n ((rowPerm G R).columnWord c) =
    sweep n ((rest G c).map R.toEmbedding) (R (G.oRow c)) (R (G.xRow c)) := by
  rw [column_sweep (rowPerm G R) n c, rowPerm_active]
  change sweep n (((G.active c.val).map R.toEmbedding).erase (R (G.oRow c))) _ _ = _
  rw [rest, Finset.map_erase]
  rfl

theorem active_end (G : Grid) : G.active G.size.val = G.active 0 := by
  ext r
  rw [active_iff, active_iff]
  unfold inArc
  have := (G.xRow.symm r).isLt
  have := (G.oRow.symm r).isLt
  split <;> omega

theorem product_transport {A : Type*} [Monoid A] {m : ℕ} (f g : Fin m → A) (C : ℕ → A)
    (step : ∀ i : Fin m, C i.val * f i = g i * C (i.val+1)) :
    C 0 * (List.ofFn f).prod = (List.ofFn g).prod * C m := by
  induction m generalizing C with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      ← mul_assoc]
    have e := ih (fun i => f i.succ) (fun i => g i.succ) (fun j => C (j+1))
      (fun i => step i.succ)
    change C (0 : Fin (m+1)).val * _ * _ = _
    rw [step 0, mul_assoc, mul_assoc (g 0) _ (C (m+1))]
    exact congrArg (g 0 * ·) e

def topRow (n : ℕ+) : Fin n.val := ⟨n.val-1, Nat.sub_lt n.property Nat.zero_lt_one⟩

theorem shift_one_val (n : ℕ+) (r : Fin n.val) :
    (shift n 1 r).val = if r = topRow n then 0 else r.val+1 := by
  rw [shift_val]
  have hr := r.isLt
  simp only [Fin.ext_iff, topRow]
  split
  · rw [show r.val+1 = n.val by omega, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem place_top (n : ℕ+) (T : Finset (Fin n.val)) (ht : topRow n ∉ T) :
    place T (topRow n) = T.card+1 := by
  unfold place
  rw [Finset.filter_true_of_mem]
  intro r hr
  have hne : r ≠ topRow n := fun e => ht (e ▸ hr)
  have h : r.val ≠ n.val-1 := fun e => hne (Fin.ext e)
  change r.val < n.val-1
  omega

theorem place_shift_one (n : ℕ+) (T : Finset (Fin n.val)) (x : Fin n.val) :
    place (T.map (shift n 1).toEmbedding) (shift n 1 x) =
    if x = topRow n then 1 else place T x + (if topRow n ∈ T then 1 else 0) := by
  unfold place
  rw [Finset.filter_map, Finset.card_map]
  by_cases hx : x = topRow n
  · simp only [hx, ↓reduceIte]
    have empty : T.filter ((· < shift n 1 (topRow n)) ∘ (shift n 1).toEmbedding) = ∅ := by
      apply Finset.filter_false_of_mem
      intro a _
      change ¬ (shift n 1 a).val < (shift n 1 (topRow n)).val
      rw [shift_one_val n (topRow n), ite_eq_left rfl]
      omega
    rw [empty]
    rfl
  · rw [ite_eq_right hx]
    let t := topRow n
    have ht : ¬ t < x := by
      change ¬ n.val-1 < x.val
      omega
    have e : T.filter ((· < shift n 1 x) ∘ (shift n 1).toEmbedding) =
        if t ∈ T then insert t (T.filter (· < x)) else T.filter (· < x) := by
      ext r
      have hlt : shift n 1 r < shift n 1 x ↔ r = t ∨ r < x := by
        change (shift n 1 r).val < (shift n 1 x).val ↔ r = t ∨ r.val < x.val
        rw [shift_one_val, shift_one_val, ite_eq_right hx]
        split <;> omega
      by_cases h : t ∈ T <;> simp [h, hlt] <;> grind
    rw [e]
    by_cases h : t ∈ T
    · simp [h, Finset.card_insert_of_notMem, ht, t]
    · simp [h, t] at *

def rowShift (G : Grid) (k : ℕ) := rowPerm G (shift G.size k)

private def turning (G : Grid) (j : ℕ) : Braid G.index :=
  if topRow G.size ∈ G.active j then outside G.index 1 else 1

private theorem turning_column (G : Grid) (c : G.Slot) :
    turning G c.val * word G.index (G.columnWord c) =
      word G.index ((rowShift G 1).columnWord c) * turning G (c.val+1) := by
  let a := G.oRow c
  let b := G.xRow c
  let t := topRow G.size
  let T := rest G c
  have hc : T.card+1 = G.index := rest_card G c
  have prem : G.active c.val = insert a T := (Finset.insert_erase (G.oRow_mem_active c)).symm
  have postm : G.active (c.val+1) = insert b T := G.active_succ c
  have ha : a ∉ T := Finset.notMem_erase _ _
  have hb : b ∉ T := fun h => G.xRow_notMem_active c (Finset.erase_subset _ _ h)
  have hbound (x : G.Slot) : place T x ≤ G.index := hc ▸ place_le T x
  have step := rowPerm_sweep G (shift G.size 1) G.index c
  erw [column_sweep G, step]
  change turning G c.val * sweep G.index T a b =
    sweep G.index (T.map (shift G.size 1).toEmbedding) _ _ * turning G (c.val+1)
  simp only [turning, prem, postm, Finset.mem_insert, sweep, place_shift_one]
  change (if t = a ∨ t ∈ T then _ else _) * pass _ _ _ =
    pass _ (if a = t then 1 else place T a + if t ∈ T then 1 else 0)
      (if b = t then 1 else place T b + if t ∈ T then 1 else 0) *
      (if t = b ∨ t ∈ T then _ else _)
  have outside_last : outside G.index G.index = 1 := by simp [outside,rising_zero]
  by_cases ht : t ∈ T
  · have na : a ≠ t := fun e => ha (e ▸ ht)
    have nb : b ≠ t := fun e => hb (e ▸ ht)
    simp only [ht, na, nb, or_true, ↓reduceIte]
    have lt (x : G.Slot) (hx : x ≠ t) : place T x < G.index := by
      have tf : t ∉ T.filter (· < x) := by
        have h : ¬ t < x := by change ¬ G.size.val-1 < x.val; omega
        simp [h]
      have sub : T.filter (· < x) ⊂ T :=
        Finset.ssubset_iff_of_subset (Finset.filter_subset ..) |>.mpr ⟨t,ht,tf⟩
      have := Finset.card_lt_card sub
      unfold place
      omega
    exact outside_pass_above (by decide) (le_min (place_pos T a) (place_pos T b))
      (max_lt (lt a na) (lt b nb))
  · have htop : place T t = G.index := (place_top G.size T ht).trans hc
    have one_le : 1 ≤ G.index := G.index_pos
    by_cases ea : a = t <;> by_cases eb : b = t
    · exact (G.separate c (eb.trans ea.symm)).elim
    · simp only [ea, eb, ht, htop, ne_comm.mp eb, or_false, ↓reduceIte, Nat.add_zero,
        mul_one]
      rw [pass_outside _ _ _ le_rfl (hbound b), pass_outside _ 1 _ one_le (hbound b), outside_last]
      group
    · simp only [ea, eb, ht, htop, ne_comm.mp ea, or_false, ↓reduceIte, Nat.add_zero,
        one_mul]
      rw [pass_outside _ _ _ (hbound a) le_rfl, pass_outside _ _ 1 (hbound a) one_le, outside_last]
      group
    · simp [ht,ea,eb,Ne.symm ea,Ne.symm eb]

theorem rowShift_one (G : Grid) : Related G.value (rowShift G 1).value := by
  let n : ℕ+ := ⟨G.index,G.index_pos⟩
  rw [grid_value G n rfl, grid_value (rowShift G 1) n (rowPerm_index ..)]
  apply related_conj
  apply isConj_iff.mpr
  refine ⟨turning G 0, ?_⟩
  have h := product_transport _ _ _ (turning_column G)
  have end_turn : turning G G.size.val = turning G 0 := by simp [turning,active_end]
  rw [end_turn] at h
  exact mul_inv_eq_iff_eq_mul.mpr h

theorem shift_add (n : ℕ+) (k j : ℕ) : shift n (k+j) = (shift n k).trans (shift n j) := by
  ext a
  simp [shift_val, Nat.mod_add_mod, Nat.add_assoc]

theorem rowShift_add (G : Grid) (k j : ℕ) :
    rowShift G (k+j) = rowShift (rowShift G k) j := by
  change rowPerm G (shift G.size (k+j)) = _
  rw [shift_add]
  rfl

theorem rowShift_related (G : Grid) (k : ℕ) : Related G.value (rowShift G k).value := by
  induction k with
  | zero =>
    have h : shift G.size 0 = Equiv.refl _ := by ext a; simp [shift_val, Nat.mod_eq_of_lt a.isLt]
    change Related _ (rowPerm G (shift G.size 0)).value
    rw [h]
    exact .refl _
  | succ k ih =>
    rw [rowShift_add]
    exact .trans _ _ _ ih (rowShift_one _)

theorem row_cycle (G H : Grid) (k : ℕ) (hs : H.transpose.size = G.transpose.size)
    (hm : ∀ b, H.transpose.marks b =
      (fun p : ℕ × ℕ => ((p.1+k)%G.transpose.size.val,p.2)) '' G.transpose.marks b) :
    Related G.value H.value := by
  have h : H.transpose = (rowShift G k).transpose := marks_ext hs (fun b => (hm b).trans
    (reindex_marks G.transpose (shift G.size k) (Equiv.refl _) (fun i => (i+k)%G.size.val) id (shift_val G.size k) (fun _ => rfl) b).symm)
  exact transpose_inj h ▸ rowShift_related G k

end Submission.Obl.Piccirillo__braidReadingOfGridMove
