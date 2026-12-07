import Submission.Obl.Piccirillo__braidReadingOfGridMove.NormalizeRows
import Submission.Obl.Piccirillo__braidReadingOfGridMove.WordInsertion
import Submission.Obl.Piccirillo__braidReadingOfGridMove.CornerWords

namespace Submission.Obl.Piccirillo__braidReadingOfGridMove.RowCut

open Submission.Lib.RectangularDiagrams

private def embed (u v : ℕ) (p : ℕ × ℕ) := (skip u p.1, skip v p.2)

private theorem row_lt {G : Grid} {b : Bool} {p : ℕ × ℕ} (h : p ∈ G.marks b) :
    p.2 < G.size.val := by
  obtain ⟨a,rfl⟩ := h
  exact (if b then G.xRow a else G.oRow a).isLt

/-- A shift commutes with the insertion of an adjacent row when it takes the
old marked row to the highest level. The old and new moduli differ by one. -/
private theorem shift_skip {N r v k j : ℕ} (ht : r+k+1 = N) (hj : j < N)
    (hv : v = r ∨ v = r+1) :
    (skip v j + k) % (N+1) = skip (v+k) ((j+k)%N) := by
  by_cases h : j ≤ r
  · have hb : skip v j + k < N+1 := by unfold skip; split <;> omega
    rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show j+k < N by omega)]
    unfold skip
    split_ifs <;> omega
  · have hl : ¬ j < v := by omega
    rw [skip, ite_eq_right hl]
    have mod_old : (j+k)%N = j+k-N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have mod_new : (j+1+k)%(N+1) = j+1+k-(N+1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [mod_old, mod_new, skip, ite_eq_left (by omega)]
    omega

private theorem translate_injOn (G : Grid) (b : Bool) (k : ℕ) :
    Set.InjOn (translate G.size.val k) (G.marks b) := by
  intro p hp q hq he
  refine Prod.ext ?_ ?_
  · have hf := congrArg Prod.fst he
    exact hf
  let a : G.Slot := ⟨p.2,row_lt hp⟩
  let z : G.Slot := ⟨q.2,row_lt hq⟩
  have hval : (shift G.size k a).val = (shift G.size k z).val := by
    rw [shift_val, shift_val]
    exact congrArg Prod.snd he
  exact congrArg Fin.val ((shift G.size k).injective (Fin.ext hval))

private theorem translate_delete {G : Grid} {b : Bool} {p : ℕ × ℕ} (hp : p ∈ G.marks b)
    (k : ℕ) : translate G.size.val k '' (G.marks b \ {p}) =
      (rowShift G k).marks b \ {translate G.size.val k p} := by
  rw [rowShift_marks]
  ext y
  constructor
  · rintro ⟨q,⟨hq,hne⟩,rfl⟩
    exact ⟨⟨q,hq,rfl⟩, fun e => hne (translate_injOn G b k hq hp e)⟩
  · rintro ⟨⟨q,hq,rfl⟩,hne⟩
    exact ⟨q, ⟨hq, fun e => hne (congrArg _ e)⟩, rfl⟩

theorem stabilization_related (G H : Grid) (h : Stabilizes G H) : Related G.value H.value := by
  obtain ⟨hs,b,c,r,u,v,hp,hu,hv,hb,ho⟩ := h
  change H.marks b = insert (u,skip v r) (insert (skip u c,v)
    (embed u v '' (G.marks b \ {(c,r)}))) at hb
  change H.marks (!b) = insert (u,v) (embed u v '' G.marks (!b)) at ho
  let k := G.size.val - 1 - r
  have hr : r < G.size.val := row_lt hp
  have ht : r+k+1 = G.size.val := by dsimp [k]; omega
  have at_top : translate G.size.val k (c,r) = (c,r+k) := by
    change (c, (r+k)%G.size.val) = _
    rw [Nat.mod_eq_of_lt (by omega)]
  have at_new (w : ℕ) : translate H.size.val k (w,v) = (w,v+k) := by
    change (w, (v+k)%H.size.val) = _
    rw [Nat.mod_eq_of_lt (by omega)]
  have at_old : translate H.size.val k (u,skip v r) = (u,skip (v+k) (r+k)) := by
    change (u, (skip v r + k)%H.size.val) = _
    rw [hs, shift_skip ht hr hv, Nat.mod_eq_of_lt (show r+k < G.size.val by omega)]
  have image_embed (S : Set (ℕ × ℕ)) (bounded : ∀ p ∈ S, p.2 < G.size.val) :
      translate H.size.val k '' (embed u v '' S) =
        embed u (v+k) '' (translate G.size.val k '' S) := by
    rw [Set.image_image, Set.image_image]
    apply Set.image_congr
    intro p hp'
    refine Prod.ext ?_ ?_
    · rfl
    change (skip v p.2 + k)%H.size.val = skip (v+k) ((p.2+k)%G.size.val)
    rw [hs, shift_skip ht (bounded p hp') hv]
  refine .trans _ _ _ (rowShift_related G k) (.trans _ _ _ ?_ (.symm _ _ (rowShift_related H k)))
  apply related_of_corner_words
  apply Nonempty.elim (α := Corner.Data (rowShift G k) (rowShift H k)) ?_ (fun D => D.result)
  apply Corner.data_of_marks (G := rowShift G k) (H := rowShift H k) hs b c (r+k) u (v+k) ht _ hu (by omega)
  · rw [rowShift_marks, hb, Set.image_insert_eq, Set.image_insert_eq, at_old, at_new,
      image_embed (G.marks b \ {(c,r)}) (fun p hp' => row_lt hp'.1), translate_delete hp, at_top]
    rfl
  · rw [rowShift_marks, ho, Set.image_insert_eq, at_new,
      image_embed (G.marks (!b)) (fun p hp' => row_lt hp'), rowShift_marks]
    rfl
  · rw [rowShift_marks, ← at_top]
    exact Set.mem_image_of_mem _ hp

end Submission.Obl.Piccirillo__braidReadingOfGridMove.RowCut
