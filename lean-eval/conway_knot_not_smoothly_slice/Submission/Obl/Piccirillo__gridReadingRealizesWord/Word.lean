import Submission.Obl.Piccirillo__gridReadingRealizesWord.Columns

namespace Submission.Obl.Piccirillo__gridReadingRealizesWord

open Pages Submission.Lib.RibbonPresentation

/-- Each successive offset has larger absolute value. Its sign decides whether
the new frame lies above or below the old frame within each strand's rows. -/
private def height (w : List ℤ) (t : Time w.length) : ℤ :=
  if 0 < (w[t.val - 1]?).getD 0 then -(t.val : ℤ) else t.val

private def offset (w : List ℤ) := (Tuple.sort (height w)).symm

private theorem offset_lt {w : List ℤ} {t u : Time w.length} (h : height w t < height w u) :
    offset w t < offset w u := by
  apply (Tuple.monotone_sort (height w)).reflect_lt
  simpa only [Function.comp_apply, offset, Equiv.apply_symm_apply] using h

private theorem next_height (w : List ℤ) (t : Time w.length) (ht : t.val < w.length) :
    height w (next t) = if 0 < w[t.val] then -((t.val : ℤ) + 1) else (t.val : ℤ) + 1 := by
  have hlast : t ≠ Fin.last (w.length + 1) := by
    intro e
    rw [e, Fin.val_last] at ht
    omega
  have e : (next t).val = t.val + 1 := coe_finRotate_of_ne_last hlast
  unfold height
  rw [e]
  simp [List.getElem?_eq_getElem ht]

private def strands (d : Diagram) (hd : d.Valid) (t : Time d.word.length) :
    Equiv.Perm (Fin d.strands) :=
  if ht : t.val < d.word.length then
    let g := d.word[t.val]
    have hg := hd.2 g (List.getElem_mem ht)
    Equiv.swap ⟨g.natAbs - 1, by omega⟩ ⟨g.natAbs,hg.2⟩
  else Equiv.refl _

def fromWord (d : Diagram) (hd : d.Valid) : Pages d.strands d.word.length :=
  ⟨hd.1, offset d.word, strands d hd⟩

theorem block_fromWord (d : Diagram) (hd : d.Valid) (t : Time d.word.length) :
    (fromWord d hd).block t = if ht : t.val < d.word.length then [d.word[t.val]] else [] := by
  let P := fromWord d hd
  change P.block t = _
  split
  next ht =>
    let g := d.word[t.val]
    have hg := hd.2 g (List.getElem_mem ht)
    let lo : Fin d.strands := ⟨g.natAbs-1,by omega⟩
    let hi : Fin d.strands := ⟨g.natAbs,hg.2⟩
    have adj : hi.val = lo.val + 1 := by dsimp [hi,lo]; omega
    have hs : P.strands t = Equiv.swap lo hi := by simp [P,fromWord,strands,ht,lo,hi,g]
    have cast : ((lo.val + 1 : ℕ) : ℤ) = |g| := by
      rw [← adj]
      exact Int.natCast_natAbs g
    have incoming := next_height d.word t ht
    change height d.word (next t) = (if 0 < g then _ else _) at incoming
    by_cases pos : 0 < g
    · have down : P.offset (next t) < P.offset t := by
        apply offset_lt
        rw [incoming,ite_eq_left pos]
        unfold height
        split <;> omega
      rw [P.block_swap t lo hi adj hs down.ne', ite_eq_right down.not_gt, cast, abs_of_pos pos]
    · have up : P.offset t < P.offset (next t) := by
        apply offset_lt
        rw [incoming,ite_eq_right pos]
        unfold height
        split <;> omega
      rw [P.block_swap t lo hi adj hs up.ne, ite_eq_left up, cast, abs_of_nonpos (le_of_not_gt pos),
        neg_neg]
  next ht =>
    apply P.block_fixed
    simp [P,fromWord,strands,ht]

/-- Each letter contributes its singleton block. The two padding blocks are
empty and also give a grid when the prescribed word is empty. -/
theorem word_fromWord (d : Diagram) (hd : d.Valid) :
    (fromWord d hd).grid.diagram.word = d.word := by
  let P := fromWord d hd
  rw [P.word_blocks, List.ofFn_add]
  let w := d.word
  have first (i : Fin w.length) :
      P.block (Fin.castLE (Nat.le_add_right w.length 2) i) = [w.get i] := by
    rw [block_fromWord]
    have ht : i.val < d.word.length := i.isLt
    simp only [Fin.val_castLE, dite_eq_left ht]
    rfl
  have last (i : Fin 2) : P.block (Fin.natAdd w.length i) = [] := by
    rw [block_fromWord, dite_eq_right]
    change ¬w.length + i.val < w.length
    omega
  rw [show (fun i : Fin w.length => P.block (Fin.castLE _ i)) =
      (fun x => [x]) ∘ w.get from funext first,
    show (fun i : Fin 2 => P.block (Fin.natAdd w.length i)) = fun _ => [] from funext last,
    ← List.map_ofFn, List.ofFn_get, List.ofFn_const, List.flatten_append,
    List.flatten_replicate_nil, List.append_nil]
  change (List.map (fun x => [x]) w).flatten = w
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

end Submission.Obl.Piccirillo__gridReadingRealizesWord
