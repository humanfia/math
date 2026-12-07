import Submission.Obl.Piccirillo__leeRankBraidRelation.Cyclic

namespace Submission.Obl.Piccirillo__leeRankBraidRelation

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank

namespace Distant
variable {n : ℕ} {w : List ℤ} {g h : ℤ}

private abbrev Pos (w : List ℤ) := Fin (w.length + 2)
private abbrev top (w : List ℤ) : Pos w := ⟨0, by omega⟩
private abbrev mid (w : List ℤ) : Pos w := ⟨1, by omega⟩

private theorem step_top : step (top w) = mid w := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by simp)

private theorem step_ne_mid {j : Pos w} (hj : j ≠ top w) : step j ≠ mid w := by
  intro he
  have hn : j.val ≠ 0 := fun hz => hj (Fin.ext hz)
  have he' : (j.val + 1) % (w.length + 2) = 1 := congrArg Fin.val he
  have hj' := j.isLt
  rcases lt_or_eq_of_le (show j.val+1 ≤ w.length+2 by omega) with ht | ht
  · rw [Nat.mod_eq_of_lt ht] at he'
    omega
  · simp [ht] at he'

private abbrev swapPos (w : List ℤ) := Equiv.swap (top w) (mid w)

private theorem letters (j : Pos w) : (h :: g :: w)[swapPos w j] = (g :: h :: w)[j] := by
  obtain ⟨j,hj⟩ := j
  rcases j with _ | (_ | j)
  · rw [show (⟨0,hj⟩ : Pos w) = top w from rfl, Equiv.swap_apply_left]
    rfl
  · rw [show (⟨1,hj⟩ : Pos w) = mid w from rfl, Equiv.swap_apply_right]
    rfl
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp [top]) (by simp [mid])]
    rfl

open scoped Classical

private noncomputable def level (g : ℤ) (p : Pos w × Fin n) : Pos w :=
  if p.1 = mid w then (if touch g p.2 then step (mid w) else top w) else p.1

private theorem level_of_ne {j : Pos w} (k : Fin n) (hj : j ≠ mid w) :
    level g (j,k) = j := by simp only [level, ite_eq_right hj]

private theorem level_mid (k : Fin n) : level g (mid w,k) =
    (if touch g k then step (mid w) else top w) := by classical simp [level]

private noncomputable def commuteMap (sep : ∀ k : Fin n, touch g k → ¬ touch h k) :
    NodeMap (n := n) (u := g :: h :: w) (v := h :: g :: w) (swapPos w) := by
  classical
  have hm : mid w ≠ top w := by simp [mid, top]
  have cross0 (t : Resolution (diag n (h :: g :: w))) (k : Fin n) (hx : ¬ touch h k) :
      circleOf t (top w,k) = circleOf t (mid w,k) := by
    simpa only [step_top] using arc_vertical t (top w) k (Or.inr hx)
  have cross1 (t : Resolution (diag n (h :: g :: w))) (k : Fin n) (hx : ¬ touch g k) :
      circleOf t (mid w,k) = circleOf t (step (mid w),k) :=
    arc_vertical t (mid w) k (Or.inr hx)
  apply portMap (n := n) (u := g :: h :: w) (v := h :: g :: w) (swapPos w) letters (level g)
  · intro t j k hhit
    by_cases hj : j = top w
    · subst j
      rw [level_of_ne k hm.symm, Equiv.swap_apply_left]
      exact cross0 t k (sep k hhit)
    by_cases hmj : j = mid w
    · subst j
      have hng : ¬ touch g k := fun hg => sep k hg hhit
      rw [level_mid k, ite_eq_right hng, Equiv.swap_apply_right]
    rw [level_of_ne k hmj, Equiv.swap_apply_of_ne_of_ne hj hmj]
  · intro t j k hhit
    by_cases hj : j = top w
    · subst j
      have hg : touch g k := hhit
      rw [step_top, level_mid k, ite_eq_left hg, Equiv.swap_apply_left]
    by_cases hmj : j = mid w
    · subst j
      have hng : ¬ touch g k := fun hg => sep k hg hhit
      rw [level_of_ne k (step_ne_mid hm), Equiv.swap_apply_right, step_top]
      exact (cross1 t k hng).symm
    rw [level_of_ne k (step_ne_mid hj), Equiv.swap_apply_of_ne_of_ne hj hmj]
  · intro t j k hmiss
    by_cases hj : j = top w
    · subst j
      have hg : ¬ touch g k := hmiss
      rw [level_of_ne k hm.symm, step_top, level_mid k, ite_eq_right hg]
    by_cases hmj : j = mid w
    · subst j
      have hh : ¬ touch h k := hmiss
      rw [level_of_ne k (step_ne_mid hm), level_mid]
      split_ifs with hg
      · rfl
      exact (cross0 t k hh).trans (cross1 t k hg)
    rw [level_of_ne k hmj, level_of_ne k (step_ne_mid hj)]
    have he := letters (g := g) (h := h) j
    rw [Equiv.swap_apply_of_ne_of_ne hj hmj] at he
    exact arc_vertical t j k (Or.inr (he.symm ▸ hmiss))

private theorem collapse (sep : ∀ k : Fin n, touch g k → ¬ touch h k)
    (s : Resolution (diag n (g :: h :: w))) (p : Pos w × Fin n) :
    circleOf s (level h (level g p,p.2),p.2) = circleOf s p := by
  classical
  obtain ⟨j,k⟩ := p
  by_cases hj : j = mid w
  · subst j
    rw [level_mid]
    have hm : mid w ≠ top w := by simp [mid,top]
    by_cases hg : touch g k
    · simp only [ite_eq_left hg, level_of_ne k (step_ne_mid hm)]
      exact (arc_vertical s (mid w) k (Or.inr (sep k hg))).symm
    · simp only [ite_eq_right hg, level_of_ne k hm.symm]
      simpa only [step_top] using arc_vertical s (top w) k (Or.inr hg)
  · simp only [level_of_ne k hj]

theorem rank_front (n : ℕ) (w : List ℤ) (g h : ℤ) (far : g.natAbs + 1 < h.natAbs)
    (dual : Bool) (k : ℤ) :
    rank (diag n (g :: h :: w)) dual k = rank (diag n (h :: g :: w)) dual k := by
  have sep (k : Fin n) : touch g k → ¬ touch h k := by
    unfold touch
    omega
  have sep' (k : Fin n) : touch h k → ¬ touch g k := fun hh hg => sep k hg hh
  exact Relabel.rank_eq (n := n) (u := g :: h :: w) (v := h :: g :: w) ⟨swapPos w, letters, List.Perm.swap _ _ _, commuteMap sep, commuteMap sep',
    collapse sep, collapse sep'⟩ dual k

end Distant

/-- Distant crossings commute through an arbitrary word context. -/
theorem rank_commute (n : ℕ) (u v : List ℤ) (g h : ℤ) (far : g.natAbs + 1 < h.natAbs)
    (dual : Bool) (k : ℤ) :
    rank (diag n (u ++ [g,h] ++ v)) dual k = rank (diag n (u ++ [h,g] ++ v)) dual k := by
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [rank_cyclic n u (g :: h :: v), rank_cyclic n u (h :: g :: v)]
  exact Distant.rank_front n (v ++ u) g h far dual k

end Submission.Obl.Piccirillo__leeRankBraidRelation
