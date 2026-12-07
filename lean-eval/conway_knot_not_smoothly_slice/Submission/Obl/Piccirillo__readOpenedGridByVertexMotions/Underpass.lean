import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.WordPlot
import Submission.Lib.GridPageTransport

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions

open Set Submission.Lib.RectangularDiagrams Submission.Lib.BraidLee
open Submission.Lib.GridPageTransport Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid
open scoped unitInterval

/-- The moving strand is grounded. Each continuing strand stays in its own
closed interval of width one, including over the elevated pieces. -/
structure Sweep (p q : ℕ) (w : List ℤ) : Prop where
  slots : endPos w p = q ∧ ∀ k, endPos w (skip p k) = skip q k
  ground : ∀ s, (walk w p s).2 = 0
  spectator : ∀ (k : ℕ) s, (walk w (skip p k) s).1 ∈ Icc (k:ℝ) (k+1)

private theorem skip_band (p k : ℕ) : (skip p k : ℝ) ∈ Icc (k:ℝ) (k+1) := by
  unfold skip
  split <;> simp

namespace Sweep

theorem nil (p : ℕ) : Sweep p p [] :=
  ⟨⟨rfl,fun _ => rfl⟩,fun _ => rfl,fun k _ => skip_band p k⟩

theorem append {p q r u v} (H : Sweep p q u) (J : Sweep q r v) : Sweep p r (u++v) := by
  have concat (j) : endPos (u++v) j = endPos v (endPos u j) := List.foldl_append ..
  have cases' (j : ℕ) (s : ℝ) : walk (u++v) j s = walk u j s ∨
      walk (u++v) j s = walk v (endPos u j) (s-u.length) := by
    by_cases h : s ≤ u.length
    · exact .inl (walk_append_left _ _ _ h)
    · exact .inr (by simpa only [add_sub_cancel] using
        walk_append_right u v j (s := s-u.length) (by linarith))
  refine ⟨⟨by rw [concat,H.slots.1,J.slots.1],fun k => by rw [concat,H.slots.2,J.slots.2]⟩,?_,?_⟩
  · intro s
    rcases cases' p s with h|h
    · rw [h,H.ground]
    · rw [h,H.slots.1,J.ground]
  · intro k s
    rcases cases' (skip p k) s with h|h
    · rw [h]; apply H.spectator
    · rw [h,H.slots.2]; apply J.spectator

theorem single {p q : ℕ} {g : ℤ} (h : p ≠ overSlot g)
    (ends : endPos [g] p = q ∧ ∀ k, endPos [g] (skip p k) = skip q k) : Sweep p q [g] := by
  refine ⟨ends,?_,?_⟩
  · intro s
    simp only [walk]; split
    · simp only [letter_formula,ite_eq_right h]
    · rfl
  · intro k s
    simp only [walk]; split
    · exact letter_x_bounds g _ s _ _ (skip_band p k) (ends.2 k ▸ skip_band q k)
    · exact ends.2 k ▸ skip_band q k

end Sweep

theorem underpass_sweep (p q : ℕ) (hp : 0 < p) (hq : 0 < q) : Sweep p q (Grid.underpass p q) := by
  have up (a : ℕ) : Sweep a (a+1) [-(a:ℤ)] := by
    apply Sweep.single
    · simp [overSlot]
    · simp only [endPos,List.foldl_cons,List.foldl_nil,Int.natAbs_neg,Int.natAbs_natCast]
      refine ⟨by simp,fun k => ?_⟩
      simp only [skip]
      split_ifs <;> omega
  have down (a : ℕ) (ha : 0 < a) : Sweep (a+1) a [(a:ℤ)] := by
    apply Sweep.single
    · simp [overSlot,ha]
    · simp only [endPos,List.foldl_cons,List.foldl_nil,Int.natAbs_natCast]
      refine ⟨by simp,fun k => ?_⟩
      simp only [skip]; split_ifs <;> omega
  have inc (a m : ℕ) : Sweep a (a+m) ((List.range' a m).map (fun j : ℕ => -(j:ℤ))) := by
    induction m generalizing a with
    | zero => exact Sweep.nil _
    | succ m ih =>
      simpa only [List.range'_succ,List.map_cons,List.singleton_append,show a+1+m=a+(m+1) by omega] using
        (up a).append (ih (a+1))
  have dec (a m : ℕ) (ha : 0 < a) :
      Sweep (a+m) a ((List.range' a m).reverse.map (fun j : ℕ => (j:ℤ))) := by
    induction m generalizing a with
    | zero => exact Sweep.nil _
    | succ m ih =>
      simpa only [List.range'_succ,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
        show a+1+m=a+(m+1) by omega] using (ih (a+1) (by omega)).append (down a ha)
  unfold Grid.underpass
  split_ifs with h
  · simpa [Nat.add_sub_of_le h] using inc p (q-p)
  · simpa [Nat.add_sub_of_le (le_of_not_ge h)] using dec q (p-q) hq

end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions
