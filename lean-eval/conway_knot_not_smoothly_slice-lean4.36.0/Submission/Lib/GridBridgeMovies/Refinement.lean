import Submission.Lib.GridMoveCalculus

namespace Submission.Lib.GridBridgeMovies

open Equiv Function
open Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

/-- Extend a ranking by inserting a real coordinate in a specified gap. -/
theorem refines_insert {A : Type*} {n : ℕ} {f : A → ℝ} {r : A ≃ Fin n}
    (ranked : Refines f r) (z : ℝ) (u : Fin (n+1))
    (lo : ∀ i, f i < z → (r i).val < u.val) (hi : ∀ i, z < f i → u.val ≤ (r i).val) :
    Refines (fun a : Option A => a.elim z f) (insertRank r u) := by
  rintro (_ | i) (_ | j) ht
  · exact (lt_irrefl z ht).elim
  · change (insertRank r u none).val < (insertRank r u (some j)).val
    rw [insertRank_none,insertRank_some_val]
    specialize hi j ht
    simp [skip, not_lt.mpr hi, Nat.lt_succ_of_le hi]
  · change (insertRank r u (some i)).val < (insertRank r u none).val
    rw [insertRank_none,insertRank_some_val]
    specialize lo i ht
    simp [skip, lo]
  · exact Fin.strictMono_succAbove u (ranked i j ht)

/-- A new score always has a compatible insertion gap, including at a tie. -/
theorem exists_insert_refinement {A : Type*} {n : ℕ} {f : A → ℝ} {r : A ≃ Fin n}
    (ranked : Refines f r) (z : ℝ) :
    ∃ u : Fin (n+1), Refines (fun a : Option A => a.elim z f) (insertRank r u) := by
  classical
  let S := insert (Fin.last n) ((Finset.univ.filter (fun i : Fin n => z ≤ f (r.symm i))).image Fin.castSucc)
  have hex : S.Nonempty := ⟨Fin.last n,Finset.mem_insert_self ..⟩
  let u := S.min' hex
  refine ⟨u,refines_insert ranked z u ?_ ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp (S.min'_mem hex) with hu | hu
    · change u = Fin.last n at hu
      simp [hu]
    · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hu
      have hlt := ranked i (r.symm j) (hi.trans_le (Finset.mem_filter.mp hj).2)
      change j.castSucc = u at he
      rw [← he]
      exact_mod_cast (by simpa using hlt : r i < j)
  · intro j hj
    suffices u ≤ (r j).castSucc from this
    apply S.min'_le _ (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_image.mpr ⟨r j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using hj.le⟩,rfl⟩

theorem refines_insert_tie {A : Type*} {n : ℕ} {f : A → ℝ} {r : A ≃ Fin n}
    (ranked : Refines f r) (a : A) :
    Refines (fun i : Option A => i.elim (f a) f) (insertRank r (r a).castSucc) :=
  refines_insert ranked _ _ (fun i h => ranked i a h) (fun i h => (ranked a i h).le)

/-- Insert a corner at either coordinate of an old mark. In particular this
allows subdivision anywhere along the incoming or outgoing run, even when
other labels use the same coordinate. -/
theorem split_on_level {C R : Type*} [DecidableEq C] (D : Incidence C R)
    {n : ℕ+} (b : Bool) (a : C) {x : C → ℝ} {y : R → ℝ}
    {c : C ≃ Fin n.val} {r : R ≃ Fin n.val} (cx : Refines x c) (ry : Refines y r)
    (u v : ℝ) (tie : u = x a ∨ v = y (D.markRow b a)) :
    ∃ (k : Option C ≃ Fin (n.val+1)) (l : Option R ≃ Fin (n.val+1)),
      Refines (fun t : Option C => t.elim u x) k ∧ Refines (fun t : Option R => t.elim v y) l ∧
      Relation.EqvGen Move (D.grid c r) ((D.split b a).grid (n := n+1) k l) := by
  rcases tie with rfl | rfl
  · obtain ⟨j,hj⟩ := exists_insert_refinement ry v
    exact ⟨_,_,refines_insert_tie cx a,hj,
      D.split_with_adjacent_column b a c r (c a).castSucc j (.inl rfl)⟩
  · obtain ⟨i,hi⟩ := exists_insert_refinement cx u
    exact ⟨_,_,hi,refines_insert_tie ry _,D.split_with_adjacent_row b a c r i _ (.inl rfl)⟩

end Submission.Lib.GridBridgeMovies
