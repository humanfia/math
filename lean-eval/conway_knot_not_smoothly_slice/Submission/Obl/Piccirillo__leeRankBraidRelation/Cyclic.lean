import Submission.Obl.Piccirillo__leeRankBraidRelation.Ports

namespace Submission.Obl.Piccirillo__leeRankBraidRelation

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank

private def shiftMap {n : ℕ} {u v : List ℤ}
    (e : Fin u.length ≃ Fin v.length) (he : ∀ j, v[e j] = u[j])
    (h : ∀ j, e (step j) = step (e j)) : NodeMap (n := n) e :=
  portMap e he (fun p => e p.1) (fun _ _ _ _ => rfl)
    (fun _ j _ _ => by simp only [h])
    (fun t j k hj => by
      simp only [h]
      exact arc_vertical t (e j) k (Or.inr ((he j).symm ▸ hj)))

theorem rank_rotate (n : ℕ) (w : List ℤ) (m : ℕ) (dual : Bool) (k : ℤ) :
    rank (diag n (w.rotate m)) dual k = rank (diag n w) dual k := by
  by_cases h0 : w = []
  · simp [h0]
  let : NeZero w.length := ⟨Nat.ne_of_gt (List.length_pos_iff.mpr h0)⟩
  let e := (finCongr (List.length_rotate (l := w) (n := m))).trans (Equiv.addRight (Fin.ofNat w.length m))
  have val (j : Fin (w.rotate m).length) : (e j).val = (j.val + m) % w.length := by
    simp [e, Fin.add_def]
  have letter (j : Fin (w.rotate m).length) : w[e j] = (w.rotate m)[j] := by
    simp [List.getElem_rotate, val]
  have next (j : Fin (w.rotate m).length) : e (step j) = step (e j) := by
    apply Fin.ext
    simp only [val, step, List.length_rotate, Nat.mod_add_mod]
    congr 1
    omega
  have back_letter (j : Fin w.length) : (w.rotate m)[e.symm j] = w[j] := by
    simpa using (letter (e.symm j)).symm
  have back_next (j : Fin w.length) : e.symm (step j) = step (e.symm j) := by
    apply e.injective
    simp [next]
  apply Relabel.rank_eq (n := n) (u := w.rotate m) (v := w) _ dual k
  exact ⟨e,letter,List.rotate_perm w m,shiftMap e letter next,shiftMap e.symm back_letter back_next,
    fun s p => congrArg (circleOf s) (Prod.ext (e.symm_apply_apply _) rfl),
    fun t p => congrArg (circleOf t) (Prod.ext (e.apply_symm_apply _) rfl)⟩

/-- Changing the cut of the closed word permutes the signed cube and fixes the
alternating evaluations at the vertical resolution. -/
theorem rank_cyclic (n : ℕ) (u v : List ℤ) (dual : Bool) (k : ℤ) :
    rank (diag n (u ++ v)) dual k = rank (diag n (v ++ u)) dual k := by
  simpa only [List.rotate_append_length_eq] using (rank_rotate n (u ++ v) u.length dual k).symm

end Submission.Obl.Piccirillo__leeRankBraidRelation
