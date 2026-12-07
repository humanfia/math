-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/GradedTerms.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.DiskCharacters

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open scoped Classical
noncomputable section

private theorem sum_filtered (xs : List Term) (i : ℕ) (f : Term → ℂ) :
    ((xs.filter fun a => a.src == i).map f).sum =
      (xs.map fun a => if i = a.src then f a else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : i = x.src
    · have he : (x.src == i) = true := beq_iff_eq.mpr h.symm
      simp only [List.filter_cons,he,ite_true,List.map_cons,List.sum_cons,ih,ite_eq_left h]
    · have he : (x.src == i) = false := by simpa using Ne.symm h
      simp only [List.filter_cons,he,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,ih,
        ite_eq_right h,zero_add]

private theorem pair_filtered (xs ys : List Term) (i j : ℕ) (f : Term → Term → ℂ) (c : ℂ) :
    c * ((xs.filter fun a => a.src == i).map fun u =>
      ((ys.filter fun a => a.src == j).map (f u)).sum).sum =
      (xs.map fun u => (ys.map fun v => if i = u.src ∧ j = v.src then c * f u v else 0).sum).sum := by
  rw [← List.sum_map_mul_left, sum_filtered]
  congr 1
  apply List.map_congr_left
  intro u _
  by_cases h : i = u.src
  · simp only [h,true_and,ite_true]
    rw [← List.sum_map_mul_left,sum_filtered]
  · simp [h]

def sourceShape (A B : Disk) (z : BasisState) (b s : ℕ) : Matchings :=
  ⟨(A.vertex z.left).matching,b,(B.vertex z.right).matching,s⟩

/-- The graded sum of monomials in any two incoming lists reads their
Fourier-conjugated product at the specified source IDs. -/
theorem graded_terms (n : ℕ) (A B : Disk) (q : ℤ) (ls rs : List Term)
    (b s y : ℕ) (factor : ℤ) (z : BasisState) :
    (ls.map fun u => (rs.map fun v => colorArrow n A B q u v b s y factor z).sum).sum =
      if grade n A B z 0 q then
        let m := sourceShape A B z b s
        (factor : ℂ) * m.trace n z.label y
          (fun c => SemanticDisk.entries (SemanticDisk.dotCharacter n) m.leftSource b z.left c ls)
          (fun c => SemanticDisk.entries (SemanticDisk.dotCharacter n) m.rightSource s z.right c rs)
      else 0 := by
  let m := sourceShape A B z b s
  by_cases h : grade n A B z 0 q = true
  · rw [ite_eq_left h]
    change _ = (factor : ℂ) * m.trace n z.label y
      (fun c => SemanticDisk.entries (SemanticDisk.dotCharacter n) m.leftSource m.leftTarget z.left c ls)
      (fun c => SemanticDisk.entries (SemanticDisk.dotCharacter n) m.rightSource m.rightTarget z.right c rs)
    unfold SemanticDisk.entries
    rw [m.trace_terms, pair_filtered]
    congr 1
    apply List.map_congr_left
    intro u _
    congr 1
    apply List.map_congr_left
    intro v _
    by_cases matchIds : z.left = u.src ∧ z.right = v.src
    · have eq : arrowMatchings A B u v b s = m := by
        simp [arrowMatchings,m,sourceShape,matchIds.1,matchIds.2]
      simp only [colorArrow,matchIds.1,matchIds.2,h,and_self,ite_true,Int.cast_mul,eq]
      ring
    · simp [colorArrow,h,matchIds]
  · simp [colorArrow,h]

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
