-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/TerminalRows.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.GradedTerms

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open scoped Classical
noncomputable section

attribute [local instance] boundaryFintype

def diskRead (n : ℕ) (A : Disk) (fromId : ℕ) (toMatching : ℕ) (ts : List Term) (φ : Fin n → Bool) :=
  SemanticDisk.entries (SemanticDisk.dotCharacter n) (A.vertex fromId).matching toMatching fromId φ ts

def signAt (A : Disk) (i : ℕ) : ℤ := if (A.vertex i).hom % 2 = 0 then 1 else -1

def valueD (n : ℕ) (A B : Disk) (z a : BasisState) : ℂ :=
  let b := (A.vertex z.left).matching
  let s := (B.vertex z.right).matching
  let m := sourceShape A B a b s
  m.trace n a.label z.label (diskRead n A a.left b (A.incoming z.left))
      (fun _ => if a.right = z.right then 1 else 0) +
    m.trace n a.label z.label (fun _ => if a.left = z.left then (signAt A z.left : ℂ) else 0)
      (diskRead n B a.right s (B.incoming z.right))

def valueU (n : ℕ) (A B : Disk) (a : BasisState) : ℂ :=
  (sourceShape A B a A.oriented B.oriented).trace n a.label 0
    (diskRead n A a.left A.oriented A.mark) (diskRead n B a.right B.oriented B.mark)

private theorem one_entry {n : ℕ} (A : Disk) (i j : ℕ) (φ : Fin n → Bool)
    (one : SemanticDisk.dotCharacter n (A.vertex j).matching (A.vertex j).matching 0 φ = 1) :
    diskRead n A i (A.vertex j).matching [⟨j,0,1⟩] φ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst i
    simp [diskRead,SemanticDisk.entries,SemanticDisk.terms,one]
  · simp [diskRead,SemanticDisk.entries,SemanticDisk.terms,Ne.symm h,h]

private theorem scale_trace (m : Matchings) (n x y : ℕ) (f g : (Fin n → Bool) → ℂ) (k : ℂ) :
    k * m.trace n x y f g = m.trace n x y (fun c => k*f c) g := by
  unfold Matchings.trace
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- On a homogeneous source the disk differential is the sum of the two
sewn arrow maps with the homological sign on the second tensor factor. -/
theorem colorDifferential_eq {n : ℕ} (A B : Disk) (q : ℤ) (z a : BasisState)
    (leftOne : ∀ φ, SemanticDisk.dotCharacter n (A.vertex z.left).matching (A.vertex z.left).matching 0 φ = 1)
    (rightOne : ∀ φ, SemanticDisk.dotCharacter n (B.vertex z.right).matching (B.vertex z.right).matching 0 φ = 1) :
    colorDifferential n A B q z a = if grade n A B a 0 q then valueD n A B z a else 0 := by
  let b := (A.vertex z.left).matching
  let s := (B.vertex z.right).matching
  let m := sourceShape A B a b s
  have left := graded_terms n A B q (A.incoming z.left) [⟨z.right,0,1⟩] b s z.label 1 a
  have right := graded_terms n A B q [⟨z.left,0,1⟩] (B.incoming z.right) b s z.label (signAt A z.left) a
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at left right
  dsimp only [colorDifferential]
  change ((A.incoming z.left).map _).sum + ((B.incoming z.right).map _).sum = _
  simp only [b,s,signAt] at left right
  rw [left,right]
  by_cases h : grade n A B a 0 q = true
  · simp only [h,ite_true,Int.cast_one,one_mul]
    change m.trace n a.label z.label _ (diskRead n B a.right s [⟨z.right,0,1⟩]) +
      (signAt A z.left : ℂ) * m.trace n a.label z.label (diskRead n A a.left b [⟨z.left,0,1⟩]) _ = _
    rw [scale_trace]
    have el : diskRead n A a.left b [⟨z.left,0,1⟩] = fun _ => if a.left = z.left then 1 else 0 :=
      funext fun c => one_entry A _ _ c (leftOne c)
    have er : diskRead n B a.right s [⟨z.right,0,1⟩] = fun _ => if a.right = z.right then 1 else 0 :=
      funext fun c => one_entry B _ _ c (rightOne c)
    rw [el,er]
    simp only [mul_ite,mul_one,mul_zero]
    rfl
  · simp [h]

theorem colorMark_eq (n : ℕ) (A B : Disk) (q : ℤ) (a : BasisState) :
    colorMark n A B q a = if grade n A B a 0 q then valueU n A B a else 0 := by
  unfold colorMark
  rw [graded_terms]
  by_cases h : grade n A B a 0 q = true
  · simp only [h,ite_true,Int.cast_one,one_mul]
    rfl
  · simp [h]

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
