-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Queries.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Entries
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.SewnEntry

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

structure Matchings where
  leftSource : ℕ
  leftTarget : ℕ
  rightSource : ℕ
  rightTarget : ℕ
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def Matchings.layout (m : Matchings) (n : ℕ) :=
  Closing.layout n m.leftSource m.leftTarget m.rightSource m.rightTarget

def Matchings.edges (m : Matchings) (n : ℕ) :=
  PortColors.edges n [m.leftSource,m.leftTarget,m.rightSource,m.rightTarget]

def Matchings.check (m : Matchings) (n : ℕ) := (m.layout n).sewnCheck (m.edges n)

/-- A lower generator can contribute only when it has degree zero and its
required X count is an integer between zero and its number of circles. -/
def eligible (n : ℕ) (A B : Disk) (q : ℤ) (i j : ℕ) : Bool :=
  let a := A.vertex i
  let b := B.vertex j
  let size := (reader n).count a.matching b.matching
  let deg := a.quantum + b.quantum + (size : ℤ) - q
  a.hom + b.hom == 0 && 0 ≤ deg && deg ≤ 2*(size : ℤ) && deg%2 == 0

theorem eligible_of_grade {n : ℕ} {A B : Disk} {q : ℤ} {z : BasisState}
    (h : grade n A B z 0 q = true) : eligible n A B q z.left z.right = true := by
  simp only [grade, Reader.grade, Bool.and_eq_true, beq_iff_eq,decide_eq_true_eq] at h
  have hx := pop_le_of_lt h.1.2
  simp only [eligible, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

def arrowMatchings (A B : Disk) (u v : Term) (b s : ℕ) : Matchings :=
  ⟨(A.vertex u.src).matching,b,(B.vertex v.src).matching,s⟩

def arrowCovered (catalog : List Matchings) (n : ℕ) (A B : Disk) (q : ℤ) (u v : Term) (b s : ℕ) :=
  !eligible n A B q u.src v.src || catalog.contains (arrowMatchings A B u v b s)

def rowCovered (catalog : List Matchings) (n : ℕ) (A B : Disk) (q : ℤ) (z : BasisState) :=
  let a := (A.vertex z.left).matching
  let b := (B.vertex z.right).matching
  (A.incoming z.left).all (fun u => arrowCovered catalog n A B q u ⟨z.right,0,1⟩ a b) &&
    (B.incoming z.right).all (fun v => arrowCovered catalog n A B q ⟨z.left,0,1⟩ v a b)

def markCovered (catalog : List Matchings) (n : ℕ) (A B : Disk) (q : ℤ) :=
  A.mark.all fun u => B.mark.all fun v => arrowCovered catalog n A B q u v A.oriented B.oriented

/-- The coefficient in the common port-color basis, transformed to the
ordinary input and output labels at the specified source grading. -/
noncomputable def colorArrow (n : ℕ) (A B : Disk) (q : ℤ) (u v : Term)
    (b s y : ℕ) (factor : ℤ) (z : BasisState) : ℂ :=
  if z.left = u.src ∧ z.right = v.src ∧ grade n A B z 0 q then
    let m := arrowMatchings A B u v b s
    (factor*u.coeff*v.coeff : ℤ) * (m.layout n).colorEntry (m.edges n) u.dots v.dots z.label y
  else 0

theorem cast_surfaceRow {catalog : List Matchings} {n : ℕ} {A B : Disk} {q : ℤ} {u v : Term}
    {b s : ℕ} (y : ℕ) (factor : ℤ) (z : BasisState)
    (valid : ∀ m ∈ catalog, m.check n = true)
    (covered : arrowCovered catalog n A B q u v b s = true) :
    (sumAt ((reader n).surfaceRow A B q u v b s y factor) z.key : ℂ) =
      colorArrow n A B q u v b s y factor z := by
  rw [Reader.surfaceRow_entry,colorArrow]
  simp only [grade]
  split_ifs with h
  · let m := arrowMatchings A B u v b s
    have he := eligible_of_grade h.2.2
    rw [h.1,h.2.1] at he
    have mem : m ∈ catalog := by simpa [arrowCovered,he,m] using covered
    have hs := (m.layout n).sewn_of_check _ (valid m mem)
    push_cast
    rw [← (m.layout n).entry_eq_port_sum _ hs]
    rfl
  · norm_num

noncomputable def colorDifferential (n : ℕ) (A B : Disk) (q : ℤ) (z a : BasisState) : ℂ :=
  let b := (A.vertex z.left).matching
  let s := (B.vertex z.right).matching
  ((A.incoming z.left).map fun u => colorArrow n A B q u ⟨z.right,0,1⟩ b s z.label 1 a).sum +
  ((B.incoming z.right).map fun v => colorArrow n A B q ⟨z.left,0,1⟩ v b s z.label
    (if (A.vertex z.left).hom % 2 = 0 then 1 else -1) a).sum

noncomputable def colorMark (n : ℕ) (A B : Disk) (q : ℤ) (a : BasisState) : ℂ :=
  (A.mark.map fun u => (B.mark.map fun v =>
    colorArrow n A B q u v A.oriented B.oriented 0 1 a).sum).sum

theorem cast_differentialRow {catalog : List Matchings} {n : ℕ} {A B : Disk} {q : ℤ} {z : BasisState}
    (a : BasisState) (valid : ∀ m ∈ catalog, m.check n = true)
    (covered : rowCovered catalog n A B q z = true) :
    (sumAt (differentialRow n A B q z) a.key : ℂ) = colorDifferential n A B q z a := by
  simp only [rowCovered,Bool.and_eq_true,List.all_eq_true] at covered
  simp only [differentialRow, Reader.differentialRow, sumAt_append, sumAt_flatMap, Int.cast_add,
    Int.cast_list_sum, List.map_map,colorDifferential]
  congr 1 <;> apply congrArg List.sum <;> apply List.map_congr_left
  · intro u hu
    exact cast_surfaceRow _ _ _ valid (covered.1 u hu)
  · intro v hv
    exact cast_surfaceRow _ _ _ valid (covered.2 v hv)

theorem cast_markedRow {catalog : List Matchings} {n : ℕ} {A B : Disk} {q : ℤ} (a : BasisState)
    (valid : ∀ m ∈ catalog, m.check n = true)
    (covered : markCovered catalog n A B q = true) :
    (sumAt (markedRow n A B q) a.key : ℂ) = colorMark n A B q a := by
  simp only [markCovered,List.all_eq_true] at covered
  simp only [markedRow,Reader.markedRow,sumAt_flatMap,Int.cast_list_sum,
    List.map_map,colorMark]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  simp only [Function.comp_apply,Int.cast_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  exact cast_surfaceRow _ _ _ valid (covered u hu v hv)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
