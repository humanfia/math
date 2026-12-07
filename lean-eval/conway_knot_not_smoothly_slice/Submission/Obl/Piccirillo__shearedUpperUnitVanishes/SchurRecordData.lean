-- The numerical record fields and their separate import follow this LOT tree,
-- o145/x0319 at 99e73018, SchurRecordData.lean and SchurPivotData.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Packed
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurViewData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSurface

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

/-- Check the matching involution at each port and the sizes of its identity faces. -/
def pivotNameCheck (n w : ℕ) : Bool :=
  (List.range n).all (fun i =>
    let j := DiskReplay.mate w i
    decide (j < n ∧ DiskReplay.mate w j = i ∧ j ≠ i)) &&
  (DiskReplay.components n (DiskReplay.pairs n w ++ DiskReplay.pairs n w)).all
    (fun p => (List.range n).countP p.2.testBit ≤ 2)

/-- Every nonempty entry in the pattern directory denotes a valid pivot matching. -/
def Stage.namesOK (S : Stage) : Bool :=
  (List.range 256).all fun m =>
    let w := readBank S.patterns m
    w == 0 || pivotNameCheck S.boundarySize w

def Stage.pivotNames (S : Stage) : Bool :=
  (List.range S.count).all fun j => S.rawMatching (S.pivot j).lower != 0

structure Stage.Names (S : Stage) : Prop where
  directory : S.namesOK = true
  pivots : S.pivotNames = true

/-- Read the same geometric product directory in the crossing and Schur formats. -/
def Stage.productData (S : Stage) : DiskReplay.Products.Stage :=
  ⟨S.boundarySize,S.patterns,S.lookup.bits,S.lookup.slots⟩

abbrev MarkBound (t : DiskReplay.Table) := ∀ a ∈ (view t).mark, a.dots < 128

def markOK (t : DiskReplay.Table) := (view t).mark.all (fun a => a.dots < 128)

theorem boundOfMarkOK {t : DiskReplay.Table} (h : markOK t = true) : MarkBound t :=
  fun a ha => of_decide_eq_true (List.all_eq_true.mp h a ha)

/-- The pivot schedule, its two endpoint matrices and its multiplication
table have the same numerical data as one concrete crossing step. -/
structure Record (S : Stage) (p : DiskReplay.Products.Stage) (x y : DiskReplay.Table) : Prop where
  certified : S.Certified
  input : S.ViewChecked false (view x)
  output : S.ViewChecked true (view y)
  names : S.Names
  product : S.productData = p
  xmark : MarkBound x
  ymark : MarkBound y

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
