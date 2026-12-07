-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive00
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RowCombination

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-! An integral primitive of twice the reduced all-unit row, in bidegree (1,1). -/

def primitive : Witness :=
    witness00 ++ witness01 ++ witness02 ++ witness03 ++ witness04 ++
    witness05 ++ witness06 ++ witness07 ++ witness08 ++ witness09 ++
    witness10 ++ witness11 ++ witness12 ++ witness13 ++ witness14 ++
    witness15 ++ witness16 ++ witness17 ++ witness18 ++ witness19

private def totalImage : Chain :=
    image00 ++ image01 ++ image02 ++ image03 ++ image04 ++
    image05 ++ image06 ++ image07 ++ image08 ++ image09 ++
    image10 ++ image11 ++ image12 ++ image13 ++ image14 ++
    image15 ++ image16 ++ image17 ++ image18 ++ image19

theorem primitive_graded : primitive.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  simp only [primitive, List.all_append,
    graded00, graded01, graded02, graded03, graded04, graded05, graded06, graded07, graded08, graded09, graded10, graded11, graded12, graded13, graded14, graded15, graded16, graded17, graded18, graded19, Bool.and_self]

theorem primitive_live : primitive.all
    (fun t => leftTable.live t.1.left && rightTable.live t.1.right) = true := by
  decide +kernel

private theorem pageSum (k : Key) : sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 primitive) k = sumAt totalImage k := by
  simp only [primitive, totalImage, applyWitness_append, sumAt_append,
    image00_eq, image01_eq, image02_eq, image03_eq, image04_eq, image05_eq, image06_eq, image07_eq, image08_eq, image09_eq, image10_eq, image11_eq, image12_eq, image13_eq, image14_eq, image15_eq, image16_eq, image17_eq, image18_eq, image19_eq]

theorem primitive_closes (k : Key) :
    (primitive.map fun t => t.2 * sumAt (differentialRow 12 leftTable.disk rightTable.disk 1 t.1) k).sum =
      2 * sumAt (markedRow 12 leftTable.disk rightTable.disk 1) k := by
  rw [← sumAt_applyWitness, pageSum, ← sumAt_scale]
  exact equalRows_sound (by decide +kernel) k

/-- Only the differential rows used by the integer certificate need
to be realized in the rational matrix. -/
theorem primitive_matrix_on {I J : Type*} [Fintype J] (D : Matrix J I ℚ)
    (U : Matrix Unit I ℚ) (column : I → Key)
    (rows : ∀ t ∈ primitive, ∃ j, ∀ i,
      D j i = (sumAt (differentialRow 12 leftTable.disk rightTable.disk 1 t.1) (column i) : ℚ))
    (mark : ∀ i, U () i = (sumAt (markedRow 12 leftTable.disk rightTable.disk 1) (column i) : ℚ)) :
    ∃ f : Matrix Unit J ℚ, f * D = U := by
  obtain ⟨f,hf⟩ := rational_row_combination D column
    (differentialRow 12 leftTable.disk rightTable.disk 1) primitive rows
  refine ⟨(2 : ℚ)⁻¹ • f, ?_⟩
  ext ⟨⟩ i
  rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, hf, primitive_closes, mark, Int.cast_mul]
  norm_num
  ring

/-- Transfer the checked integral identity to the actual finite matrix once
its differential and mark are read in the closure coordinates. -/
theorem primitive_matrix {I J : Type*} [Fintype J] (D : Matrix J I ℚ)
    (U : Matrix Unit I ℚ) (column : I → Key)
    (rows : ∀ z : BasisState, leftTable.live z.left → rightTable.live z.right →
      grade 12 leftTable.disk rightTable.disk z 1 1 →
      ∃ j, ∀ i, D j i = (sumAt (differentialRow 12 leftTable.disk rightTable.disk 1 z) (column i) : ℚ))
    (mark : ∀ i, U () i = (sumAt (markedRow 12 leftTable.disk rightTable.disk 1) (column i) : ℚ)) :
    ∃ f : Matrix Unit J ℚ, f * D = U := by
  apply primitive_matrix_on D U column _ mark
  intro t ht
  have hab := (List.all_eq_true.mp primitive_live) t ht
  simp only [Bool.and_eq_true] at hab
  exact rows t.1 hab.1 hab.2 ((List.all_eq_true.mp primitive_graded) t ht)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
