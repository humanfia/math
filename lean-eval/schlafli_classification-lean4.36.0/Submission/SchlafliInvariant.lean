import Submission.AdjacentPanels
import Submission.FlagExistence
import Submission.PanelExistence

noncomputable section

namespace Submission.SchlafliInvariant

open LeanEval.Geometry.SchlafliClassification
open Submission.AdjacentPanels
open Submission.FlagExistence
open Submission.FlagPanels
open Submission.PanelCoxeter
open Submission.PanelExistence
open Submission.CoxeterRelations

/-- A canonical complete flag of a regular polytope.  Its existence is
geometric rather than an extra assumption in the definition of regularity. -/
noncomputable def regularBaseFlag {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular) :
    P.Flag :=
  completeFlag P hP.1

/-- The canonical diamond witness used to define the distinguished panel
generators. -/
theorem regularDiamond {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular) :
    HasDiamondPanels P :=
  hasDiamondPanels_of_regular P hP

/-- The Coxeter matrix attached to the canonical flag of a regular
polytope. -/
noncomputable def regularCoxeterMatrix {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular) :
    CoxeterMatrix (Fin d) :=
  panelCoxeterMatrix P hP (regularDiamond P hP)
    (regularBaseFlag P hP)

@[simp]
theorem regularCoxeterMatrix_apply {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (i j : Fin d) :
    regularCoxeterMatrix P hP i j =
      panelProductOrder P hP (regularDiamond P hP)
        (regularBaseFlag P hP) i j :=
  rfl

/-- The left rank of an adjacent pair, indexed by `Fin (d - 1)`. -/
def leftRank {d : ℕ} (i : Fin (d - 1)) : Fin d :=
  ⟨i.val, by omega⟩

/-- The right rank of an adjacent pair, indexed by `Fin (d - 1)`. -/
def rightRank {d : ℕ} (i : Fin (d - 1)) : Fin d :=
  ⟨i.val + 1, by omega⟩

@[simp]
theorem leftRank_val {d : ℕ} (i : Fin (d - 1)) :
    (leftRank i).val = i.val :=
  rfl

@[simp]
theorem rightRank_val {d : ℕ} (i : Fin (d - 1)) :
    (rightRank i).val = i.val + 1 :=
  rfl

theorem leftRank_succ_eq_rightRank_val {d : ℕ}
    (i : Fin (d - 1)) :
    (leftRank i).val + 1 = (rightRank i).val :=
  rfl

/-- The finite Schläfli symbol: the orders of the products of panel
reflections at consecutive ranks. -/
noncomputable def schlafliSymbol {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular) :
    Fin (d - 1) → ℕ :=
  fun i =>
    regularCoxeterMatrix P hP (leftRank i) (rightRank i)

@[simp]
theorem schlafliSymbol_apply {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (i : Fin (d - 1)) :
    schlafliSymbol P hP i =
      panelProductOrder P hP (regularDiamond P hP)
        (regularBaseFlag P hP) (leftRank i) (rightRank i) :=
  rfl

/-- Every entry of the Schläfli symbol is at least three. -/
theorem three_le_schlafliSymbol {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (i : Fin (d - 1)) :
    3 ≤ schlafliSymbol P hP i := by
  exact
    three_le_panelProductOrder_of_adjacent
      P hP (regularDiamond P hP)
        (regularBaseFlag P hP)
        (leftRank_succ_eq_rightRank_val i)

/-- Entries of the canonical Coxeter matrix strictly away from adjacent
ranks are two. -/
theorem regularCoxeterMatrix_eq_two_of_separated {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (i j : Fin d) (hij : i.val + 1 < j.val) :
    regularCoxeterMatrix P hP i j = 2 :=
  panelCoxeterMatrix_eq_two_of_separated
    P hP (regularDiamond P hP)
      (regularBaseFlag P hP) i j hij

/-- The canonical matrix agrees with the matrix computed from any other
base flag, after proof-irrelevant identification of diamond witnesses. -/
theorem regularCoxeterMatrix_eq_of_flag {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag) :
    regularCoxeterMatrix P hP =
      panelCoxeterMatrix P hP hdiamond F := by
  have hd :
      regularDiamond P hP = hdiamond :=
    Subsingleton.elim _ _
  subst hdiamond
  exact
    panelCoxeterMatrix_eq_of_flags
      P hP (regularDiamond P hP)
        (regularBaseFlag P hP) F

end Submission.SchlafliInvariant
