import Submission.PanelCartan
import Mathlib.GroupTheory.Coxeter.Matrix

noncomputable section

namespace Submission.PanelCoxeter

open LeanEval.Geometry.SchlafliClassification
open Submission.CoxeterRelations
open Submission.FlagPanels
open Submission.FlagInvariants
open Submission.SymmetryInvariants

/-- The action of a product of symmetries on flags is the successive
action of its right and then its left factor. -/
theorem symmetryToFlag_mul {d : ℕ}
    (P : ConvexPolytope d) (a b : Symmetry P)
    (F : P.Flag) :
    symmetryToFlag P F (a * b) =
      symmetryToFlag P (symmetryToFlag P F b) a := by
  apply flag_eq_of_faces P
  intro k
  change
    ((a.1 : E d → E d) ∘ (b.1 : E d → E d)) ''
        F.face k =
      (a.1 : E d → E d) ''
        ((b.1 : E d → E d) '' F.face k)
  simpa only [Function.comp_def] using
    (Set.image_image (a.1 : E d → E d)
      (b.1 : E d → E d) (F.face k)).symm

@[simp]
theorem symmetryToFlag_one {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag) :
    symmetryToFlag P F (1 : Symmetry P) = F := by
  apply flag_eq_of_faces P
  intro k
  change id '' F.face k = F.face k
  exact Set.image_id (F.face k)

/-- Applying a symmetry and then its inverse returns the original flag. -/
theorem symmetryToFlag_inv_apply {d : ℕ}
    (P : ConvexPolytope d) (a : Symmetry P)
    (F : P.Flag) :
    symmetryToFlag P (symmetryToFlag P F a) a⁻¹ = F := by
  simpa using
    (symmetryToFlag_mul P a⁻¹ a F).symm

@[simp]
theorem symmetryToFlag_panelGenerator {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    symmetryToFlag P F
        (panelGenerator P hP hdiamond F i) =
      adjacentFlag P hdiamond F i :=
  adjacentTransport_mapFlag P hP hdiamond F i

/-- Transporting the base flag conjugates its distinguished panel
generators. -/
theorem panelGenerator_conj {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (a : Symmetry P) (i : Fin d) :
    a * panelGenerator P hP hdiamond F i * a⁻¹ =
      panelGenerator P hP hdiamond
        (symmetryToFlag P F a) i := by
  apply symmetryToFlag_injective P hP
    (symmetryToFlag P F a)
  rw [symmetryToFlag_mul,
    symmetryToFlag_inv_apply,
    symmetryToFlag_mul,
    symmetryToFlag_panelGenerator,
    symmetryToFlag_panelGenerator]
  exact mapFlag_adjacentFlag
    P hdiamond a.1 a.2 F i

/-- Reversing the two panel generators does not change the order of
their product. -/
theorem panelProductOrder_comm {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d) :
    panelProductOrder P hP hdiamond F i j =
      panelProductOrder P hP hdiamond F j i := by
  let a := panelGenerator P hP hdiamond F i
  let b := panelGenerator P hP hdiamond F j
  have hconj : SemiconjBy b (a * b) (b * a) := by
    rw [SemiconjBy, mul_assoc]
  exact SemiconjBy.orderOf_eq b hconj

/-- The panel-product orders, hence the Coxeter matrix, are independent
of the chosen base flag up to symmetry transport. -/
theorem panelProductOrder_transport {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (a : Symmetry P) (i j : Fin d) :
    panelProductOrder P hP hdiamond
        (symmetryToFlag P F a) i j =
      panelProductOrder P hP hdiamond F i j := by
  let si := panelGenerator P hP hdiamond F i
  let sj := panelGenerator P hP hdiamond F j
  have hi := panelGenerator_conj
    P hP hdiamond F a i
  have hj := panelGenerator_conj
    P hP hdiamond F a j
  unfold panelProductOrder
  rw [← hi, ← hj]
  have hproduct :
      (a * si * a⁻¹) * (a * sj * a⁻¹) =
        a * (si * sj) * a⁻¹ := by
    group
  rw [hproduct]
  have hconj :
      SemiconjBy a (si * sj)
        (a * (si * sj) * a⁻¹) := by
    rw [SemiconjBy]
    group
  exact (SemiconjBy.orderOf_eq a hconj).symm

/-- The product of generators at any two distinct ranks is nontrivial. -/
theorem panelGenerator_mul_ne_one_of_ne {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) {i j : Fin d} (hij : i ≠ j) :
    panelGenerator P hP hdiamond F i *
        panelGenerator P hP hdiamond F j ≠
      1 := by
  let a := panelGenerator P hP hdiamond F i
  let b := panelGenerator P hP hdiamond F j
  have habne : a ≠ b :=
    panelGenerator_ne_of_ne P hP hdiamond F hij
  intro hab
  apply habne
  calc
    a = a * 1 := (mul_one a).symm
    _ = a * (b * b) := by
      rw [panelGenerator_mul_self P hP hdiamond F j]
    _ = (a * b) * b := by rw [mul_assoc]
    _ = 1 * b := by rw [hab]
    _ = b := one_mul b

@[simp]
theorem panelProductOrder_diagonal {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    panelProductOrder P hP hdiamond F i i = 1 := by
  unfold panelProductOrder
  rw [panelGenerator_mul_self P hP hdiamond F i]
  exact orderOf_one

theorem panelProductOrder_ne_one {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) {i j : Fin d} (hij : i ≠ j) :
    panelProductOrder P hP hdiamond F i j ≠ 1 := by
  intro horder
  apply panelGenerator_mul_ne_one_of_ne
    P hP hdiamond F hij
  exact orderOf_eq_one_iff.mp horder

/-- An off-diagonal Schläfli entry is at least two. -/
theorem two_le_panelProductOrder_of_ne {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) {i j : Fin d} (hij : i ≠ j) :
    2 ≤ panelProductOrder P hP hdiamond F i j := by
  have hpos :=
    Submission.CoxeterRelations.panelProductOrder_pos
      P hP hdiamond F i j
  have hone :=
    panelProductOrder_ne_one P hP hdiamond F hij
  omega

/-- The orders of products of distinguished panel generators form the
Coxeter matrix associated to the base flag. -/
noncomputable def panelCoxeterMatrix {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) :
    CoxeterMatrix (Fin d) where
  M i j := panelProductOrder P hP hdiamond F i j
  isSymm := Matrix.IsSymm.ext (fun i j =>
    panelProductOrder_comm P hP hdiamond F j i)
  diagonal := panelProductOrder_diagonal P hP hdiamond F
  off_diagonal := fun _ _ hij =>
    panelProductOrder_ne_one P hP hdiamond F hij

@[simp]
theorem panelCoxeterMatrix_apply {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d) :
    panelCoxeterMatrix P hP hdiamond F i j =
      panelProductOrder P hP hdiamond F i j :=
  rfl

theorem panelCoxeterMatrix_transport {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (a : Symmetry P) :
    panelCoxeterMatrix P hP hdiamond
        (symmetryToFlag P F a) =
      panelCoxeterMatrix P hP hdiamond F := by
  ext i j
  exact panelProductOrder_transport
    P hP hdiamond F a i j

/-- Flag transitivity makes the distinguished Coxeter matrix independent
of the chosen base flag, not merely invariant under a named symmetry. -/
theorem panelCoxeterMatrix_eq_of_flags {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F G : P.Flag) :
    panelCoxeterMatrix P hP hdiamond F =
      panelCoxeterMatrix P hP hdiamond G := by
  obtain ⟨a, ha⟩ :=
    symmetryToFlag_surjective P hP F G
  rw [← ha]
  exact
    (panelCoxeterMatrix_transport
      P hP hdiamond F a).symm

/-- Entries away from the string diagonal are two. -/
theorem panelCoxeterMatrix_eq_two_of_separated {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d)
    (hij : i.val + 1 < j.val) :
    panelCoxeterMatrix P hP hdiamond F i j = 2 :=
  panelGenerator_mul_orderOf_of_separated
    P hP hdiamond F i j hij

end Submission.PanelCoxeter
