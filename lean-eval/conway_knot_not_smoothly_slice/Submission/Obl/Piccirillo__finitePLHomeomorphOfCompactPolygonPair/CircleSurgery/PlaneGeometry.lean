import Mathlib
import LeanPool.Schoenflies.Curve

/-! The two component sets use the definitions from LeanPool.Schoenflies,
file LeanPool/Schoenflies/CrosscutCells.lean. The planar inputs have a witness
in the accepted collared-solid-torus theorem's Schoenflies modules. -/
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry

open Set Bornology Metric Schoenflies

/-- A point is inside if its component in the complement is bounded. -/
def inside (C : Set Plane) : Set Plane := {x | x ∉ C ∧ IsBounded (connectedComponentIn Cᶜ x)}

/-- A point is outside if its component in the complement is unbounded. -/
def outside (C : Set Plane) : Set Plane := {x | x ∉ C ∧ ¬ IsBounded (connectedComponentIn Cᶜ x)}

/-- The closed region enclosed by a simple plane curve. -/
def jordanRegion (C : Set Plane) : Set Plane := C ∪ inside C

theorem inside_union_outside (C : Set Plane) : inside C ∪ outside C = Cᶜ := by
  ext x
  simp only [inside, outside, mem_union, mem_ofPred_eq, mem_compl_iff]
  tauto

theorem disjoint_inside_outside {C : Set Plane} : Disjoint (inside C) (outside C) :=
  disjoint_left.mpr (fun _ hin hout => hout.2 hin.2)

/-- The separation properties of the two complementary regions of a Jordan curve. -/
structure Regions (C : Set Plane) : Prop where
  isConnected_inside : IsConnected (inside C)
  isConnected_outside : IsConnected (outside C)
  isOpen_inside : IsOpen (inside C)
  isOpen_outside : IsOpen (outside C)
  frontier_inside : frontier (inside C) = C
  frontier_outside : frontier (outside C) = C
  not_isBounded_outside : ¬IsBounded (outside C)

/-- The planar Jordan and Schoenflies facts used by disk surgery. -/
class JordanTheorems : Prop where
  separates {C : Set Plane} : IsJordanCurve C → Regions C
  extend {C D : Set Plane} : IsJordanCurve C → IsJordanCurve D →
    ∀ h : C ≃ₜ D, ∃ F : Plane ≃ₜ Plane, ∀ x : C, F x = h x
  inside_image (F : Plane ≃ₜ Plane) (C : Set Plane) : F '' inside C = inside (F '' C)
  unit_jordan : IsJordanCurve (sphere (0 : Plane) 1)
  unit_inside : inside (sphere (0 : Plane) 1) = ball 0 1

variable [j : JordanTheorems]
include j

theorem jordan_curve_isSeparating {C : Set Plane} (h : IsJordanCurve C) : Regions C := j.separates h

theorem jordan_schoenflies_of_homeomorph {C D : Set Plane} (hC : IsJordanCurve C)
    (hD : IsJordanCurve D) (h : C ≃ₜ D) : ∃ F : Plane ≃ₜ Plane, ∀ x : C, F x = h x :=
  j.extend hC hD h

theorem image_inside (F : Plane ≃ₜ Plane) (C : Set Plane) : F '' inside C = inside (F '' C) :=
  j.inside_image F C

theorem image_jordanRegion (F : Plane ≃ₜ Plane) (C : Set Plane) :
    F '' jordanRegion C = jordanRegion (F '' C) := by
  rw [jordanRegion,image_union,j.inside_image,jordanRegion]

theorem isJordanCurve_sphere : IsJordanCurve (sphere (0 : Plane) 1) := j.unit_jordan

theorem inside_sphere : inside (sphere (0 : Plane) 1) = ball 0 1 := j.unit_inside

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.jordanRegion_eq_closure, obligation o106, Submission/Obl/hs_surface_circle_finite_position/CrosscutRegions.lean:12-16, lib 73afa41051ce.
theorem jordanRegion_eq_closure {C : Set Plane} (h : IsJordanCurve C) :
    jordanRegion C = closure (inside C) := by
  rw [jordanRegion,closure_eq_self_union_frontier,(j.separates h).frontier_inside,union_comm]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry
