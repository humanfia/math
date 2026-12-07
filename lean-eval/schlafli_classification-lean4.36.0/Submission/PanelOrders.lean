import Submission.PanelReflections

noncomputable section

namespace Submission.PanelOrders

open LeanEval.Geometry.SchlafliClassification
open Submission.CoxeterRelations
open Submission.FlagPanels
open Submission.PanelNormals
open Submission.PanelReflections
open Submission.SymmetryInvariants

/-- Taking the linear part at the common fixed vertex centroid is a
homomorphism from the symmetry group to the orthogonal group. -/
noncomputable def symmetryLinearHom {d : ℕ}
    (P : ConvexPolytope d) :
    Symmetry P →* (E d ≃ₗᵢ[ℝ] E d) where
  toFun φ := φ.1.linearIsometryEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The linear action of the symmetry group is faithful: every symmetry
fixes the vertex centroid, so its translation part is determined by its
linear part. -/
theorem symmetryLinearHom_injective {d : ℕ}
    (P : ConvexPolytope d) :
    Function.Injective (symmetryLinearHom P) := by
  intro φ ψ hlinear
  apply Subtype.ext
  apply AffineIsometryEquiv.ext
  intro x
  have hφ :=
    symmetry_centered_apply P φ.1 φ.2 x
  have hψ :=
    symmetry_centered_apply P ψ.1 ψ.2 x
  have hx :=
    LinearIsometryEquiv.congr_fun hlinear
      (x - vertexCentroid P)
  change
    φ.1.linearIsometryEquiv (x - vertexCentroid P) =
      ψ.1.linearIsometryEquiv (x - vertexCentroid P) at hx
  rw [hφ, hψ] at hx
  exact sub_left_injective hx

@[simp]
theorem symmetryLinearHom_panelGenerator {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    symmetryLinearHom P
        (panelGenerator P hP hdiamond F i) =
      (panelHyperplane P hP hdiamond F i).reflection :=
  adjacentTransport_linear_eq_reflection
    P hP hdiamond F i

/-- The Schläfli entry defined in the finite symmetry group is the
order of the corresponding product of orthogonal reflections. -/
theorem panelReflections_orderOf {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d) :
    orderOf
        ((panelHyperplane P hP hdiamond F i).reflection *
          (panelHyperplane P hP hdiamond F j).reflection) =
      panelProductOrder P hP hdiamond F i j := by
  simpa [panelProductOrder] using
    orderOf_injective
      (symmetryLinearHom P)
      (symmetryLinearHom_injective P)
      (panelGenerator P hP hdiamond F i *
        panelGenerator P hP hdiamond F j)

/-- Forgetting norm preservation gives an injective homomorphism from the
orthogonal group to the general linear group. -/
def linearIsometryToLinearEquivHom {d : ℕ} :
    (E d ≃ₗᵢ[ℝ] E d) →* (E d ≃ₗ[ℝ] E d) where
  toFun φ := φ.toLinearEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The product order can therefore be computed with Mathlib's algebraic
reflection API and the normalized panel coroots. -/
theorem modulePanelReflections_orderOf {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d) :
    orderOf
        (Module.reflection
            (panelCoroot_apply_self P hP hdiamond F i) *
          Module.reflection
            (panelCoroot_apply_self P hP hdiamond F j)) =
      panelProductOrder P hP hdiamond F i j := by
  calc
    orderOf
        (Module.reflection
            (panelCoroot_apply_self P hP hdiamond F i) *
          Module.reflection
            (panelCoroot_apply_self P hP hdiamond F j)) =
        orderOf
          (linearIsometryToLinearEquivHom
            ((panelHyperplane P hP hdiamond F i).reflection *
              (panelHyperplane P hP hdiamond F j).reflection)) := by
            rw [map_mul]
            change
              orderOf
                  (Module.reflection
                      (panelCoroot_apply_self P hP hdiamond F i) *
                    Module.reflection
                      (panelCoroot_apply_self P hP hdiamond F j)) =
                orderOf
                  ((panelHyperplane P hP hdiamond F i).reflection.toLinearEquiv *
                    (panelHyperplane P hP hdiamond F j).reflection.toLinearEquiv)
            rw [panelReflection_toLinearEquiv P hP hdiamond F i,
              panelReflection_toLinearEquiv P hP hdiamond F j]
    _ = orderOf
          ((panelHyperplane P hP hdiamond F i).reflection *
            (panelHyperplane P hP hdiamond F j).reflection) :=
      orderOf_injective
        linearIsometryToLinearEquivHom
        LinearIsometryEquiv.toLinearEquiv_injective
        _
    _ = panelProductOrder P hP hdiamond F i j :=
      panelReflections_orderOf P hP hdiamond F i j

end Submission.PanelOrders
