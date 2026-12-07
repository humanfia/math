-- Adapted from: here:o200
-- Finite coefficient and reflection helpers developed by x0769.
import Submission.Lib.HS304FiniteConstantForms
import Mathlib.LinearAlgebra.QuadraticForm.Real

set_option autoImplicit false
set_option maxHeartbeats 60000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304FiniteCoefficientForms

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- The quadratic form belonging to the actual finite coefficient pairing. -/
def coefficientQuadratic (V : FGModuleCat.{0} ℝ)
    (b : V ≅ finiteVectorDual.obj (op V)) : QuadraticForm ℝ V :=
  LinearMap.BilinMap.toQuadraticMap (show LinearMap.BilinForm ℝ V from b.hom.hom.hom)

theorem coefficientPairing_symmetric (V : FGModuleCat.{0} ℝ)
    (b : V ≅ finiteVectorDual.obj (op V))
    (hb : b.hom = (finiteVectorBidual.app V).hom ≫ finiteVectorDual.map b.hom.op)
    (x y : V) : b.hom.hom.hom x y = b.hom.hom.hom y x := by
  have h := congrArg (fun f : V ⟶ finiteVectorDual.obj (op V) => f.hom.hom x y) hb
  exact h

theorem associated_coefficientQuadratic (V : FGModuleCat.{0} ℝ)
    (b : V ≅ finiteVectorDual.obj (op V))
    (hb : b.hom = (finiteVectorBidual.app V).hom ≫ finiteVectorDual.map b.hom.op) :
    QuadraticMap.associated (R := ℝ) (coefficientQuadratic V b) = b.hom.hom.hom :=
  QuadraticMap.associated_left_inverse ℝ (coefficientPairing_symmetric V b hb)

theorem coefficientPairing_separating (V : FGModuleCat.{0} ℝ)
    (b : V ≅ finiteVectorDual.obj (op V)) : b.hom.hom.hom.SeparatingLeft := by
  intro x hx
  have hx' : b.hom.hom.hom x = 0 := LinearMap.ext hx
  have hi := congrArg (fun f : V ⟶ V => f.hom.hom x) b.hom_inv_id
  change b.inv.hom.hom (b.hom.hom.hom x) = x at hi
  rw [hx', map_zero] at hi
  exact hi.symm

/-- Polarization turns a quadratic isometry into the actual categorical
finite-vector pairing isometry. -/
theorem coefficientPairing_isometry_of_quadratic
    (V W : FGModuleCat.{0} ℝ)
    (b : V ≅ finiteVectorDual.obj (op V)) (c : W ≅ finiteVectorDual.obj (op W))
    (hb : b.hom = (finiteVectorBidual.app V).hom ≫ finiteVectorDual.map b.hom.op)
    (hc : c.hom = (finiteVectorBidual.app W).hom ≫ finiteVectorDual.map c.hom.op)
    (e : (coefficientQuadratic V b).IsometryEquiv (coefficientQuadratic W c)) :
    e.toLinearEquiv.toFGModuleCatIso.hom ≫ c.hom ≫
      finiteVectorDual.map e.toLinearEquiv.toFGModuleCatIso.hom.op = b.hom := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext₂
  intro x y
  change c.hom.hom.hom (e x) (e y) = b.hom.hom.hom x y
  have he : (coefficientQuadratic W c).comp e.toLinearEquiv.toLinearMap =
      coefficientQuadratic V b := by
    ext z
    exact e.map_app z
  have h := congrArg (fun Q : QuadraticForm ℝ V =>
    ((QuadraticMap.associatedHom ℝ) Q) x y) he
  rw [QuadraticMap.associated_comp] at h
  change QuadraticMap.associated (coefficientQuadratic W c) (e x) (e y) =
    QuadraticMap.associated (coefficientQuadratic V b) x y at h
  rw [associated_coefficientQuadratic W c hc, associated_coefficientQuadratic V b hb] at h
  exact h

/-- Sylvester diagonalization applies to the pinned finite vector duality,
with only the coefficients +1 and -1 and no degenerate summands. -/
theorem coefficientPairing_diagonal (V : FGModuleCat.{0} ℝ)
    (b : V ≅ finiteVectorDual.obj (op V))
    (hb : b.hom = (finiteVectorBidual.app V).hom ≫ finiteVectorDual.map b.hom.op) :
    ∃ w : Fin (Module.finrank ℝ V) → ℝ,
      (∀ i, w i = -1 ∨ w i = 1) ∧
        QuadraticMap.Equivalent (coefficientQuadratic V b) (QuadraticMap.weightedSumSquares ℝ w) := by
  apply QuadraticForm.equivalent_one_neg_one_weighted_sum_squared
  rw [associated_coefficientQuadratic V b hb]
  exact coefficientPairing_separating V b

/-- The nonsingular symmetric pairing itself has signed diagonal
coordinates, not only its associated quadratic form. -/
theorem coefficientPairing_diagonal_coordinates (V : FGModuleCat.{0} ℝ)
    (b : V ≅ finiteVectorDual.obj (op V))
    (hb : b.hom = (finiteVectorBidual.app V).hom ≫ finiteVectorDual.map b.hom.op) :
    ∃ (w : Fin (Module.finrank ℝ V) → ℝ), (∀ i, w i = -1 ∨ w i = 1) ∧
      ∃ e : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ),
        ∀ x y : V, b.hom.hom.hom x y = ∑ i, w i * e x i * e y i := by
  classical
  obtain ⟨w, hw, ⟨e⟩⟩ := coefficientPairing_diagonal V b hb
  refine ⟨w, hw, e.toLinearEquiv, ?_⟩
  intro x y
  have hx := e.map_app x
  have hy := e.map_app y
  have hxy := e.map_app (x + y)
  rw [QuadraticMap.weightedSumSquares_apply] at hx hy
  change (∑ i, w i * ((e x) i * (e x) i)) = b.hom.hom.hom x x at hx
  change (∑ i, w i * ((e y) i * (e y) i)) = b.hom.hom.hom y y at hy
  change QuadraticMap.weightedSumSquares ℝ w (e.toLinearEquiv (x + y)) =
    b.hom.hom.hom (x + y) (x + y) at hxy
  rw [e.toLinearEquiv.map_add] at hxy
  simp only [QuadraticMap.weightedSumSquares_apply, Pi.add_apply, smul_eq_mul,
    map_add, LinearMap.add_apply] at hxy
  change (∑ i, w i * ((e x i + e y i) * (e x i + e y i))) =
    b.hom.hom.hom x x + b.hom.hom.hom y x +
      (b.hom.hom.hom x y + b.hom.hom.hom y y) at hxy
  have hd : (∑ i, w i * ((e x i + e y i) * (e x i + e y i))) =
      (∑ i, w i * (e x i * e x i)) + (∑ i, w i * (e y i * e y i)) +
        2 * (∑ i, w i * e x i * e y i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hd, hx, hy, coefficientPairing_symmetric V b hb y x] at hxy
  change b.hom.hom.hom x y = ∑ i, w i * e x i * e y i
  linarith

end
end Submission.Lib.HS304FiniteCoefficientForms
