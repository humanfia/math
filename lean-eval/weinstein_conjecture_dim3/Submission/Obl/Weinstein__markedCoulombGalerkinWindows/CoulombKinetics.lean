-- Adapted from this LOT tree, o070/x0171 at deb4397, CoulombKinetics.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, CoulombKinetics.lean.
-- Adapted from this LOT tree, o060/x0156 at 93d78b3, CoulombKinetics.lean.
-- Adapted from this LOT tree, o058/x0145 at e444467, CoulombKinetics.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

/-! # Physical speed and action loss in the finite Coulomb flow -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open ContinuousLinearMap
open scoped RealInnerProductSpace Gradient

variable {V G Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (j : V →L[ℝ] Y) (e σ : G →L[ℝ] Y)

local notation "L" => j.adjoint.comp σ

/-- The temporal-gauge velocity before rotating the spinor by its unitary phase. -/
def velocity (r : V) : Y :=
  j (tangent L r)+(e (scalar L r)+σ (scalar L r))

theorem velocity_eq (r : V) : velocity j e σ r =
    (j r+e (scalar L r))+(σ (scalar L r)-j (L (scalar L r))) := by
  rw [velocity,tangent,map_sub]
  abel

theorem kinetic (hj : ∀ v w, ⟪j v,j w⟫ = ⟪v,w⟫)
    (he : ∀ z, ‖e z‖ = ‖z‖) (coulomb : ∀ v z, ⟪j v,e z⟫ = 0) (r : V) :
    ‖j r+e (scalar L r)‖^2 = ⟪r,tangent L r⟫ := by
  have nj : ‖j r‖^2 = ‖r‖^2 := by simpa only [real_inner_self_eq_norm_sq] using hj r r
  rw [norm_add_sq_real,coulomb,nj,he,dissipation]
  ring

/-- The squared speed differs from the finite dissipated energy by exactly
the squared norm of the discarded spinor phase. -/
theorem velocity_sq (hj : ∀ v w, ⟪j v,j w⟫ = ⟪v,w⟫)
    (he : ∀ z, ‖e z‖ = ‖z‖) (coulomb : ∀ v z, ⟪j v,e z⟫ = 0)
    (phase : ∀ z w, ⟪e z,σ w⟫ = 0) (r : V) :
    ‖velocity j e σ r‖^2 = ⟪r,tangent L r⟫+‖σ (scalar L r)-j (L (scalar L r))‖^2 := by
  let z := scalar L r
  have orth : ⟪j r+e z,σ z-j (L z)⟫ = 0 := by
    have ec : ⟪e z,j (L z)⟫ = 0 := (real_inner_comm _ _).trans (coulomb _ _)
    have jc : ⟪j r,σ z⟫ = ⟪r,L z⟫ := (j.adjoint_inner_right r (σ z)).symm
    rw [inner_add_left,inner_sub_right,inner_sub_right,phase,ec,hj,jc]
    ring
  rw [velocity_eq,norm_add_sq_real,orth,kinetic j e σ hj he coulomb]
  ring

/-- The kinetic connection cost is bounded by the dissipated action without
any truncation error when the omitted phase is purely spinorial. -/
theorem magnetic_cost {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (P : Y →L[ℝ] B) (contract : ∀ v, ‖P v‖ ≤ ‖v‖) (hj : ∀ v w, ⟪j v,j w⟫ = ⟪v,w⟫)
    (he : ∀ z, ‖e z‖ = ‖z‖) (coulomb : ∀ v z, ⟪j v,e z⟫ = 0)
    (spin : ∀ z, P (σ z-j (L z)) = 0) (r : V) :
    ‖P (velocity j e σ r)‖^2 ≤ ⟪r,tangent L r⟫ := by
  rw [velocity_eq,map_add,spin,add_zero,← kinetic j e σ hj he coulomb]
  exact pow_le_pow_left₀ (norm_nonneg _) (contract _) 2

/-- Only the full-window residual tail and the operator norm of the finite
phase tail enter the physical error on a graph ball. -/
theorem velocity_error (hj : ‖j‖ ≤ 1) (he : ‖e‖ ≤ 1)
    {F : Y} (hor : ∀ z, ⟪F,e z+σ z⟫ = 0) (orth : ∀ z w, ⟪e z,σ w⟫ = 0) :
    ‖F-velocity j e σ (j.adjoint F)‖ ≤
      (1+‖σ‖)*‖F-j (j.adjoint F)-e (e.adjoint F)‖ + ‖σ-j.comp L‖*(‖σ‖*‖F‖) := by
  let r := j.adjoint F
  let z := scalar L r
  have hr : ‖r‖ ≤ ‖F‖ := by
    apply (j.adjoint.le_opNorm F).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) hj
  have hl : ‖L‖ ≤ ‖σ‖ := (j.adjoint.opNorm_comp_le σ).trans (by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) hj)
  have hz : ‖z‖ ≤ ‖σ‖*‖F‖ := by
    change ‖-((L).adjoint r)‖ ≤ _
    rw [norm_neg]
    exact ((L).adjoint.le_opNorm r).trans (by rw [ContinuousLinearMap.adjoint.norm_map]; gcongr)
  apply (physical_error j e σ hor orth).trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) he) 1) (norm_nonneg _)
  · exact ((σ-j.comp L).le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
