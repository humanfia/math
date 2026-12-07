-- Adapted from this LOT tree, o070/x0171 at deb4397, CoulombMetric.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, CoulombMetric.lean.
-- Adapted from this LOT tree, o060/x0156 at 93d78b3, CoulombMetric.lean.
-- Adapted from this LOT tree, o058/x0145 at e444467, CoulombMetric.lean.
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-! # The finite Coulomb metric and its physical gauge correction -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open ContinuousLinearMap
open scoped RealInnerProductSpace Gradient

variable {V G Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Infinitesimal scalar gauge, expressed in exact-connection coordinates. -/
def scalar (L : G →L[ℝ] V) (r : V) : G := -(L.adjoint r)

/-- The Coulomb representative of the physical gradient in a finite trial space. -/
def tangent (L : G →L[ℝ] V) (r : V) : V := r-L (scalar L r)

/-- Corrected velocity dissipates the whole squared norm in Coulomb and gauge coordinates. -/
theorem dissipation (L : G →L[ℝ] V) (r : V) :
    ⟪r,tangent L r⟫ = ‖r‖^2+‖scalar L r‖^2 := by
  rw [tangent,scalar,map_neg,sub_neg_eq_add,inner_add_right,← L.adjoint_inner_left]
  simp only [real_inner_self_eq_norm_sq,norm_neg]

theorem tangent_eq_zero_iff (L : G →L[ℝ] V) (r : V) : tangent L r = 0 ↔ r = 0 := by
  refine ⟨fun h => ?_,fun h => by simp [h,tangent,scalar]⟩
  have e := dissipation L r
  rw [h,inner_zero_right] at e
  exact norm_eq_zero.mp (by nlinarith only [e,sq_nonneg ‖scalar L r‖,norm_nonneg r])

/-- For an action with gradient r, the finite negative orbit has the physical dissipation. -/
theorem action_derivative {f : V → ℝ} {x : ℝ → V} (L : G →L[ℝ] V) {r : V} {t : ℝ}
    (df : HasGradientAt f r (x t)) (dx : HasDerivAt x (-tangent L r) t) :
    HasDerivAt (fun s => f (x s)) (-(‖r‖^2+‖scalar L r‖^2)) t := by
  apply (df.hasFDerivAt.comp_hasDerivAt t dx).congr_deriv
  change ⟪r,-tangent L r⟫ = _
  rw [inner_neg_right,dissipation]

/-- A genuine spatial monopole residual annihilates all infinitesimal gauges. -/
theorem gauge_adjoint (e σ : G →L[ℝ] Y) {F : Y} (horizontal : ∀ z, ⟪F,e z+σ z⟫ = 0) :
    e.adjoint F = -(σ.adjoint F) := by
  apply ext_inner_right ℝ
  intro z
  have h := horizontal z
  rw [inner_add_right] at h
  rw [inner_neg_left,e.adjoint_inner_left,σ.adjoint_inner_left]
  linarith only [h]

/-- The finite scalar agrees with the exact-connection coordinate up to the
physical high-mode residual. The spinor phase and exact-connection directions
are orthogonal. -/
theorem scalar_error (j : V →L[ℝ] Y) (e σ : G →L[ℝ] Y) {F : Y}
    (horizontal : ∀ z, ⟪F,e z+σ z⟫ = 0)
    (orthogonal : ∀ z w, ⟪e z,σ w⟫ = 0) :
    e.adjoint F - scalar (j.adjoint.comp σ) (j.adjoint F) =
      -(σ.adjoint (F-j (j.adjoint F)-e (e.adjoint F))) := by
  have hz : σ.adjoint (e (e.adjoint F)) = 0 := by
    apply ext_inner_right ℝ
    intro z
    rw [σ.adjoint_inner_left,inner_zero_left,orthogonal]
  rw [scalar,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply,map_sub,map_sub,hz,sub_zero]
  have h := gauge_adjoint e σ horizontal
  abel_nf
  rw [h]
  abel

/-- The physical velocity recovered by adding back the gauge differs from the
spatial residual by the omitted residual modes and the omitted phase modes. -/
theorem physical_error (j : V →L[ℝ] Y) (e σ : G →L[ℝ] Y) {F : Y}
    (horizontal : ∀ z, ⟪F,e z+σ z⟫ = 0)
    (orthogonal : ∀ z w, ⟪e z,σ w⟫ = 0) :
    let L := j.adjoint.comp σ
    let r := j.adjoint F
    let z := scalar L r
    let tail := F-j r-e (e.adjoint F)
    ‖F-(j (tangent L r)+(e z+σ z))‖ ≤
      (1+‖e‖*‖σ‖)*‖tail‖+‖σ z-j (L z)‖ := by
  dsimp only
  let L := j.adjoint.comp σ
  let r := j.adjoint F
  let z := scalar L r
  let tail := F-j r-e (e.adjoint F)
  have id : F-(j (tangent L r)+(e z+σ z)) =
      (tail+e (e.adjoint F-z))-(σ z-j (L z)) := by
    change F-(j (r-L z)+(e z+σ z)) = ((F-j r-e (e.adjoint F))+e (e.adjoint F-z))-(σ z-j (L z))
    rw [map_sub,map_sub]
    abel
  change ‖F-(j (tangent L r)+(e z+σ z))‖ ≤ (1+‖e‖*‖σ‖)*‖tail‖+‖σ z-j (L z)‖
  rw [id]
  have hs : ‖e.adjoint F-z‖ ≤ ‖σ‖*‖tail‖ := by
    rw [show e.adjoint F-z = -(σ.adjoint tail) from scalar_error j e σ horizontal orthogonal,norm_neg]
    exact (σ.adjoint.le_opNorm tail).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])
  have he := (e.le_opNorm (e.adjoint F-z)).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg e))
  linarith only [norm_sub_le (tail+e (e.adjoint F-z)) (σ z-j (L z)),
    norm_add_le tail (e (e.adjoint F-z)),he]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
