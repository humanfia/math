-- Adapted from this LOT tree, o070/x0171 at deb4397, CoulombForcing.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, CoulombForcing.lean.
-- Adapted from this LOT tree, o060/x0157 at f64f0df, CoulombForcing.lean.
-- Adapted from this LOT tree, o058/x0146 at 5432f18, CoulombForcing.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FamilyBounds
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.GalerkinCompactness
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! # The lower-order part of the corrected finite Coulomb flow -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombForcing

open Filter Set
open scoped Topology RealInnerProductSpace NNReal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Compute the scalar in exact-connection coordinates using only the
lower-order part of the residual. -/
def scalar (C E σ : Y →L[ℝ] Y) (h : Y) : Y := E (h+σ.adjoint (h-C h))

/-- The finite Coulomb tangent after its linear Hessian term is removed. -/
def lower (C E σ : Y →L[ℝ] Y) (h : Y) : Y := C (h - σ (scalar C E σ h))

/-- The off-shell gauge identity and the self-adjoint exact projection
identify the discarded gradient and the adjoint spinor phase. -/
theorem gauge (E σ : Y →L[ℝ] Y) (self : E.adjoint = E) (F : Y)
    (horizontal : ∀ z, ⟪F,E z + σ (E z)⟫ = 0) : E (σ.adjoint F) = -(E F) := by
  apply ext_inner_right ℝ
  intro z
  have h := horizontal z
  rw [inner_add_right,← σ.adjoint_inner_left,← E.adjoint_inner_left,← E.adjoint_inner_left,self] at h
  rw [inner_neg_left]
  linarith only [h]

/-- On a finite spatial mode, the linear reference Hessian lies in the
Coulomb trial and has no exact component. It therefore drops out of the scalar. -/
theorem scalar_eq (C E σ : Y →L[ℝ] Y) (a h : Y) (ca : C a = a) (ea : E a = 0)
    (hor : E (σ.adjoint (a+h)) = -(E (a+h))) :
    -(E (σ.adjoint (C (a+h)))) = scalar C E σ h := by
  simp only [map_add,ea,zero_add] at hor
  have eqn : E (σ.adjoint a) = -(E (σ.adjoint h)+E h) := eq_neg_of_add_eq_zero_left (by
    rw [← add_assoc,hor,neg_add_cancel])
  simp only [scalar,map_add,map_sub,ca,eqn]
  abel

/-- The corrected finite vector field has the same reference Hessian as the
full equation. Its remaining term is a polynomial in the phase and the source. -/
theorem tangent_eq (C E σ : Y →L[ℝ] Y) (a h : Y) (ca : C a = a) (ea : E a = 0)
    (hor : E (σ.adjoint (a+h)) = -(E (a+h))) :
    C (a+h) - C (σ (-(E (σ.adjoint (C (a+h)))))) = a+lower C E σ h := by
  rw [scalar_eq C E σ a h ca ea hor,lower,map_add,ca,map_sub]
  abel

/-- Input bounds and Lipschitz constants on the spinor phase and the nonlinear
residual give bounds independent of both orthogonal cutoffs. -/
theorem uniform_bounds {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (C E : ℕ → Y →L[ℝ] Y) (bc : ∀ n, ‖C n‖ ≤ 1) (be : ∀ n, ‖E n‖ ≤ 1)
    (σ : ℕ → X → Y →L[ℝ] Y) (h : ℕ → X → Y)
    (bσ : FamilyBounds.Bounds S σ) (bh : FamilyBounds.Bounds S h) :
    FamilyBounds.Bounds S (fun n x => lower (C n) (E n) (σ n x) (h n x)) := by
  have c := bh.project C (K := 1) bc
  have scalar := (bh.add (bσ.adjoint.apply_op (bh.sub c))).project E (K := 1) be
  exact (bh.sub (bσ.apply_op scalar)).project C (K := 1) bc

/-- Cofinal consistency on moving inputs uses only strong convergence of
the two uniformly contracting orthogonal cutoffs. -/
theorem limit (C E : ℕ → Y →L[ℝ] Y) (C₀ E₀ : Y →L[ℝ] Y)
    (bc : ∀ n y, ‖C n y‖ ≤ ‖y‖) (be : ∀ n y, ‖E n y‖ ≤ ‖y‖)
    (cC : ∀ y, Tendsto (fun n => C n y) atTop (𝓝 (C₀ y)))
    (cE : ∀ y, Tendsto (fun n => E n y) atTop (𝓝 (E₀ y))) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {σ : ℕ → Y →L[ℝ] Y} {σ₀ : Y →L[ℝ] Y} (cσ : Tendsto σ atTop (𝓝 σ₀))
    {h : ℕ → Y} {h₀ : Y} (ch : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => lower (C (φ n)) (E (φ n)) (σ n) (h n)) atTop (𝓝 (lower C₀ E₀ σ₀ h₀)) := by
  have hc {y : ℕ → Y} {y₀ : Y} (hy : Tendsto y atTop (𝓝 y₀)) :=
    Submission.Obl.Weinstein__stationaryWindowActionConcentration.Galerkin.projected_tendsto_of_limit C₀ C bc cC hφ hy
  have he {y : ℕ → Y} {y₀ : Y} (hy : Tendsto y atTop (𝓝 y₀)) :=
    Submission.Obl.Weinstein__stationaryWindowActionConcentration.Galerkin.projected_tendsto_of_limit E₀ E be cE hφ hy
  have adj : Tendsto (fun n => (σ n).adjoint) atTop (𝓝 σ₀.adjoint) :=
    ContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp cσ
  have applyOp {f : ℕ → Y →L[ℝ] Y} {f₀ : Y →L[ℝ] Y} {y : ℕ → Y} {y₀ : Y}
      (hf : Tendsto f atTop (𝓝 f₀)) (hy : Tendsto y atTop (𝓝 y₀)) :
      Tendsto (fun n => f n (y n)) atTop (𝓝 (f₀ y₀)) :=
    (show Continuous (fun q : (Y →L[ℝ] Y) × Y => q.1 q.2) from
      continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (hf.prodMk_nhds hy)
  have sc : Tendsto (fun n => scalar (C (φ n)) (E (φ n)) (σ n) (h n)) atTop (𝓝 (scalar C₀ E₀ σ₀ h₀)) :=
    he (ch.add (applyOp adj (ch.sub (hc ch))))
  exact hc (ch.sub (applyOp cσ sc))

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombForcing
