-- Adapted from this LOT tree, o070/x0183 at fb27250, DrivenWork.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, DrivenWork.lean.
-- Adapted from this LOT tree, o060/x0156 at 97ddc20, DrivenWork.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CappedProfile

/-! # Work and dissipation of a finite corrected gradient under a smooth driver -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace Gradient Interval

variable {B V G : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Chain rule with the work at fixed state separated from the exact metric loss. -/
theorem driven_derivative {A : B → V → ℝ} (hA : Differentiable ℝ (Function.uncurry A))
    {q : ℝ → B} {x : ℝ → V} {t work : ℝ} {v : B} {r : V} (L : G →L[ℝ] V)
    (dq : HasDerivAt q v t) (dx : HasDerivAt x (-tangent L r) t)
    (grad : HasGradientAt (A (q t)) r (x t))
    (driver : HasDerivAt (fun s => A (q s) (x t)) work t) :
    HasDerivAt (fun s => A (q s) (x s)) (work-(‖r‖^2+‖scalar L r‖^2)) t := by
  let F := fderiv ℝ (Function.uncurry A) (q t,x t)
  have dF : HasFDerivAt (Function.uncurry A) F (q t,x t) := (hA _).hasFDerivAt
  have dr : HasDerivAt (fun s => A (q s) (x t)) (F (v,0)) t :=
    dF.comp_hasDerivAt (f := fun u => (q u,x t)) t (dq.prodMk (hasDerivAt_const t (x t)))
  have dc : HasDerivAt (fun s => A (q t) (x s)) (F (0,-tangent L r)) t :=
    dF.comp_hasDerivAt (f := fun u => (q t,x u)) t ((hasDerivAt_const t (q t)).prodMk dx)
  apply (dF.comp_hasDerivAt (f := fun u => (q u,x u)) t (dq.prodMk dx)).congr_deriv
  change F (v,-tangent L r) = _
  rw [show (v,-tangent L r) = (v,0)+(0,-tangent L r) from Prod.ext (add_zero _).symm (zero_add _).symm,
    map_add,dr.unique driver,dc.unique (action_derivative L grad dx)]
  rfl

/-- For a capped blend it suffices to bound work per unit of its monotone
interpolation. Outside the transition the work vanishes for arbitrary collar length. -/
theorem work_cap {value front loss : ℝ → ℝ} {s t C : ℝ} (hst : s ≤ t)
    (inside : ∀ u ∈ Icc s t, HasDerivAt value (front u-loss u) u)
    (work : ∀ u ∈ Icc s t, front u ≤ deriv CappedProfile.step u * C)
    (positive : ∀ u ∈ Icc s t, 0 ≤ loss u) :
    value t ≤ value s + (CappedProfile.step t-CappedProfile.step s)*C := by
  let φ := fun u => value u-CappedProfile.step u*C
  have diff (u : ℝ) (hu : u ∈ Icc s t) :
      HasDerivAt φ (front u-loss u-deriv CappedProfile.step u*C) u :=
    (inside u hu).sub (((CappedProfile.smooth.differentiable (by simp) u).hasDerivAt).mul_const C)
  have cont : ContinuousOn φ (Icc s t) := fun u hu => (diff u hu).continuousAt.continuousWithinAt
  have mono := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t) cont
    (fun u hu => (diff u (interior_subset hu)).hasDerivWithinAt)
    (fun u hu => by linarith only [work u (interior_subset hu),positive u (interior_subset hu)])
  have endpoints := mono (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  dsimp only [φ] at endpoints
  linarith only [endpoints]

/-- The exact integrated energy balance on a confined interval. -/
theorem work_integral {value front loss : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (inside : ∀ u ∈ Icc s t, HasDerivAt value (front u-loss u) u)
    (cf : ContinuousOn front (Icc s t)) (cl : ContinuousOn loss (Icc s t)) :
    value t-value s + (∫ u in s..t, loss u) = ∫ u in s..t, front u := by
  have cf' : IntervalIntegrable front volume s t := (uIcc_of_le hst ▸ cf).intervalIntegrable
  have cl' : IntervalIntegrable loss volume s t := (uIcc_of_le hst ▸ cl).intervalIntegrable
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := value) (f' := fun u => front u-loss u)
    (fun u hu => inside u (uIcc_of_le hst ▸ hu)) (cf'.sub cl')
  rw [intervalIntegral.integral_sub cf' cl'] at eqn
  linarith only [eqn]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
