-- Adapted from this LOT tree, o070/x0171 at deb4397, WallMetric.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, WallMetric.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicTransition
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The auxiliary wall with the direct-sum Coulomb metric. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall

open CoulombMetric
open scoped ContDiff RealInnerProductSpace Gradient

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

abbrev Lifted (V : Type*) := WithLp 2 (ℝ × V)

variable {A R η : ℝ} (p : Transition A R η)

def liftedAction (f h : V → ℝ) (x : Lifted V) : ℝ :=
  f x.snd + potential A (p.k (h x.snd)) x.fst

def liftedGradient (h : V → ℝ) (x : Lifted V) (r u : V) : Lifted V :=
  WithLp.toLp 2 (-velocity A (p.k (h x.snd)) x.fst,
    r + ((x.fst+2)*deriv p.k (h x.snd)) • u)

/-- The scalar component is the derivative of the cubic, and the only
change to the physical gradient is in the direction of the height gradient. -/
theorem lifted_gradient {f h : V → ℝ} (x : Lifted V) {r u : V}
    (df : HasGradientAt f r x.snd) (dh : HasGradientAt h u x.snd) :
    HasGradientAt (liftedAction p f h) (liftedGradient p h x r u) x := by
  let S := WithLp.fstL 2 ℝ ℝ V
  let P := WithLp.sndL 2 ℝ ℝ V
  have d₁ := df.hasFDerivAt.comp x P.hasFDerivAt
  have d₂ := (derivative A 0 (S x)).comp_hasFDerivAt x S.hasFDerivAt
  have dk := ((p.smooth.differentiable (by simp) (h (P x))).hasDerivAt.comp_hasFDerivAt x
    (dh.hasFDerivAt.comp x P.hasFDerivAt))
  have d₃ := (S.hasFDerivAt.add_const 2).mul dk
  have ds := (d₁.add d₂).add d₃
  have eqn : liftedAction p f h = (fun y => f (P y) + potential A 0 (S y) + (S y+2)*p.k (h (P y))) := by
    funext y
    unfold liftedAction potential
    change f (P y) + (A*(S y-1)^2*(S y+2)/3+(S y+2)*p.k (h (P y))) = _
    ring
  rw [hasGradientAt_iff_hasFDerivAt,eqn]
  apply ds.congr_fderiv
  apply ContinuousLinearMap.ext
  intro y
  change (⟪r,P y⟫ + (-velocity A 0 (S x))*(S y)) +
    ((S x+2)*(deriv p.k (h (P x))*⟪u,P y⟫) + p.k (h (P x))*(S y)) =
    ⟪WithLp.toLp 2 (-velocity A (p.k (h (P x))) (S x), r+((S x+2)*deriv p.k (h (P x))) • u), y⟫
  rw [WithLp.prod_inner_apply]
  change _ = ⟪-velocity A (p.k (h (P x))) (S x),S y⟫ + ⟪r+((S x+2)*deriv p.k (h (P x))) • u,P y⟫
  simp only [velocity,Real.inner_apply,inner_add_left,real_inner_smul_left]
  ring

/-- Isometric inclusion of the old physical directions, with zero scalar component. -/
def includePhysical : V →L[ℝ] Lifted V :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ℝ V)

theorem adjoint_include (x : Lifted V) : includePhysical.adjoint x = x.snd := by
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left,WithLp.prod_inner_apply]
  change ⟪x.fst,0⟫ + ⟪x.snd,w⟫ = _
  simp

theorem scalar_lift (L : G →L[ℝ] V) (r : Lifted V) :
    scalar (includePhysical.comp L) r = scalar L r.snd := by
  simp [scalar,ContinuousLinearMap.adjoint_comp,adjoint_include]

/-- The based gauge correction has zero scalar component. Thus the
original Coulomb ODE and the new scalar ODE are precisely the components
of one negative metric gradient. -/
theorem tangent_lift (L : G →L[ℝ] V) (r : Lifted V) :
    (tangent (includePhysical.comp L) r).fst = r.fst ∧
    (tangent (includePhysical.comp L) r).snd = tangent L r.snd := by
  rw [tangent,scalar_lift]
  refine ⟨?_,rfl⟩
  change r.fst-0 = _
  exact sub_zero _

theorem downward_components (L : G →L[ℝ] V) (h : V → ℝ) (x : Lifted V) (r u : V) :
    let z := -tangent (includePhysical.comp L) (liftedGradient p h x r u)
    z.fst = velocity A (p.k (h x.snd)) x.fst ∧
    z.snd = -tangent L (r+((x.fst+2)*deriv p.k (h x.snd)) • u) := by
  obtain ⟨h₁,h₂⟩ := tangent_lift L (liftedGradient p h x r u)
  dsimp only
  rw [WithLp.neg_fst,WithLp.neg_snd,h₁,h₂]
  exact ⟨neg_neg _,rfl⟩

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall
