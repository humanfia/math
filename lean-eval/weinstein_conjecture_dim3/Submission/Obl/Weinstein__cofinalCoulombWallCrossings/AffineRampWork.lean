-- Adapted from this LOT tree, o074/x0186 at 7b8c284, AffineRampWork.lean.
-- Adapted from this LOT tree, o070 at 343d6cf, AffineRampWork.lean.
-- Adapted from this LOT tree, o063/622f532 at 622f532, AffineRampWork.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.WallWork
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CappedProfile

/-! Derivative of the interpolated wall action along a physical ramp. -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.HarmonicWall

open CappedProfile CoulombMetric Function
open scoped ContDiff RealInnerProductSpace

theorem blend_rate (a b t : ℝ) :
    HasDerivAt (blend a b) (deriv step t * (b-a)) t := by
  have eqn : blend a b = fun u => a+step u*(b-a) := by
    funext u
    unfold blend
    simp only [smul_eq_mul]
    ring
  rw [eqn]
  exact (((smooth.differentiable (by simp) t).hasDerivAt).mul_const (b-a)).const_add a

variable {V G Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- When the held-state action interpolates affinely, the work coefficient is
the full endpoint action difference. A fiberwise normalization is included in
the same inequality, without any derivative of its endpoint values. -/
theorem affine_rate {A R η : ℝ} (p : Transition A R η) (f : Z → V → ℝ) (h : V → ℝ)
    (hf : ContDiff ℝ ∞ (uncurry f)) (hh : ContDiff ℝ ∞ h)
    (q : ℝ → Z) (a b : Z) (o₀ o₁ : ℝ)
    (aff : ∀ t x, f (q t) x = blend (f a x) (f b x) t)
    {x : ℝ → Lifted V} {t : ℝ} {v : Z} (dq : HasDerivAt q v t)
    (L : G →L[ℝ] V) {r u : V} (df : HasGradientAt (f (q t)) r (x t).snd)
    (du : HasGradientAt h u (x t).snd)
    (dx : HasDerivAt x (-tangent (includePhysical.comp L) (liftedGradient p h (x t) r u)) t) :
    let H₀ := fun y => liftedAction p (f a) h y + o₀
    let H₁ := fun y => liftedAction p (f b) h y + o₁
    ∃ d, HasDerivAt (fun s => blend (H₀ (x s)) (H₁ (x s)) s) d t ∧
      d ≤ deriv step t * (H₁ (x t)-H₀ (x t)) := by
  dsimp only
  let y := (x t).snd
  have diff : DifferentiableAt ℝ (fun z => f z y) (q t) :=
    ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) _
  have held := diff.hasFDerivAt.comp_hasDerivAt t dq
  have eqh : (fun z => f z y) ∘ q = blend (f a y) (f b y) := funext fun s => aff s y
  rw [eqh] at held
  have dw := held.unique (blend_rate (f a y) (f b y) t)
  have physical := ramp_work p f h hf hh dq L df du dx
  have total := physical.add (blend_rate o₀ o₁ t)
  have eqn : (fun s => liftedAction p (f (q s)) h (x s)+blend o₀ o₁ s) =
      fun s => blend (liftedAction p (f a) h (x s)+o₀) (liftedAction p (f b) h (x s)+o₁) s := by
    funext s
    simp only [liftedAction,aff,blend,smul_eq_mul]
    ring
  rw [← eqn]
  refine ⟨_,total,?_⟩
  change fderiv ℝ (fun z => f z y) (q t) v = _ at dw
  rw [dw]
  unfold liftedAction
  dsimp only [y]
  nlinarith only [sq_nonneg (velocity A (p.k (h (x t).snd)) (x t).fst),
    sq_nonneg ‖r+(((x t).fst+2)*deriv p.k (h (x t).snd)) • u‖,
    sq_nonneg ‖scalar L (r+(((x t).fst+2)*deriv p.k (h (x t).snd)) • u)‖]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.HarmonicWall
