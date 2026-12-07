-- Adapted from this LOT tree, o070/x0171 at deb4397, WallHessian.lean.
-- Adapted from this LOT tree, o063/x0159 at 63b79b2, WallHessian.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StabilizedIndex
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FixedRegularity
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicTransition

/-! Comparison of the old and actual stabilized action at low critical points. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall

open Set Filter StabilizedIndex
open Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks
open Submission.Lib.FiniteMorseApproximation
open scoped Topology ContDiff

private theorem scalar_hessian (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (t v w : ℝ) :
    Hess g t v w = deriv (deriv g) t*v*w := by
  let I := ContinuousLinearMap.id ℝ ℝ
  have first : fderiv ℝ g = fun u => deriv g u • I := by
    funext u
    apply ContinuousLinearMap.ext
    intro a
    simp [I,fderiv_eq_smul_deriv,mul_comm]
  have hd := ((hg.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).differentiable_deriv_two t).hasFDerivAt
  unfold Hess
  rw [first,(hd.smul_const I).fderiv]
  simp [I,fderiv_eq_smul_deriv,mul_comm]

variable {b c : ℕ}

/-- Inside the flat region all mixed second derivatives with the auxiliary
coordinate vanish, including those arising from a nonlinear harmonic height. -/
theorem hessian_blocks {A R η : ℝ} (p : Transition A R η)
    (f h : State b c → ℝ) (hf : ContDiff ℝ ∞ f) (hh : Continuous h)
    (x : State (b+1) c) (hin : h (split b c x).2 < R) (v w : State (b+1) c) :
    Hess (fun y => f (split b c y).2 + potential A (p.k (h (split b c y).2)) (split b c y).1) x v w =
    Hess f (split b c x).2 (split b c v).2 (split b c w).2 +
      (2*A*(split b c x).1)*(split b c v).1*(split b c w).1 := by
  let e := split b c
  let P := (ContinuousLinearMap.snd ℝ ℝ (State b c)).comp e.toContinuousLinearMap
  let S := (ContinuousLinearMap.fst ℝ ℝ (State b c)).comp e.toContinuousLinearMap
  have hg : ContDiff ℝ ∞ (potential A 0) := by unfold potential; fun_prop
  have heq : (fun y => f (P y) + potential A (p.k (h (P y))) (S y)) =ᶠ[𝓝 x]
      fun y => f (P y) + potential A 0 (S y) := by
    have nb : ∀ᶠ y in 𝓝 x, h (P y) < R := (hh.comp P.continuous).continuousAt (Iio_mem_nhds hin)
    filter_upwards [nb] with y hy
    rw [p.inner_eq _ hy.le]
  have hsum := FixedRegularity.hessian_add_mul (fun y => f (P y)) (fun y => potential A 0 (S y))
    (hf.comp P.contDiff) (hg.comp S.contDiff) 1 x
  simp only [one_mul,one_smul] at hsum
  have h₁ := hessian_affine f hf P 0 x
  have h₂ := hessian_affine (potential A 0) hg S 0 x
  simp only [zero_add] at h₁ h₂
  have eqn := (heq.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  change Hess (fun y => f (P y) + potential A (p.k (h (P y))) (S y)) x = Hess (fun y => f (P y) + potential A 0 (S y)) x at eqn
  change Hess (fun y => f (P y) + potential A (p.k (h (P y))) (S y)) x v w = _
  rw [eqn,hsum,h₁,h₂]
  change Hess f (P x) (P v) (P w) + Hess (potential A 0) (S x) (S v) (S w) = _
  rw [scalar_hessian _ hg,second_derivative]
  rfl

/-- On the physical stationary branch, the exact frozen index and the
transverse nondegeneracy of every fixed or free orbit carry across unchanged. -/
theorem inner_index_regular {A R η : ℝ} (p : Transition A R η) (hA : 0 < A)
    (f h : State b c → ℝ) (hf : ContDiff ℝ ∞ f) (hh : Continuous h)
    (x : State (b+1) c) (hin : h (split b c x).2 < R) (hx : (split b c x).1 = 1) :
    let F := fun y => f (split b c y).2 + potential A (p.k (h (split b c y).2)) (split b c y).1
    index F x = index f (split b c x).2 ∧ (regularOrbit f (split b c x).2 → regularOrbit F x) := by
  dsimp only
  have blocks := hessian_blocks p f h hf hh x hin
  rw [hx,mul_one] at blocks
  refine ⟨same_index x (a := 2*A) (by positivity) (fun v => ?_),
    regular_stabilized x (a := 2*A) (by positivity) blocks⟩
  simpa only [pow_two,mul_assoc] using blocks v v

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall
