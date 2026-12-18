import Mathlib
import Submission.Lib.CliffordDisplacementSymbol

/-! # Implicit differentiation of a displacement

We compare derivatives of the level function at the shifted point with
derivatives of the displacement at the original point. Only tangential
second derivatives enter the level-set operator.
-/

open CliffordGaussianReturn (X dot)
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordDisplacement Submission.Lib.CliffordDisplacementSymbol
open Submission.Lib.CliffordStationary (dir_mul_zero)
open Set
open scoped ContDiff

noncomputable section
namespace Submission.Obl.Clifford__prescribedDisplacementFlow

variable {D : Set Point} {H U F G : Profile} {p : Point} {i : Idx}

theorem dir_congr (hD : UniqueDiffOn ℝ D) (hp : p ∈ D) (he : EqOn F G D)
    (hf : ContDiffAt ℝ ∞ F p) (hg : ContDiffAt ℝ ∞ G p) (v : Point) :
    dir v F p = dir v G p := by
  have h := fderivWithin_congr (𝕜 := ℝ) he (he hp)
  rw [(hf.differentiableAt (by simp)).fderivWithin (hD p hp),
    (hg.differentiableAt (by simp)).fderivWithin (hD p hp)] at h
  exact DFunLike.congr_fun h v

theorem shift_smooth (hu : ContDiffAt ℝ ∞ U p) (i : Idx) :
    ContDiffAt ℝ ∞ (shift i U) p :=
  (contDiffAt_fst.add (hu.smul contDiffAt_const)).prodMk contDiffAt_snd

theorem dir_shift (hu : ContDiffAt ℝ ∞ U p) (hf : ContDiffAt ℝ ∞ F (shift i U p))
    (v : Point) : dir v (F ∘ shift i U) p =
      dir v F (shift i U p) + dir v U p * dir (space i) F (shift i U p) := by
  have he : shift i U = fun q => id q + U q • space i := by
    funext q
    exact Prod.ext rfl (by simp [shift, space])
  have h : fderiv ℝ (shift i U) p v = v + dir v U p • space i := by
    rw [he, ((hasFDerivAt_id (𝕜 := ℝ) p).fun_add
      ((hu.differentiableAt (by simp)).hasFDerivAt.smul_const (space i))).fderiv]
    rfl
  rw [dir, fderiv_comp p (hf.differentiableAt (by simp))
    ((shift_smooth hu i).differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    h, map_add, map_smul, smul_eq_mul]
  rfl

/-- The signed factor relating the two differentials. -/
def factor (H U : Profile) (i : Idx) (p : Point) : ℝ :=
  -dir (space i) H (shift i U p)

/-- The shifted points lie on a regular level with a distinguished transverse axis.
Uniqueness of derivatives on the parameter set suffices even on its faces. -/
structure LevelChart (D : Set Point) (H U : Profile) (i : Idx) : Prop where
  unique : UniqueDiffOn ℝ D
  smooth : ContDiff ℝ ∞ U
  levelSmooth : ∀ p ∈ D, ContDiffAt ℝ ∞ H (shift i U p)
  zero : ∀ p ∈ D, H (shift i U p) = 0
  transverse : ∀ p ∈ D, gx H (shift i U p) i ≠ 0

namespace LevelChart

variable (h : LevelChart D H U i)
include h

theorem factor_ne (hp : p ∈ D) : factor H U i p ≠ 0 :=
  neg_ne_zero.mpr (h.transverse p hp)

theorem factor_smooth (hp : p ∈ D) : ContDiffAt ℝ ∞ (factor H U i) p :=
  ((dir_smooth (h.levelSmooth p hp) (space i)).comp p (shift_smooth h.smooth.contDiffAt i)).neg

theorem first (hp : p ∈ D) (v : Point) :
    dir v H (shift i U p) = factor H U i p * dir v U p := by
  have he : EqOn (H ∘ shift i U) (fun _ => 0) D := fun q hq => h.zero q hq
  have hd := dir_congr h.unique hp he
    ((h.levelSmooth p hp).comp p (shift_smooth h.smooth.contDiffAt i)) contDiffAt_const v
  rw [dir_shift h.smooth.contDiffAt (h.levelSmooth p hp),
    show dir v (fun _ => 0) p = 0 by simp [dir]] at hd
  rw [factor, neg_mul, mul_comm]
  exact eq_neg_of_add_eq_zero_left hd

theorem axial (hp : p ∈ D) : gx U p i = -1 := by
  apply mul_left_cancel₀ (h.factor_ne hp)
  change factor H U i p * dir (space i) U p = _
  rw [← h.first hp, factor, mul_neg_one, neg_neg]

theorem mixed (hp : p ∈ D) (k : Idx) : dxx U p k i = 0 := by
  have he : EqOn (dir (space i) U) (fun _ => -1) D := fun _ hq => h.axial hq
  rw [dxx, dir_congr h.unique hp he (dir_smooth h.smooth.contDiffAt _) contDiffAt_const,
    dir, fderiv_const_apply, zero_apply]

/-- A tangent vector is fixed by the derivative of the shift. The term involving
the derivative of the proportionality factor also vanishes in this direction. -/
theorem tangent (hp : p ∈ D) (v : Point) (hv : dir v U p = 0) :
    dir v (dir v H) (shift i U p) = factor H U i p * dir v (dir v U) p := by
  have he : EqOn ((dir v H) ∘ shift i U) (factor H U i * dir v U) D :=
    fun _ hq => h.first hq v
  have hh := dir_smooth (h.levelSmooth p hp) v
  have hu := dir_smooth (h.smooth.contDiffAt (x := p)) v
  have hd := dir_congr h.unique hp he (hh.comp p (shift_smooth h.smooth.contDiffAt i))
    ((h.factor_smooth hp).mul hu) v
  rw [dir_shift h.smooth.contDiffAt hh, hv, zero_mul, add_zero,
    dir_mul_zero (h.factor_smooth hp) hu hv] at hd
  exact hd

theorem gradient (hp : p ∈ D) :
    gx H (shift i U p) = factor H U i p • gx U p :=
  funext fun j => h.first hp (space j)

theorem grad_sq (hp : p ∈ D) :
    Q H (shift i U p) = factor H U i p ^ 2 * Q U p := by
  rw [Q, h.gradient hp, dot_left, dot_right, sq, mul_assoc]
  rfl

/-- Each tangent vector in the trace contributes two factors from the vector
and one from the tangential second derivative. -/
theorem trace_term (hp : p ∈ D) (j k : Idx) :
    let v := tanVec (gx H (shift i U p)) j k
    let w := tanVec (gx U p) j k
    dir v (dir v H) (shift i U p) = factor H U i p ^ 3 * dir w (dir w U) p := by
  have hv : tanVec (gx H (shift i U p)) j k =
      factor H U i p • tanVec (gx U p) j k := by
    simp only [tanVec, h.gradient hp, Pi.smul_apply, smul_sub, smul_smul, smul_eq_mul]
  dsimp only
  rw [hv, dir_dir (h.levelSmooth p hp), map_smul, map_smul, smul_apply,
    smul_eq_mul, smul_eq_mul, ← dir_dir (h.levelSmooth p hp),
    h.tangent hp _ (tanVec_zero U p j k)]
  ring

theorem equation_shift (hp : p ∈ D) :
    equation 0 H (shift i U p) = factor H U i p ^ 3 * equation 0 U p := by
  have hh := h.levelSmooth p hp
  have hu := h.smooth.contDiffAt (x := p)
  have ht : ds H (shift i U p) = factor H U i p * ds U p := h.first hp timeDir
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [equation_eq hh, equation_eq hu, mul_left_comm (2 : ℝ) (_ ^ 3),
    trilinear_trace H hh, trilinear_trace U hu, ht]
  simp only [h.trace_term hp, ← Finset.mul_sum]
  rw [h.gradient hp, dot_left, dot_right]
  ring

/-- The orientation is constant on a connected chart. -/
theorem orientation (hD : IsPreconnected D) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ p ∈ D, |factor H U i p| = σ * factor H U i p := by
  have hc : ContinuousOn (factor H U i) D :=
    fun _ hp => (h.factor_smooth hp).continuousAt.continuousWithinAt
  by_cases hn : ∃ q ∈ D, factor H U i q < 0
  · obtain ⟨q, hq, hn⟩ := hn
    refine ⟨-1, by simp, fun p hp => ?_⟩
    have hn' : factor H U i p ≤ 0 := by
      by_contra! hpos
      obtain ⟨r, hr, he⟩ := hD.intermediate_value hq hp hc (show (0 : ℝ) ∈ _ from ⟨hn.le, hpos.le⟩)
      exact h.factor_ne hr he
    rw [abs_of_nonpos hn', neg_one_mul]
  · push Not at hn
    exact ⟨1, abs_one, fun p hp => by rw [abs_of_nonneg (hn p hp), one_mul]⟩

/-- Cancel the common cubic factor in the prescribed equation, keeping
the sign in the scalar forcing. -/
theorem operator_of_equation (hp : p ∈ D) {σ t b r : ℝ} (hσ : |σ| = 1)
    (ha : |factor H U i p| = σ * factor H U i p)
    (he : equation 0 H (shift i U p) = t * b * Real.sqrt (Q H (shift i U p)) ^ 3 / r) :
    operator i U U p = t * σ * b * Real.sqrt (1 + dot (slope i U p) (slope i U p)) / r := by
  have hs : σ ^ 3 = σ := by rw [pow_succ, ← sq_abs, hσ, one_pow, one_mul]
  have hq : 0 < Q U p := by
    rw [Q, ← slope_sq (h.axial hp)]
    exact add_pos_of_pos_of_nonneg zero_lt_one (dot_nonneg _)
  have hop : operator i U U p * Q U p = equation 0 U p :=
    operator_mul_sq h.smooth.contDiffAt (h.axial hp) (h.mixed hp)
  rw [h.equation_shift hp, h.grad_sq hp, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, ha, mul_pow, mul_pow, hs,
    pow_succ (Real.sqrt (Q U p)) 2, Real.sq_sqrt hq.le] at he
  rw [slope_sq (h.axial hp)]
  change operator i U U p = t * σ * b * Real.sqrt (Q U p) / r
  apply mul_right_cancel₀ hq.ne'
  apply mul_left_cancel₀ (pow_ne_zero 3 (h.factor_ne hp))
  rw [hop, he]
  ring

end LevelChart
end Submission.Obl.Clifford__prescribedDisplacementFlow
