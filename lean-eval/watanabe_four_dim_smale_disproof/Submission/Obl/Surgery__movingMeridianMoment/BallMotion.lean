-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/BallMotion.lean, in this LOT tree.
-- Adapted from o005/x0068, commit 3f67366, Submission/Obl/Disk__framedTetrahedronPeriod/BallMotion.lean.
import Submission.Lib.SmoothPerturbations
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib

/-!
# Moving a ball along a family of paths

Each short displacement is realized by a smooth ambient diffeomorphism.
The spatial support is chosen before the step size. Composing such steps
along subdivisions moves an entire marked ball, with the same subdivision
for all members of a compact family.
-/

namespace Submission.Obl.Surgery__movingMeridianMoment.BallMotion

open Set Function Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- A smoothly parameterized translation of a small ball. Large input
displacements are cut off to keep every map invertible. -/
structure Step (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) where
  perm : E → Equiv.Perm E
  smooth : ContDiff ℝ ∞ (fun z : E × E ↦ perm z.1 z.2)
  smooth_inv : ContDiff ℝ ∞ (fun z : E × E ↦ (perm z.1).symm z.2)
  zero : ∀ x, perm 0 x = x
  outside : ∀ d x, 2 * r ≤ ‖x‖ → perm d x = x
  size : ℝ
  size_pos : 0 < size
  inside : ∀ d x, ‖d‖ ≤ size → ‖x‖ ≤ r → perm d x = x + d

set_option maxHeartbeats 800000 in
theorem exists_step {r : ℝ} (hr : 0 < r) : Nonempty (Step E r) := by
  let A : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  let B : ContDiffBump (0 : E) := ⟨r, 2*r, hr, by linarith⟩
  let u (z : E × E) := (A z.1 * B z.2) • z.1
  have hu : ContDiff ℝ ∞ u :=
    ((A.contDiff.comp contDiff_fst).mul (B.contDiff.comp contDiff_snd)).smul contDiff_fst
  have hcomp : HasCompactSupport u := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : E) 2).prod (isCompact_closedBall (0 : E) (2*r)))
    intro z hz
    by_contra h
    rw [mem_prod] at h
    push Not at h
    by_cases h₁ : z.1 ∈ closedBall (0 : E) 2
    · have h₂ := h h₁
      exact hz (by simp [u, B.zero_of_le_dist (mt mem_closedBall.mpr h₂ |> lt_of_not_ge).le])
    · exact hz (by simp [u, A.zero_of_le_dist (mt mem_closedBall.mpr h₁ |> lt_of_not_ge).le])
  obtain ⟨C, hC⟩ := (hcomp.fderiv ℝ).exists_bound_of_continuous (hu.continuous_fderiv (by simp))
  let D := max 1 C
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let δ := (1/2 : ℝ) / D
  have hδ : 0 < δ := div_pos (by norm_num) hD
  have hsmall (z : E × E) (_ : z ∈ (univ : Set E) ×ˢ univ) :
      ‖fderivWithin ℝ (δ • u) ((univ : Set E) ×ˢ univ) z‖ ≤ 1/2 := by
    rw [univ_prod_univ, fderivWithin_univ,
      fderiv_const_smul (hu.differentiable (by simp) z)]
    apply (ContinuousLinearMap.opNorm_smul_le ..).trans
    rw [Real.norm_of_nonneg hδ.le]
    calc
      _ ≤ δ * D := mul_le_mul_of_nonneg_left ((hC z).trans (le_max_right _ _)) hδ.le
      _ = 1/2 := div_mul_cancel₀ _ hD.ne'
  obtain ⟨e, he, hi⟩ := Submission.Lib.SmoothPerturbations.exists_smoothPerturbation
    convex_univ uniqueDiffOn_univ (δ • u) (hu.const_smul δ).contDiffOn hsmall
  let d (v : E) := δ⁻¹ • v
  have hd : ContDiff ℝ ∞ d := contDiff_id.const_smul _
  have H (v x : E) : e (d v) x = x + δ • ((A (d v) * B x) • d v) := he _ trivial _
  refine ⟨{ perm := fun v ↦ e (d v)
            smooth := ?_
            smooth_inv := ?_
            zero := ?_
            outside := ?_
            size := δ
            size_pos := hδ
            inside := ?_ }⟩
  · simp_rw [H]
    exact contDiff_snd.add ((((A.contDiff.comp (hd.comp contDiff_fst)).mul
      (B.contDiff.comp contDiff_snd)).smul (hd.comp contDiff_fst)).const_smul δ)
  · exact (contDiffOn_univ.mp (univ_prod_univ ▸ hi)).comp ((hd.comp contDiff_fst).prodMk contDiff_snd)
  · intro x
    rw [H]
    simp [d]
  · intro v x hx
    have hb : B x = 0 := B.zero_of_le_dist (by rwa [dist_zero_right])
    simp [H, hb]
  · intro v x hv hx
    have hdv : ‖d v‖ ≤ 1 := by
      change ‖δ⁻¹ • v‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ).le, inv_mul_le_iff₀ hδ, mul_one]
      exact hv
    have hA : A (d v) = 1 := A.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hdv)
    have hB : B x = 1 := B.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)
    simp [H, hA, hB, d, smul_smul, hδ.ne']

end
end Submission.Obl.Surgery__movingMeridianMoment.BallMotion
