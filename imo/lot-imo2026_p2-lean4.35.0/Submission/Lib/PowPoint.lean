import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# The power-of-a-point construction (session x0018, obligation o010 `pow_M`)

If `M` lies in the closed disc with centre `O` and radius `R`, and `K ≠ M` is a point of
the circle of radius `R`, then the point `X = M + t • (K - M)` with `t = (OM² - R²)/MK²`
(so `t ≤ 0`) lies on the same circle, on the ray opposite to `MK`, and satisfies the power
identity `MK * MX = R² - OM²`.

This is the algebraic half of the frozen statements `Submission.pow_M` and `Submission.pow_N`:
in both, the only remaining geometric input is `dist O M ≤ dist O A` (resp. `dist O N ≤ R`),
because `MK > 0` and `MK * MX = R² - OM²` force `OM ≤ R` and the lemma gives the converse.
-/

open scoped InnerProductSpace

namespace Submission.Lib.PowPoint

theorem exists_pow_point {O A K M : Plane} {R : ℝ} (hOA : dist O A = R)
    (hOK : dist O K = R) (hKM : K ≠ M) (hle : dist O M ≤ R) :
    ∃ X : Plane, dist O X = R ∧ X ≠ K ∧ Collinear ℝ ({M, K, X} : Set Plane) ∧
      dist K X = dist K M + dist M X ∧
      dist M K * dist M X = R ^ 2 - dist O M ^ 2 := by
  -- the length of `MK` and the parameter `t`
  set d : ℝ := dist M K with hd_def
  have hdpos : 0 < d := by
    rw [hd_def]
    exact dist_pos.mpr hKM.symm
  have hKMvec : K - M ≠ 0 := sub_ne_zero.mpr hKM
  set t : ℝ := (dist O M ^ 2 - R ^ 2) / d ^ 2 with ht_def
  have ht_le : t ≤ 0 := by
    rw [ht_def]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg d)
    nlinarith [hle, hOA, dist_nonneg (x := O) (y := M), dist_nonneg (x := O) (y := A)]
  -- the candidate point
  set X : Plane := (1 - t) • M + t • K with hX
  have hXM : X - M = t • (K - M) := by
    rw [hX]
    module
  have hKX : K - X = (1 - t) • (K - M) := by
    rw [hX]
    module
  have hMX : M - X = (-t) • (K - M) := by
    rw [hX]
    module
  -- norms
  have hOM : ‖M - O‖ = dist O M := by
    rw [dist_eq_norm_vsub', vsub_eq_sub, norm_sub_rev]
  have hKMnorm : ‖K - M‖ = d := by
    rw [hd_def, dist_eq_norm_vsub, vsub_eq_sub, norm_sub_rev]
  have hKO : ‖K - O‖ = R := by
    rw [← hOK, dist_eq_norm_vsub', vsub_eq_sub]
  -- the inner-product form of `OK² = R²`
  have hinner : 2 * ⟪M - O, K - M⟫_ℝ = R ^ 2 - dist O M ^ 2 - d ^ 2 := by
    have h1 : ‖K - O‖ ^ 2 = ‖M - O‖ ^ 2 + 2 * ⟪M - O, K - M⟫_ℝ + ‖K - M‖ ^ 2 := by
      rw [show K - O = (M - O) + (K - M) by abel, norm_add_sq_real]
    rw [hKO, hOM, hKMnorm] at h1
    linarith
  -- the distance identities
  have hdKX : dist K X = |1 - t| * d := by
    rw [dist_eq_norm_vsub, vsub_eq_sub, hKX, norm_smul, Real.norm_eq_abs, hKMnorm]
  have hdMX : dist M X = |t| * d := by
    rw [dist_eq_norm_vsub, vsub_eq_sub, hMX, norm_smul, Real.norm_eq_abs, abs_neg t,
      hKMnorm]
  have h1t : |1 - t| = 1 - t := abs_of_nonneg (by linarith)
  have htabs : |t| = -t := abs_of_nonpos ht_le
  -- `X` lies on the circle
  have hXnorm : ‖X - O‖ ^ 2 = R ^ 2 := by
    have hXO : X - O = (M - O) + t • (K - M) := by
      rw [hX]
      module
    rw [hXO, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    rw [hOM, hKMnorm]
    have h2 : 2 * (t * ⟪M - O, K - M⟫_ℝ) = t * (2 * ⟪M - O, K - M⟫_ℝ) := by ring
    rw [h2, hinner, ht_def]
    have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hdpos.ne'
    field_simp
    ring
  refine ⟨X, ?_, ?_, ?_, ?_, ?_⟩
  · -- `dist O X = R`
    rw [dist_eq_norm_vsub', vsub_eq_sub]
    nlinarith [hXnorm, norm_nonneg (X - O), hOA, dist_nonneg (x := O) (y := A)]
  · -- `X ≠ K`
    intro hXK
    have h0 : K - M = t • (K - M) := by
      rw [← hXM, hXK]
    have hzero : (1 - t) • (K - M) = 0 := by
      rw [sub_smul, one_smul, ← h0, sub_self]
    rcases smul_eq_zero.mp hzero with h | h
    · linarith
    · exact hKMvec h
  · -- collinearity
    have hmem : X ∈ line[ℝ, M, K] := by
      have h : X = t • (K - M) + M := by
        rw [hX]
        module
      rw [h]
      simpa only [vsub_eq_sub, vadd_eq_add] using
        smul_vsub_vadd_mem_affineSpan_pair (k := ℝ) t M K
    have hcol := collinear_insert_of_mem_affineSpan_pair hmem
    have hset : ({X, M, K} : Set Plane) = {M, K, X} := by
      ext p
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rwa [hset] at hcol
  · -- `M` is the middle point
    rw [hdKX, hdMX, h1t, htabs, dist_comm K M, ← hd_def]
    ring
  · -- the power identity
    rw [hdMX, htabs, ht_def]
    have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hdpos.ne'
    have key : -((dist O M ^ 2 - R ^ 2) / d ^ 2) * (d * d) = -(dist O M ^ 2 - R ^ 2) := by
      rw [show d * d = d ^ 2 by ring, neg_mul, div_mul_cancel₀ _ hd2]
    rw [show d * (-((dist O M ^ 2 - R ^ 2) / d ^ 2) * d)
        = -((dist O M ^ 2 - R ^ 2) / d ^ 2) * (d * d) by ring, key]
    ring

end Submission.Lib.PowPoint
