import Submission.Obl.iharm_barycentric_subsolution.Variance

open Filter
open scoped Topology BigOperators ContDiff

namespace Submission.Obl.iharm_barycentric_subsolution.Sync

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- Average of the independently varying time coordinates. -/
noncomputable def timeAverage (n : ℕ) : (Fin n → E × ℝ) →L[ℝ] ℝ :=
  (n : ℝ)⁻¹ • ∑ i, (ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.proj i)

@[simp] lemma timeAverage_apply (Z : Fin n → E × ℝ) :
    timeAverage n Z = (n : ℝ)⁻¹ * ∑ i, (Z i).2 := by
  simp [timeAverage]

/-- Projection from independent times to their common-time average. -/
noncomputable def commonProjection (n : ℕ) :
    (Fin n → E × ℝ) →L[ℝ] ((Fin n → E) × ℝ) :=
  (ContinuousLinearMap.pi (fun i => (ContinuousLinearMap.fst ℝ E ℝ).comp
    (ContinuousLinearMap.proj i))).prod (timeAverage n)

@[simp] lemma commonProjection_apply (Z : Fin n → E × ℝ) :
    commonProjection n Z = (fun i => (Z i).1, timeAverage n Z) := rfl

/-- Embed configurations having a common time into independent spacetime factors. -/
noncomputable def diagonalEmbed (n : ℕ) :
    ((Fin n → E) × ℝ) →L[ℝ] (Fin n → E × ℝ) :=
  ContinuousLinearMap.pi (fun i =>
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → E) ℝ)).prod
      (ContinuousLinearMap.snd ℝ (Fin n → E) ℝ))

@[simp] lemma diagonalEmbed_apply (Z : (Fin n → E) × ℝ) (i : Fin n) :
    diagonalEmbed n Z i = (Z.1 i, Z.2) := rfl

lemma timeAverage_diagonal (hn : n ≠ 0) (Z : (Fin n → E) × ℝ) :
    timeAverage n (diagonalEmbed n Z) = Z.2 := by
  simp [timeAverage_apply, Nat.cast_ne_zero.mpr hn]

lemma commonProjection_diagonal (hn : n ≠ 0) (Z : (Fin n → E) × ℝ) :
    commonProjection n (diagonalEmbed n Z) = Z := by
  apply Prod.ext
  · rfl
  · exact timeAverage_diagonal hn Z

/-- A time coordinate minus the average time. -/
noncomputable def timeDeviation (n : ℕ) (i : Fin n) : (Fin n → E × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.proj i) - timeAverage n

@[simp] lemma timeDeviation_apply (Z : Fin n → E × ℝ) (i : Fin n) :
    timeDeviation n i Z = (Z i).2 - timeAverage n Z := rfl

/-- The nonnegative time-synchronization penalty. -/
noncomputable def syncPenalty (Z : Fin n → E × ℝ) : ℝ :=
  ∑ i, (timeDeviation n i Z) ^ 2

lemma syncPenalty_nonneg (Z : Fin n → E × ℝ) : 0 ≤ syncPenalty Z :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma syncPenalty_contDiff : ContDiff ℝ ∞ (syncPenalty : (Fin n → E × ℝ) → ℝ) := by
  apply ContDiff.sum
  intro i _
  exact (timeDeviation n i : (Fin n → E × ℝ) →L[ℝ] ℝ).contDiff.pow 2

lemma syncPenalty_eq_zero_iff (Z : Fin n → E × ℝ) :
    syncPenalty Z = 0 ↔ ∀ i, (Z i).2 = timeAverage n Z := by
  rw [syncPenalty, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp [sub_eq_zero]

lemma diagonal_of_syncPenalty_zero (Z : Fin n → E × ℝ) (hZ : syncPenalty Z = 0) :
    diagonalEmbed n (commonProjection n Z) = Z := by
  funext i
  exact Prod.ext rfl (((syncPenalty_eq_zero_iff Z).mp hZ i).symm)

lemma syncPenalty_diagonal (hn : n ≠ 0) (Z : (Fin n → E) × ℝ) :
    syncPenalty (diagonalEmbed n Z) = 0 := by
  rw [syncPenalty_eq_zero_iff]
  intro i
  rw [timeAverage_diagonal hn]
  rfl

lemma commonProjection_direction (hn : n ≠ 0) (q : Fin n → E) :
    commonProjection n (fun i => (q i, (1 : ℝ))) = (q, (1 : ℝ)) := by
  apply Prod.ext
  · rfl
  · simp [Nat.cast_ne_zero.mpr hn]

lemma timeDeviation_direction (hn : n ≠ 0) (q : Fin n → E) (i : Fin n) :
    timeDeviation n i (fun j => (q j, (1 : ℝ))) = 0 := by
  simp [Nat.cast_ne_zero.mpr hn]

lemma syncPenalty_motion (hn : n ≠ 0) (q : Fin n → E)
    (Z : Fin n → E × ℝ) (h : ℝ) :
    syncPenalty (Z + h • (fun i => (q i, (1 : ℝ)))) = syncPenalty Z := by
  simp only [syncPenalty, map_add, map_smul, timeDeviation_direction hn, smul_zero, add_zero]

lemma syncPenalty_hessian_direction (hn : n ≠ 0) (q : Fin n → E)
    (Z : Fin n → E × ℝ) :
    fderiv ℝ (fderiv ℝ (syncPenalty : (Fin n → E × ℝ) → ℝ)) Z
      (fun i => (q i, (1 : ℝ))) (fun i => (q i, (1 : ℝ))) = 0 := by
  rw [← Submission.Lib.IHarmCalculus.deriv2_affine_line Z _
    ((syncPenalty_contDiff.of_le (by norm_num)).contDiffAt)]
  have heq : (fun h : ℝ => syncPenalty (Z + h • (fun i => (q i, (1 : ℝ))))) =
      fun _ => syncPenalty Z := funext (syncPenalty_motion hn q Z)
  rw [heq]
  simp [deriv_const]

/-- Include one spatial variable into the independent spacetime factors. -/
noncomputable def separateSpatialInclusion (i : Fin n) : E →L[ℝ] (Fin n → E × ℝ) :=
  (ContinuousLinearMap.single ℝ (fun _ : Fin n => E × ℝ) i).comp
    (ContinuousLinearMap.inl ℝ E ℝ)

lemma separateSpatialInclusion_snd (i j : Fin n) (v : E) :
    (separateSpatialInclusion i v j).2 = 0 := by
  simp [separateSpatialInclusion, Pi.single_apply, apply_ite]

lemma timeDeviation_spatialInclusion (i j : Fin n) (v : E) :
    timeDeviation n j (separateSpatialInclusion i v) = 0 := by
  simp [timeDeviation_apply, timeAverage_apply, separateSpatialInclusion_snd]

lemma commonProjection_spatialInclusion (i : Fin n) :
    (commonProjection (E := E) n).comp (separateSpatialInclusion i) = spatialInclusion i := by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · funext j
    by_cases hji : j = i <;> simp [separateSpatialInclusion, Pi.single_apply, apply_ite, hji]
  · simp [separateSpatialInclusion_snd]

lemma syncPenalty_hasFDerivAt (Z : Fin n → E × ℝ) :
    HasFDerivAt syncPenalty (∑ i, (2 * timeDeviation n i Z) • timeDeviation n i) Z := by
  have hi (i : Fin n) : HasFDerivAt (fun W => (timeDeviation n i W) ^ 2)
      ((2 * timeDeviation n i Z) • timeDeviation n i) Z := by
    simpa using ((timeDeviation n i : (Fin n → E × ℝ) →L[ℝ] ℝ).hasFDerivAt.pow 2)
  convert HasFDerivAt.sum (u := Finset.univ) (fun i _ => hi i) using 1
  ext W
  simp [syncPenalty, Finset.sum_apply]

lemma syncPenalty_spatialCovector (Z : Fin n → E × ℝ) (i : Fin n) :
    (fderiv ℝ (syncPenalty : (Fin n → E × ℝ) → ℝ) Z).comp
      (separateSpatialInclusion i) = 0 := by
  rw [(syncPenalty_hasFDerivAt Z).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply, smul_eq_mul,
    timeDeviation_spatialInclusion, mul_zero, Finset.sum_const_zero, zero_apply]

/-- Extend a common-time test to independent times with a synchronization penalty. -/
noncomputable def separatedTest (lam : ℝ) (Φ : (Fin n → E) × ℝ → ℝ)
    (Z : Fin n → E × ℝ) : ℝ := Φ (commonProjection n Z) + lam * syncPenalty Z

lemma separatedTest_contDiffAt (lam : ℝ) {Φ : (Fin n → E) × ℝ → ℝ}
    (Z : Fin n → E × ℝ) (hΦ : ContDiffAt ℝ 2 Φ (commonProjection n Z)) :
    ContDiffAt ℝ 2 (separatedTest lam Φ) Z :=
  (hΦ.comp Z (commonProjection n : (Fin n → E × ℝ) →L[ℝ] (Fin n → E) × ℝ).contDiff.contDiffAt).add
    (contDiffAt_const.mul ((syncPenalty_contDiff.of_le (by norm_num)).contDiffAt))

lemma separatedTest_fderiv (lam : ℝ) {Φ : (Fin n → E) × ℝ → ℝ}
    (Z : Fin n → E × ℝ) (hΦ : ContDiffAt ℝ 2 Φ (commonProjection n Z)) :
    fderiv ℝ (separatedTest lam Φ) Z =
      (fderiv ℝ Φ (commonProjection n Z)).comp (commonProjection n) +
        lam • fderiv ℝ (syncPenalty : (Fin n → E × ℝ) → ℝ) Z := by
  have hp := (hΦ.differentiableAt (by norm_num)).hasFDerivAt.comp Z
    (commonProjection n : (Fin n → E × ℝ) →L[ℝ] (Fin n → E) × ℝ).hasFDerivAt
  have hq := (((syncPenalty_contDiff : ContDiff ℝ ∞ (syncPenalty : (Fin n → E × ℝ) → ℝ)).differentiable
    (by norm_num)).differentiableAt (x := Z)).hasFDerivAt
  convert (hp.add (hq.const_mul lam)).fderiv using 1
  rfl

lemma separatedTest_spatialCovector (lam : ℝ) {Φ : (Fin n → E) × ℝ → ℝ}
    (Z : Fin n → E × ℝ) (hΦ : ContDiffAt ℝ 2 Φ (commonProjection n Z)) (i : Fin n) :
    (fderiv ℝ (separatedTest lam Φ) Z).comp (separateSpatialInclusion i) =
      (fderiv ℝ Φ (commonProjection n Z)).comp (spatialInclusion i) := by
  rw [separatedTest_fderiv lam Z hΦ]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_assoc, commonProjection_spatialInclusion,
    syncPenalty_spatialCovector, smul_zero, add_zero]

lemma separatedTest_hessian_direction (hn : n ≠ 0) (lam : ℝ)
    {Φ : (Fin n → E) × ℝ → ℝ} (Z : Fin n → E × ℝ)
    (hΦ : ContDiffAt ℝ 2 Φ (commonProjection n Z)) (q : Fin n → E) :
    fderiv ℝ (fderiv ℝ (separatedTest lam Φ)) Z
      (fun i => (q i, (1 : ℝ))) (fun i => (q i, (1 : ℝ))) =
    fderiv ℝ (fderiv ℝ Φ) (commonProjection n Z) (q, (1 : ℝ)) (q, (1 : ℝ)) := by
  rw [← Submission.Lib.IHarmCalculus.deriv2_affine_line Z _ (separatedTest_contDiffAt lam Z hΦ),
    ← Submission.Lib.IHarmCalculus.deriv2_affine_line (commonProjection n Z) (q, (1 : ℝ)) hΦ]
  have heq : (fun h : ℝ => separatedTest lam Φ (Z + h • (fun i => (q i, (1 : ℝ))))) =
      fun h : ℝ => Φ (commonProjection n Z + h • (q, (1 : ℝ))) + lam * syncPenalty Z := by
    funext h
    dsimp only [separatedTest]
    rw [map_add, map_smul, commonProjection_direction hn, syncPenalty_motion hn]
  rw [heq, deriv_add_const']

end Submission.Obl.iharm_barycentric_subsolution.Sync
