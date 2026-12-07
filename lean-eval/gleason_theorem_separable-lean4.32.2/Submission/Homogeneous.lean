import Submission.Triple

open scoped InnerProductSpace

namespace Submission.Helpers

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

open LeanEval.Analysis

/-- The point of the unit sphere obtained by normalizing a nonzero vector. -/
noncomputable def normalizePoint (x : H) (hx : x ≠ 0) : Metric.sphere (0 : H) 1 :=
  ⟨(‖x‖ : ℂ)⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx))⟩

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
@[simp]
theorem normalizePoint_coe (x : H) (hx : x ≠ 0) :
    (normalizePoint x hx : H) = (‖x‖ : ℂ)⁻¹ • x := rfl

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem normalizePoint_eq_of_norm_eq_one (x : Metric.sphere (0 : H) 1) :
    normalizePoint (x : H) (norm_ne_zero_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp x.property]
      exact one_ne_zero)) = x := by
  apply Subtype.ext
  simp [normalizePoint, mem_sphere_zero_iff_norm.mp x.property]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem normalizePoint_smul_of_norm_eq_one (c : ℂ) (hc : ‖c‖ = 1) (x : H) (hx : x ≠ 0) :
    normalizePoint (c • x)
        (smul_ne_zero (norm_ne_zero_iff.mp (by simp [hc])) hx) =
      phasePoint c hc (normalizePoint x hx) := by
  apply Subtype.ext
  simp [normalizePoint, phasePoint, norm_smul, hc, smul_smul, mul_comm]

/-- The norm-one phase of a nonzero complex scalar. -/
noncomputable def scalarPhase (c : ℂ) (_hc : c ≠ 0) : ℂ := c * (‖c‖ : ℂ)⁻¹

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
@[simp]
theorem norm_scalarPhase (c : ℂ) (hc : c ≠ 0) : ‖scalarPhase c hc‖ = 1 := by
  rw [scalarPhase, norm_mul, norm_inv]
  simp [norm_ne_zero_iff.mpr hc]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem normalizePoint_smul (c : ℂ) (hc : c ≠ 0) (x : H) (hx : x ≠ 0) :
    normalizePoint (c • x) (smul_ne_zero hc hx) =
      phasePoint (scalarPhase c hc) (norm_scalarPhase c hc) (normalizePoint x hx) := by
  apply Subtype.ext
  simp [normalizePoint, phasePoint, scalarPhase, norm_smul, mul_inv_rev, smul_smul,
    mul_comm, mul_left_comm]

/-- The degree-two homogeneous extension of a frame function from the unit sphere to `H`. -/
noncomputable def frameQuadratic (f : SphereFrameFunction.{u, v} H) (x : H) : ℝ :=
  by
    classical
    exact if hx : x = 0 then 0 else ‖x‖ ^ 2 * f.f (normalizePoint x hx)

omit [TopologicalSpace.SeparableSpace H] in
@[simp]
theorem frameQuadratic_zero (f : SphereFrameFunction.{u, v} H) : frameQuadratic f 0 = 0 := by
  simp [frameQuadratic]

omit [TopologicalSpace.SeparableSpace H] in
@[simp]
theorem frameQuadratic_sphere (f : SphereFrameFunction.{u, v} H)
    (x : Metric.sphere (0 : H) 1) : frameQuadratic f (x : H) = f.f x := by
  have hxnorm : ‖(x : H)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hx : (x : H) ≠ 0 := norm_ne_zero_iff.mp (by simp [hxnorm])
  rw [frameQuadratic, dif_neg hx, hxnorm, one_pow, one_mul]
  rw [normalizePoint_eq_of_norm_eq_one]

theorem frameQuadratic_smul_of_norm_eq_one (f : SphereFrameFunction.{u, v} H)
    (c : ℂ) (hc : ‖c‖ = 1) (x : H) :
    frameQuadratic f (c • x) = frameQuadratic f x := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by simp [hc])
  by_cases hx : x = 0
  · simp [hx]
  · have hcx : c • x ≠ 0 := smul_ne_zero hc0 hx
    rw [frameQuadratic, dif_neg hcx, frameQuadratic, dif_neg hx, norm_smul, hc, one_mul]
    rw [normalizePoint_smul_of_norm_eq_one c hc x hx]
    rw [sphereFrameFunction_phase_invariant]

theorem frameQuadratic_smul (f : SphereFrameFunction.{u, v} H) (c : ℂ) (x : H) :
    frameQuadratic f (c • x) = ‖c‖ ^ 2 * frameQuadratic f x := by
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hx : x = 0
    · simp [hx]
    · have hcx : c • x ≠ 0 := smul_ne_zero hc hx
      rw [frameQuadratic, dif_neg hcx, frameQuadratic, dif_neg hx, norm_smul]
      rw [normalizePoint_smul c hc x hx]
      rw [sphereFrameFunction_phase_invariant]
      ring

@[simp]
theorem frameQuadratic_neg (f : SphereFrameFunction.{u, v} H) (x : H) :
    frameQuadratic f (-x) = frameQuadratic f x := by
  simpa using frameQuadratic_smul f (-1 : ℂ) x

omit [TopologicalSpace.SeparableSpace H] in
theorem frameQuadratic_nonneg (f : SphereFrameFunction.{u, v} H) (x : H) :
    0 ≤ frameQuadratic f x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [frameQuadratic, dif_neg hx]
    exact mul_nonneg (sq_nonneg ‖x‖) (f.nonneg (normalizePoint x hx))

theorem frameQuadratic_le_norm_sq (f : SphereFrameFunction.{u, v} H) (x : H) :
    frameQuadratic f x ≤ ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [frameQuadratic, dif_neg hx]
    exact mul_le_of_le_one_right (sq_nonneg ‖x‖)
      (sphereFrameFunction_mem_Icc f (normalizePoint x hx)).2

theorem abs_frameQuadratic_le_norm_sq (f : SphereFrameFunction.{u, v} H) (x : H) :
    |frameQuadratic f x| ≤ ‖x‖ ^ 2 := by
  rw [abs_of_nonneg (frameQuadratic_nonneg f x)]
  exact frameQuadratic_le_norm_sq f x

omit [TopologicalSpace.SeparableSpace H] in
theorem frameQuadratic_planeRotation_pair
    {ι : Type v} (f : SphereFrameFunction.{u, v} H) (b : HilbertBasis ι ℂ H)
    (i₀ i₁ : ι) (hi : i₀ ≠ i₁) (a d : ℝ) (had : a ^ 2 + d ^ 2 = 1) :
    frameQuadratic f ((a : ℂ) • b i₀ + (d : ℂ) • b i₁) +
        frameQuadratic f ((-(d : ℂ)) • b i₀ + (a : ℂ) • b i₁) =
      frameQuadratic f (b i₀) + frameQuadratic f (b i₁) := by
  have h := sphereFrameFunction_planeRotation_pair f b i₀ i₁ hi a d had
  have hq :
      frameQuadratic f
          (basisPoint (planeRotationHilbertBasis b i₀ i₁ hi a d had) i₀ : H) +
        frameQuadratic f
          (basisPoint (planeRotationHilbertBasis b i₀ i₁ hi a d had) i₁ : H) =
      frameQuadratic f (basisPoint b i₀ : H) +
        frameQuadratic f (basisPoint b i₁ : H) := by
    simpa only [← frameQuadratic_sphere] using h
  simpa [planeRotationFamily, hi] using hq

theorem frameQuadratic_orthonormal_pair_parallelogram
    {ι : Type v} (f : SphereFrameFunction.{u, v} H) (b : HilbertBasis ι ℂ H)
    (i₀ i₁ : ι) (hi : i₀ ≠ i₁) :
    frameQuadratic f (b i₀ + b i₁) + frameQuadratic f (b i₀ - b i₁) =
      2 * frameQuadratic f (b i₀) + 2 * frameQuadratic f (b i₁) := by
  let a : ℝ := Real.sqrt 2 / 2
  have ha : 0 ≤ a := div_nonneg (Real.sqrt_nonneg 2) (by norm_num)
  have ha2 : a ^ 2 = (1 : ℝ) / 2 := by
    dsimp [a]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have haa : a ^ 2 + a ^ 2 = 1 := by linarith
  have h := frameQuadratic_planeRotation_pair f b i₀ i₁ hi a a haa
  have hplus :
      (a : ℂ) • b i₀ + (a : ℂ) • b i₁ = (a : ℂ) • (b i₀ + b i₁) := by
    module
  have hminus :
      (-(a : ℂ)) • b i₀ + (a : ℂ) • b i₁ =
        (a : ℂ) • (-(b i₀ - b i₁)) := by
    module
  have hnorm : ‖(a : ℂ)‖ ^ 2 = (1 : ℝ) / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
    exact ha2
  rw [hplus, hminus, frameQuadratic_smul, frameQuadratic_smul, hnorm,
    frameQuadratic_neg] at h
  linarith

theorem frameQuadratic_orthonormalTriple_pair_parallelogram
    (f : SphereFrameFunction.{u, v} H) (p : Fin 3 → H) (hp : Orthonormal ℂ p)
    (i j : Fin 3) (hij : i ≠ j) :
    frameQuadratic f (p i + p j) + frameQuadratic f (p i - p j) =
      2 * frameQuadratic f (p i) + 2 * frameQuadratic f (p j) := by
  let b : HilbertBasis (LiftedTripleGSIndex.{u, v} p) ℂ H := hilbertBasisWithTriple p
  let i' : LiftedTripleGSIndex.{u, v} p := tripleIndex p hp i
  let j' : LiftedTripleGSIndex.{u, v} p := tripleIndex p hp j
  have hbi : b i' = p i := by
    change hilbertBasisWithTriple p (tripleIndex p hp i) = p i
    exact hilbertBasisWithTriple_tripleIndex p hp i
  have hbj : b j' = p j := by
    change hilbertBasisWithTriple p (tripleIndex p hp j) = p j
    exact hilbertBasisWithTriple_tripleIndex p hp j
  have hne : i' ≠ j' := by
    intro h
    have hpij : p i = p j := by
      rw [← hbi, ← hbj, h]
    have horth := hp.2 hij
    change inner ℂ (p i) (p j) = 0 at horth
    rw [hpij] at horth
    rw [inner_self_eq_norm_sq_to_K, hp.1 j] at horth
    norm_num at horth
  simpa only [hbi, hbj] using
    frameQuadratic_orthonormal_pair_parallelogram f b i' j' hne

end Submission.Helpers
