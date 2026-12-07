import Submission.NormalizedExtension

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open scoped RealInnerProductSpace

private theorem normalizedLinear_trace_isInteger
    (G : CrystallographicGroup 2) (h : normalizedAffineImage G) :
    ∃ z : ℤ,
      (z : ℝ) =
        LinearMap.trace ℝ (E 2)
          (h.1.linear : E 2 →ₗ[ℝ] E 2) := by
  let b : Module.Basis (Fin 2) ℝ (E 2) := standardBasis 2
  have hmem (j : Fin 2) :
      h.1.linear (b j) ∈ standardLattice 2 := by
    apply
      (normalizedAffineImage_linear_preserves_standardLattice
        G h.property (b j)).mp
    exact Submodule.subset_span ⟨j, rfl⟩
  have hmem' (j : Fin 2) :
      h.1.linear (b j) ∈ Submodule.span ℤ (Set.range b) := by
    simpa [b, standardLattice] using hmem j
  obtain ⟨z₀, hz₀⟩ :=
    (b.mem_span_iff_repr_mem ℤ (h.1.linear (b 0))).mp (hmem' 0) 0
  obtain ⟨z₁, hz₁⟩ :=
    (b.mem_span_iff_repr_mem ℤ (h.1.linear (b 1))).mp (hmem' 1) 1
  refine ⟨z₀ + z₁, ?_⟩
  change (algebraMap ℤ ℝ) (z₀ + z₁) = _
  rw [map_add, hz₀, hz₁, LinearMap.trace_eq_matrix_trace ℝ b]
  simp [Matrix.trace_fin_two, LinearMap.toMatrix_apply]

theorem linearIsometry_trace_mem_Icc
    (f : E 2 ≃ₗᵢ[ℝ] E 2) :
    LinearMap.trace ℝ (E 2)
        (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) ∈
      Set.Icc (-2 : ℝ) 2 := by
  let b : OrthonormalBasis (Fin 2) ℝ (E 2) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  have hnorm (i : Fin 2) : ‖f (b i)‖ = 1 := by
    rw [f.norm_map, b.norm_eq_one]
  have h₀ :=
    real_inner_mem_Icc_of_norm_eq_one (b.norm_eq_one 0) (hnorm 0)
  have h₁ :=
    real_inner_mem_Icc_of_norm_eq_one (b.norm_eq_one 1) (hnorm 1)
  have htrace :
      LinearMap.trace ℝ (E 2)
          (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) =
        inner ℝ (b 0) (f (b 0)) + inner ℝ (b 1) (f (b 1)) := by
    simpa [Fin.sum_univ_two] using
      LinearMap.trace_eq_sum_inner
        (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) b
  constructor
  · rw [htrace]
    linarith [h₀.1, h₁.1]
  · rw [htrace]
    linarith [h₀.2, h₁.2]

/-- A planar linear isometry has determinant `1` or `-1`. -/
theorem planarLinearIsometry_det_eq_one_or_neg_one
    (f : E 2 ≃ₗᵢ[ℝ] E 2) :
    LinearMap.det (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = 1 ∨
      LinearMap.det (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = -1 := by
  let b : OrthonormalBasis (Fin 2) ℝ (E 2) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  rw [← sq_eq_one_iff]
  simpa [unitary, sq] using!
    Matrix.det_of_mem_unitary
      (f.toMatrix_mem_unitaryGroup b b)

/-- An orientation-reversing planar linear isometry has trace zero. -/
theorem linearIsometry_trace_eq_zero_of_det_eq_neg_one
    (f : E 2 ≃ₗᵢ[ℝ] E 2)
    (hdet :
      LinearMap.det (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = -1) :
    LinearMap.trace ℝ (E 2)
        (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = 0 := by
  let b : OrthonormalBasis (Fin 2) ℝ (E 2) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis
      (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2)
  have horth : star M * M = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp
      (f.toMatrix_mem_unitaryGroup b b)
  have hcol₀ := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N 0 0) horth
  have hcol₁ := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N 1 1) horth
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hcol₀ hcol₁
  have hdetM : Matrix.det M = -1 := by
    simpa [M] using hdet
  rw [Matrix.det_fin_two] at hdetM
  have hs₀ : 0 ≤ (M 0 0 + M 1 1) ^ 2 :=
    sq_nonneg (M 0 0 + M 1 1)
  have hs₁ : 0 ≤ (M 1 0 - M 0 1) ^ 2 :=
    sq_nonneg (M 1 0 - M 0 1)
  have hsum :
      (M 0 0 + M 1 1) ^ 2 +
          (M 1 0 - M 0 1) ^ 2 = 0 := by
    nlinarith
  have hdiag : M 0 0 + M 1 1 = 0 := by
    nlinarith
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simpa [M, Matrix.trace_fin_two] using hdiag

theorem linearIsometry_eq_one_of_trace_eq_two
    (f : E 2 ≃ₗᵢ[ℝ] E 2)
    (htrace :
      LinearMap.trace ℝ (E 2)
          (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = 2) :
    f.toLinearEquiv = 1 := by
  let b : OrthonormalBasis (Fin 2) ℝ (E 2) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  have hnorm (i : Fin 2) : ‖f (b i)‖ = 1 := by
    rw [f.norm_map, b.norm_eq_one]
  have h₀ :=
    real_inner_mem_Icc_of_norm_eq_one (b.norm_eq_one 0) (hnorm 0)
  have h₁ :=
    real_inner_mem_Icc_of_norm_eq_one (b.norm_eq_one 1) (hnorm 1)
  have hsum :
      inner ℝ (b 0) (f (b 0)) + inner ℝ (b 1) (f (b 1)) = 2 := by
    calc
      _ = LinearMap.trace ℝ (E 2)
          (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) := by
        symm
        simpa [Fin.sum_univ_two] using
          LinearMap.trace_eq_sum_inner
            (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) b
      _ = 2 := htrace
  have hinner₀ : inner ℝ (b 0) (f (b 0)) = 1 := by
    linarith [h₀.2, h₁.2]
  have hinner₁ : inner ℝ (b 1) (f (b 1)) = 1 := by
    linarith [h₀.2, h₁.2]
  apply LinearEquiv.toLinearMap_injective
  apply b.toBasis.ext
  intro i
  fin_cases i
  · simpa using
      ((inner_eq_one_iff_of_norm_eq_one
        (b.norm_eq_one 0) (hnorm 0)).mp hinner₀).symm
  · simpa using
      ((inner_eq_one_iff_of_norm_eq_one
        (b.norm_eq_one 1) (hnorm 1)).mp hinner₁).symm

theorem linearIsometry_eq_neg_of_trace_eq_neg_two
    (f : E 2 ≃ₗᵢ[ℝ] E 2)
    (htrace :
      LinearMap.trace ℝ (E 2)
          (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = -2) :
    f.toLinearEquiv = LinearEquiv.neg ℝ := by
  let b : OrthonormalBasis (Fin 2) ℝ (E 2) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  have hnorm (i : Fin 2) : ‖f (b i)‖ = 1 := by
    rw [f.norm_map, b.norm_eq_one]
  have h₀ :=
    real_inner_mem_Icc_of_norm_eq_one (b.norm_eq_one 0) (hnorm 0)
  have h₁ :=
    real_inner_mem_Icc_of_norm_eq_one (b.norm_eq_one 1) (hnorm 1)
  have hsum :
      inner ℝ (b 0) (f (b 0)) + inner ℝ (b 1) (f (b 1)) = -2 := by
    calc
      _ = LinearMap.trace ℝ (E 2)
          (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) := by
        symm
        simpa [Fin.sum_univ_two] using
          LinearMap.trace_eq_sum_inner
            (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) b
      _ = -2 := htrace
  have hinner₀ : inner ℝ (b 0) (f (b 0)) = -1 := by
    linarith [h₀.1, h₁.1]
  have hinner₁ : inner ℝ (b 1) (f (b 1)) = -1 := by
    linarith [h₀.1, h₁.1]
  apply LinearEquiv.toLinearMap_injective
  apply b.toBasis.ext
  intro i
  fin_cases i
  · have hneg : -f (b 0) = b 0 :=
      ((inner_eq_neg_one_iff_of_norm_eq_one
        (b.norm_eq_one 0) (hnorm 0)).mp hinner₀).symm
    simpa using (neg_eq_iff_eq_neg.mp hneg)
  · have hneg : -f (b 1) = b 1 :=
      ((inner_eq_neg_one_iff_of_norm_eq_one
        (b.norm_eq_one 1) (hnorm 1)).mp hinner₁).symm
    simpa using (neg_eq_iff_eq_neg.mp hneg)

/-- Cayley--Hamilton in explicit `2 × 2` matrix form. -/
theorem finTwo_cayleyHamilton
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M ^ 2 = M.trace • M - M.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.trace_fin_two, Matrix.det_fin_two] <;>
    ring

private theorem linearEquiv_pow_eq_one_of_matrix_pow_eq_one
    (A : E 2 ≃ₗ[ℝ] E 2) (n : ℕ)
    (hpow :
      (LinearMap.toMatrix (standardBasis 2) (standardBasis 2)
        (A : E 2 →ₗ[ℝ] E 2)) ^ n = 1) :
    A ^ n = 1 := by
  apply LinearEquiv.toLinearMap_injective
  change
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom (A ^ n) =
      LinearEquiv.automorphismGroup.toLinearMapMonoidHom 1
  rw [map_pow, map_one]
  apply
    (LinearMap.toMatrix (standardBasis 2) (standardBasis 2)).injective
  rw [← LinearMap.toMatrix_pow]
  simpa using hpow

private theorem linearEquiv_pow_two_of_trace_zero_det_neg_one
    (A : E 2 ≃ₗ[ℝ] E 2)
    (htrace :
      LinearMap.trace ℝ (E 2) (A : E 2 →ₗ[ℝ] E 2) = 0)
    (hdet : LinearMap.det (A : E 2 →ₗ[ℝ] E 2) = -1) :
    A ^ 2 = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrix (standardBasis 2) (standardBasis 2)
      (A : E 2 →ₗ[ℝ] E 2)
  have htraceM : M.trace = 0 := by
    simpa [M, LinearMap.trace_eq_matrix_trace ℝ (standardBasis 2)] using htrace
  have hdetM : M.det = -1 := by
    simpa [M] using hdet
  have hM : M ^ 2 = 1 := by
    simpa [htraceM, hdetM] using finTwo_cayleyHamilton M
  exact linearEquiv_pow_eq_one_of_matrix_pow_eq_one A 2 hM

/-- Every orientation-reversing planar linear isometry is an involution. -/
theorem planarLinearIsometry_sq_eq_one_of_det_eq_neg_one
    (f : E 2 ≃ₗᵢ[ℝ] E 2)
    (hdet :
      LinearMap.det
          (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = -1) :
    f ^ 2 = 1 := by
  have htrace :=
    linearIsometry_trace_eq_zero_of_det_eq_neg_one f hdet
  have hpow :=
    linearEquiv_pow_two_of_trace_zero_det_neg_one
      f.toLinearEquiv htrace hdet
  apply LinearIsometryEquiv.ext
  intro x
  have hx := DFunLike.congr_fun hpow x
  simpa [pow_two] using hx

/-- Trace `-1` and determinant `1` force the cube to be the identity. -/
theorem linearEquiv_pow_three_of_trace_neg_one_det_one
    (A : E 2 ≃ₗ[ℝ] E 2)
    (htrace :
      LinearMap.trace ℝ (E 2) (A : E 2 →ₗ[ℝ] E 2) = -1)
    (hdet : LinearMap.det (A : E 2 →ₗ[ℝ] E 2) = 1) :
    A ^ 3 = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrix (standardBasis 2) (standardBasis 2)
      (A : E 2 →ₗ[ℝ] E 2)
  have htraceM : M.trace = -1 := by
    simpa [M, LinearMap.trace_eq_matrix_trace ℝ (standardBasis 2)] using htrace
  have hdetM : M.det = 1 := by
    simpa [M] using hdet
  have hM₂ : M ^ 2 = -M - 1 := by
    simpa [htraceM, hdetM] using finTwo_cayleyHamilton M
  have hM₃ : M ^ 3 = 1 := by
    calc
      M ^ 3 = M ^ 2 * M := pow_succ M 2
      _ = (-M - 1) * M := by rw [hM₂]
      _ = -(M ^ 2) - M := by noncomm_ring
      _ = -(-M - 1) - M := by rw [hM₂]
      _ = 1 := by noncomm_ring
  exact linearEquiv_pow_eq_one_of_matrix_pow_eq_one A 3 hM₃

private theorem linearEquiv_pow_four_of_trace_zero_det_one
    (A : E 2 ≃ₗ[ℝ] E 2)
    (htrace :
      LinearMap.trace ℝ (E 2) (A : E 2 →ₗ[ℝ] E 2) = 0)
    (hdet : LinearMap.det (A : E 2 →ₗ[ℝ] E 2) = 1) :
    A ^ 4 = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrix (standardBasis 2) (standardBasis 2)
      (A : E 2 →ₗ[ℝ] E 2)
  have htraceM : M.trace = 0 := by
    simpa [M, LinearMap.trace_eq_matrix_trace ℝ (standardBasis 2)] using htrace
  have hdetM : M.det = 1 := by
    simpa [M] using hdet
  have hM₂ : M ^ 2 = -1 := by
    simpa [htraceM, hdetM] using finTwo_cayleyHamilton M
  have hM₄ : M ^ 4 = 1 := by
    calc
      M ^ 4 = (M ^ 2) ^ 2 := by
        exact pow_mul M 2 2
      _ = M ^ 2 * M ^ 2 := pow_two _
      _ = (-1) * (-1) := by rw [hM₂]
      _ = 1 := by noncomm_ring
  exact linearEquiv_pow_eq_one_of_matrix_pow_eq_one A 4 hM₄

/-- Trace zero and determinant one force the square to be negative identity. -/
theorem linearEquiv_pow_two_eq_neg_of_trace_zero_det_one
    (A : E 2 ≃ₗ[ℝ] E 2)
    (htrace :
      LinearMap.trace ℝ (E 2) (A : E 2 →ₗ[ℝ] E 2) = 0)
    (hdet : LinearMap.det (A : E 2 →ₗ[ℝ] E 2) = 1) :
    A ^ 2 = LinearEquiv.neg ℝ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrix (standardBasis 2) (standardBasis 2)
      (A : E 2 →ₗ[ℝ] E 2)
  have htraceM : M.trace = 0 := by
    simpa [M, LinearMap.trace_eq_matrix_trace ℝ (standardBasis 2)] using
      htrace
  have hdetM : M.det = 1 := by
    simpa [M] using hdet
  have hM₂ : M ^ 2 = -1 := by
    simpa [htraceM, hdetM] using finTwo_cayleyHamilton M
  apply LinearEquiv.toLinearMap_injective
  change
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom (A ^ 2) =
      LinearEquiv.automorphismGroup.toLinearMapMonoidHom
        (LinearEquiv.neg ℝ)
  rw [map_pow]
  apply
    (LinearMap.toMatrix
      (standardBasis 2) (standardBasis 2)).injective
  rw [← LinearMap.toMatrix_pow]
  have hneg :
      LinearEquiv.automorphismGroup.toLinearMapMonoidHom
          (LinearEquiv.neg ℝ : E 2 ≃ₗ[ℝ] E 2) =
        (-1 : E 2 →ₗ[ℝ] E 2) := by
    ext x
    rfl
  rw [hneg]
  simpa [M] using hM₂

/-- Trace `1` and determinant `1` force the sixth power to be the identity. -/
theorem linearEquiv_pow_six_of_trace_one_det_one
    (A : E 2 ≃ₗ[ℝ] E 2)
    (htrace :
      LinearMap.trace ℝ (E 2) (A : E 2 →ₗ[ℝ] E 2) = 1)
    (hdet : LinearMap.det (A : E 2 →ₗ[ℝ] E 2) = 1) :
    A ^ 6 = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrix (standardBasis 2) (standardBasis 2)
      (A : E 2 →ₗ[ℝ] E 2)
  have htraceM : M.trace = 1 := by
    simpa [M, LinearMap.trace_eq_matrix_trace ℝ (standardBasis 2)] using htrace
  have hdetM : M.det = 1 := by
    simpa [M] using hdet
  have hM₂ : M ^ 2 = M - 1 := by
    simpa [htraceM, hdetM] using finTwo_cayleyHamilton M
  have hM₃ : M ^ 3 = -1 := by
    calc
      M ^ 3 = M ^ 2 * M := pow_succ M 2
      _ = (M - 1) * M := by rw [hM₂]
      _ = M ^ 2 - M := by noncomm_ring
      _ = (M - 1) - M := by rw [hM₂]
      _ = -1 := by noncomm_ring
  have hM₆ : M ^ 6 = 1 := by
    calc
      M ^ 6 = (M ^ 3) ^ 2 := by
        exact pow_mul M 3 2
      _ = M ^ 3 * M ^ 3 := pow_two _
      _ = (-1) * (-1) := by rw [hM₃]
      _ = 1 := by noncomm_ring
  exact linearEquiv_pow_eq_one_of_matrix_pow_eq_one A 6 hM₆

/-- Trace one and determinant one force the cube to be negative identity. -/
theorem linearEquiv_pow_three_eq_neg_of_trace_one_det_one
    (A : E 2 ≃ₗ[ℝ] E 2)
    (htrace :
      LinearMap.trace ℝ (E 2) (A : E 2 →ₗ[ℝ] E 2) = 1)
    (hdet : LinearMap.det (A : E 2 →ₗ[ℝ] E 2) = 1) :
    A ^ 3 = LinearEquiv.neg ℝ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrix (standardBasis 2) (standardBasis 2)
      (A : E 2 →ₗ[ℝ] E 2)
  have htraceM : M.trace = 1 := by
    simpa [M, LinearMap.trace_eq_matrix_trace ℝ (standardBasis 2)] using
      htrace
  have hdetM : M.det = 1 := by
    simpa [M] using hdet
  have hM₂ : M ^ 2 = M - 1 := by
    simpa [htraceM, hdetM] using finTwo_cayleyHamilton M
  have hM₃ : M ^ 3 = -1 := by
    calc
      M ^ 3 = M ^ 2 * M := pow_succ M 2
      _ = (M - 1) * M := by rw [hM₂]
      _ = M ^ 2 - M := by noncomm_ring
      _ = (M - 1) - M := by rw [hM₂]
      _ = -1 := by noncomm_ring
  apply LinearEquiv.toLinearMap_injective
  change
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom (A ^ 3) =
      LinearEquiv.automorphismGroup.toLinearMapMonoidHom
        (LinearEquiv.neg ℝ)
  rw [map_pow]
  apply
    (LinearMap.toMatrix
      (standardBasis 2) (standardBasis 2)).injective
  rw [← LinearMap.toMatrix_pow]
  have hneg :
      LinearEquiv.automorphismGroup.toLinearMapMonoidHom
          (LinearEquiv.neg ℝ : E 2 ≃ₗ[ℝ] E 2) =
        (-1 : E 2 →ₗ[ℝ] E 2) := by
    ext x
    rfl
  rw [hneg]
  simpa [M] using hM₃

/--
Every normalized planar point-group element has one of the crystallographic
orders: its square, cube, fourth power, or sixth power is the identity.
-/
theorem normalizedAffineElement_crystallographicRestriction
    (G : CrystallographicGroup 2) (h : normalizedAffineImage G) :
    h.1.linear ^ 2 = 1 ∨
      h.1.linear ^ 3 = 1 ∨
        h.1.linear ^ 4 = 1 ∨
          h.1.linear ^ 6 = 1 := by
  obtain ⟨g, hg⟩ := (mem_normalizedAffineImage_iff G h.1).mp h.property
  let e : E 2 ≃ₗ[ℝ] E 2 := normalizingLinear G
  let f : E 2 ≃ₗᵢ[ℝ] E 2 := g.1.linearIsometryEquiv
  have hlinear :
      h.1.linear = e * f.toLinearEquiv * e⁻¹ := by
    rw [hg]
    rfl
  have hconj :
      (h.1.linear : E 2 →ₗ[ℝ] E 2) =
        e.conj (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) := by
    rw [hlinear]
    rfl
  have htraceEq :
      LinearMap.trace ℝ (E 2)
          (h.1.linear : E 2 →ₗ[ℝ] E 2) =
        LinearMap.trace ℝ (E 2)
          (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) := by
    rw [hconj, LinearMap.trace_conj']
  have hdetEq :
      LinearMap.det (h.1.linear : E 2 →ₗ[ℝ] E 2) =
        LinearMap.det (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) := by
    rw [hconj]
    change
      LinearMap.det
          ((e : E 2 →ₗ[ℝ] E 2) ∘ₗ
            (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) ∘ₗ
              (e.symm : E 2 →ₗ[ℝ] E 2)) =
        LinearMap.det (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2)
    exact
      LinearMap.det_conj
        (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) e
  have hbounds :
      LinearMap.trace ℝ (E 2)
          (h.1.linear : E 2 →ₗ[ℝ] E 2) ∈
        Set.Icc (-2 : ℝ) 2 := by
    rw [htraceEq]
    exact linearIsometry_trace_mem_Icc f
  obtain ⟨z, hz⟩ := normalizedLinear_trace_isInteger G h
  have hzlowerReal : (-2 : ℝ) ≤ (z : ℝ) := by
    rw [hz]
    exact hbounds.1
  have hzupperReal : (z : ℝ) ≤ 2 := by
    rw [hz]
    exact hbounds.2
  have hzlower : (-2 : ℤ) ≤ z := by
    exact_mod_cast hzlowerReal
  have hzupper : z ≤ (2 : ℤ) := by
    exact_mod_cast hzupperReal
  have hzcases :
      z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by
    omega
  rcases hzcases with hzneg₂ | hzneg₁ | hzzero | hzone | hztwo
  · left
    have htraceF :
        LinearMap.trace ℝ (E 2)
            (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = -2 := by
      calc
        _ = LinearMap.trace ℝ (E 2)
            (h.1.linear : E 2 →ₗ[ℝ] E 2) := htraceEq.symm
        _ = (z : ℝ) := hz.symm
        _ = -2 := by norm_num [hzneg₂]
    have hf : f.toLinearEquiv = LinearEquiv.neg ℝ :=
      linearIsometry_eq_neg_of_trace_eq_neg_two f htraceF
    have hf₂ : f.toLinearEquiv ^ 2 = 1 := by
      rw [hf]
      ext x
      simp [pow_two]
    rw [hlinear]
    calc
      (e * f.toLinearEquiv * e⁻¹) ^ 2 =
          e * f.toLinearEquiv ^ 2 * e⁻¹ := by
        simp only [pow_two]
        group
      _ = 1 := by rw [hf₂]; group
  · have htraceH :
        LinearMap.trace ℝ (E 2)
            (h.1.linear : E 2 →ₗ[ℝ] E 2) = -1 := by
      calc
        _ = (z : ℝ) := hz.symm
        _ = -1 := by norm_num [hzneg₁]
    rcases planarLinearIsometry_det_eq_one_or_neg_one f with hdet | hdet
    · right
      left
      exact
        linearEquiv_pow_three_of_trace_neg_one_det_one h.1.linear
          htraceH (hdetEq.trans hdet)
    · have htraceFzero :=
        linearIsometry_trace_eq_zero_of_det_eq_neg_one f hdet
      have : False := by
        rw [← htraceEq, htraceH] at htraceFzero
        norm_num at htraceFzero
      contradiction
  · have htraceH :
        LinearMap.trace ℝ (E 2)
            (h.1.linear : E 2 →ₗ[ℝ] E 2) = 0 := by
      calc
        _ = (z : ℝ) := hz.symm
        _ = 0 := by norm_num [hzzero]
    rcases planarLinearIsometry_det_eq_one_or_neg_one f with hdet | hdet
    · right
      right
      left
      exact
        linearEquiv_pow_four_of_trace_zero_det_one h.1.linear
          htraceH (hdetEq.trans hdet)
    · left
      exact
        linearEquiv_pow_two_of_trace_zero_det_neg_one h.1.linear
          htraceH (hdetEq.trans hdet)
  · have htraceH :
        LinearMap.trace ℝ (E 2)
            (h.1.linear : E 2 →ₗ[ℝ] E 2) = 1 := by
      calc
        _ = (z : ℝ) := hz.symm
        _ = 1 := by norm_num [hzone]
    rcases planarLinearIsometry_det_eq_one_or_neg_one f with hdet | hdet
    · right
      right
      right
      exact
        linearEquiv_pow_six_of_trace_one_det_one h.1.linear
          htraceH (hdetEq.trans hdet)
    · have htraceFzero :=
        linearIsometry_trace_eq_zero_of_det_eq_neg_one f hdet
      have : False := by
        rw [← htraceEq, htraceH] at htraceFzero
        norm_num at htraceFzero
      contradiction
  · left
    have htraceF :
        LinearMap.trace ℝ (E 2)
            (f.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = 2 := by
      calc
        _ = LinearMap.trace ℝ (E 2)
            (h.1.linear : E 2 →ₗ[ℝ] E 2) := htraceEq.symm
        _ = (z : ℝ) := hz.symm
        _ = 2 := by norm_num [hztwo]
    have hf : f.toLinearEquiv = 1 :=
      linearIsometry_eq_one_of_trace_eq_two f htraceF
    have hf₂ : f.toLinearEquiv ^ 2 = 1 := by
      rw [hf]
      simp
    rw [hlinear]
    calc
      (e * f.toLinearEquiv * e⁻¹) ^ 2 =
          e * f.toLinearEquiv ^ 2 * e⁻¹ := by
        simp only [pow_two]
        group
      _ = 1 := by rw [hf₂]; group

/--
The finite normalized point group satisfies the planar crystallographic
restriction element by element.
-/
theorem normalizedPointGroup_crystallographicRestriction
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range) :
    (A : E 2 ≃ₗ[ℝ] E 2) ^ 2 = 1 ∨
      (A : E 2 ≃ₗ[ℝ] E 2) ^ 3 = 1 ∨
        (A : E 2 ≃ₗ[ℝ] E 2) ^ 4 = 1 ∨
          (A : E 2 ≃ₗ[ℝ] E 2) ^ 6 = 1 := by
  rcases A.property with ⟨h, hh⟩
  have hlinear : h.1.linear = (A : E 2 ≃ₗ[ℝ] E 2) := by
    simpa only [normalizedLinearPartHom_apply] using hh
  simpa only [hlinear] using
    normalizedAffineElement_crystallographicRestriction G h

/--
The exponent of every normalized planar point group divides `12`.
-/
theorem normalizedPointGroup_pow_twelve
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range) :
    (A : E 2 ≃ₗ[ℝ] E 2) ^ 12 = 1 := by
  rcases normalizedPointGroup_crystallographicRestriction G A with
    h₂ | h₃ | h₄ | h₆
  · calc
      (A : E 2 ≃ₗ[ℝ] E 2) ^ 12 =
          ((A : E 2 ≃ₗ[ℝ] E 2) ^ 2) ^ 6 :=
        pow_mul (A : E 2 ≃ₗ[ℝ] E 2) 2 6
      _ = 1 := by rw [h₂]; simp
  · calc
      (A : E 2 ≃ₗ[ℝ] E 2) ^ 12 =
          ((A : E 2 ≃ₗ[ℝ] E 2) ^ 3) ^ 4 :=
        pow_mul (A : E 2 ≃ₗ[ℝ] E 2) 3 4
      _ = 1 := by rw [h₃]; simp
  · calc
      (A : E 2 ≃ₗ[ℝ] E 2) ^ 12 =
          ((A : E 2 ≃ₗ[ℝ] E 2) ^ 4) ^ 3 :=
        pow_mul (A : E 2 ≃ₗ[ℝ] E 2) 4 3
      _ = 1 := by rw [h₄]; simp
  · calc
      (A : E 2 ≃ₗ[ℝ] E 2) ^ 12 =
          ((A : E 2 ≃ₗ[ℝ] E 2) ^ 6) ^ 2 :=
        pow_mul (A : E 2 ≃ₗ[ℝ] E 2) 6 2
      _ = 1 := by rw [h₆]; simp

end

end Submission.Catalogue
