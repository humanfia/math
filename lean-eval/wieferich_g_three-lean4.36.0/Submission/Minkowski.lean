import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

open scoped ENNReal
open Set MeasureTheory

namespace Submission.Minkowski

noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def matrixEuclideanLinear (M : Matrix (Fin 3) (Fin 3) ℝ) : E3 →ₗ[ℝ] E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv.toLinearMap.comp
    ((Matrix.toLin' M).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv.toLinearMap)

theorem matrixEuclideanLinear_injective {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.det ≠ 0) : Function.Injective (matrixEuclideanLinear M) := by
  have hunit : IsUnit M :=
    (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hM)
  have hinj : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 hunit
  intro x y hxy
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  apply hinj
  simpa [matrixEuclideanLinear, LinearMap.comp_apply] using
    congrArg (EuclideanSpace.equiv (Fin 3) ℝ) hxy

def matrixEuclideanEquiv (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M.det ≠ 0) : E3 ≃ₗ[ℝ] E3 :=
  LinearEquiv.ofBijective (matrixEuclideanLinear M)
    ⟨matrixEuclideanLinear_injective hM,
      LinearMap.surjective_of_injective (matrixEuclideanLinear_injective hM)⟩

def matrixEuclideanBasis (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M.det ≠ 0) : Module.Basis (Fin 3) ℝ E3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
    (matrixEuclideanEquiv M hM)

theorem matrixEuclideanBasis_toMatrix
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det ≠ 0) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      (matrixEuclideanBasis M hM) = M := by
  ext i j
  simp [matrixEuclideanBasis, matrixEuclideanEquiv, matrixEuclideanLinear,
    Module.Basis.toMatrix_apply, LinearMap.comp_apply, Matrix.mulVec,
    dotProduct]

theorem volume_fundamentalDomain_euclideanBasis :
    volume (ZSpan.fundamentalDomain
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) = 1 := by
  rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume]
  rw [MeasureTheory.measure_congr
    (ZSpan.fundamentalDomain_ae_parallelepiped
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.addHaar)]
  exact Module.Basis.addHaar_self _

theorem volume_fundamentalDomain_matrixEuclideanBasis
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det ≠ 0) :
    volume (ZSpan.fundamentalDomain (matrixEuclideanBasis M hM)) =
      ENNReal.ofReal |M.det| := by
  rw [ZSpan.measure_fundamentalDomain (matrixEuclideanBasis M hM) volume
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  rw [Module.Basis.det_apply, matrixEuclideanBasis_toMatrix,
    volume_fundamentalDomain_euclideanBasis, mul_one]

theorem exists_int_vector_norm_lt
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det ≠ 0) (r : ℝ)
    (hvolume : ENNReal.ofReal |M.det| * 8 <
      ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) :
    ∃ c : Fin 3 → ℤ, c ≠ 0 ∧
      ‖WithLp.toLp 2 (M.mulVec fun i => (c i : ℝ))‖ < r := by
  let b := matrixEuclideanBasis M hM
  let L : AddSubgroup E3 :=
    (Submodule.span ℤ (Set.range b)).toAddSubgroup
  letI : Countable L := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  have hfund := ZSpan.isAddFundamentalDomain' b volume
  have hvol :
      volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ E3 <
        volume (Metric.ball (0 : E3) r) := by
    rw [volume_fundamentalDomain_matrixEuclideanBasis M hM]
    rw [show Module.finrank ℝ E3 = 3 by simp]
    rw [EuclideanSpace.volume_ball_fin_three]
    norm_num at hvolume ⊢
    exact hvolume
  obtain ⟨x, hx0, hxball⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund (by intro y hy; simpa using hy) (convex_ball 0 r) hvol
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).1 x.property
  refine ⟨c, ?_, ?_⟩
  · intro hc0
    subst c
    simp at hc
    exact hx0 (Subtype.ext hc.symm)
  · rw [Metric.mem_ball, dist_zero_right] at hxball
    rw [← hc] at hxball
    have heq :
        ∑ i, c i • b i =
          WithLp.toLp 2 (M.mulVec fun i => (c i : ℝ)) := by
      apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
      ext j
      simp [b, matrixEuclideanBasis, matrixEuclideanEquiv,
        matrixEuclideanLinear, LinearMap.comp_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
      ring
    rw [heq] at hxball
    exact hxball

theorem exists_int_vector_norm_lt_of_real_volume
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det ≠ 0) (r : ℝ)
    (hr : 0 ≤ r)
    (hvolume : |M.det| * 8 < r ^ 3 * (Real.pi * 4 / 3)) :
    ∃ c : Fin 3 → ℤ, c ≠ 0 ∧
      ‖WithLp.toLp 2 (M.mulVec fun i => (c i : ℝ))‖ < r := by
  apply exists_int_vector_norm_lt M hM r
  rw [← ENNReal.ofReal_ofNat 8,
    ← ENNReal.ofReal_mul (abs_nonneg M.det),
    ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ r ^ 3)]
  have hright : 0 < r ^ 3 * (Real.pi * 4 / 3) :=
    lt_of_le_of_lt (mul_nonneg (abs_nonneg M.det) (by norm_num)) hvolume
  exact (ENNReal.ofReal_lt_ofReal_iff hright).2 hvolume

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def matrixEuclideanLinearTwo (M : Matrix (Fin 2) (Fin 2) ℝ) : E2 →ₗ[ℝ] E2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv.toLinearMap.comp
    ((Matrix.toLin' M).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.toLinearMap)

theorem matrixEuclideanLinearTwo_injective
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) :
    Function.Injective (matrixEuclideanLinearTwo M) := by
  have hunit : IsUnit M :=
    (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hM)
  have hinj : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 hunit
  intro x y hxy
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  apply hinj
  simpa [matrixEuclideanLinearTwo, LinearMap.comp_apply] using
    congrArg (EuclideanSpace.equiv (Fin 2) ℝ) hxy

def matrixEuclideanEquivTwo (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M.det ≠ 0) : E2 ≃ₗ[ℝ] E2 :=
  LinearEquiv.ofBijective (matrixEuclideanLinearTwo M)
    ⟨matrixEuclideanLinearTwo_injective hM,
      LinearMap.surjective_of_injective
        (matrixEuclideanLinearTwo_injective hM)⟩

def matrixEuclideanBasisTwo (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M.det ≠ 0) : Module.Basis (Fin 2) ℝ E2 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
    (matrixEuclideanEquivTwo M hM)

theorem matrixEuclideanBasisTwo_toMatrix
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.toMatrix
      (matrixEuclideanBasisTwo M hM) = M := by
  ext i j
  simp [matrixEuclideanBasisTwo, matrixEuclideanEquivTwo,
    matrixEuclideanLinearTwo, Module.Basis.toMatrix_apply,
    LinearMap.comp_apply, Matrix.mulVec, dotProduct]

theorem volume_fundamentalDomain_euclideanBasisTwo :
    volume (ZSpan.fundamentalDomain
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) = 1 := by
  rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume]
  rw [MeasureTheory.measure_congr
    (ZSpan.fundamentalDomain_ae_parallelepiped
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.addHaar)]
  exact Module.Basis.addHaar_self _

theorem volume_fundamentalDomain_matrixEuclideanBasisTwo
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0) :
    volume (ZSpan.fundamentalDomain (matrixEuclideanBasisTwo M hM)) =
      ENNReal.ofReal |M.det| := by
  rw [ZSpan.measure_fundamentalDomain (matrixEuclideanBasisTwo M hM) volume
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  rw [Module.Basis.det_apply, matrixEuclideanBasisTwo_toMatrix,
    volume_fundamentalDomain_euclideanBasisTwo, mul_one]

theorem exists_int_vector_norm_lt_two
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0) (r : ℝ)
    (hvolume : ENNReal.ofReal |M.det| * 4 <
      ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) :
    ∃ c : Fin 2 → ℤ, c ≠ 0 ∧
      ‖WithLp.toLp 2 (M.mulVec fun i => (c i : ℝ))‖ < r := by
  let b := matrixEuclideanBasisTwo M hM
  let L : AddSubgroup E2 :=
    (Submodule.span ℤ (Set.range b)).toAddSubgroup
  letI : Countable L := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  have hfund := ZSpan.isAddFundamentalDomain' b volume
  have hvol :
      volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ E2 <
        volume (Metric.ball (0 : E2) r) := by
    rw [volume_fundamentalDomain_matrixEuclideanBasisTwo M hM]
    rw [show Module.finrank ℝ E2 = 2 by simp]
    rw [EuclideanSpace.volume_ball_fin_two]
    norm_num at hvolume ⊢
    exact hvolume
  obtain ⟨x, hx0, hxball⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund (by intro y hy; simpa using hy) (convex_ball 0 r) hvol
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).1 x.property
  refine ⟨c, ?_, ?_⟩
  · intro hc0
    subst c
    simp at hc
    exact hx0 (Subtype.ext hc.symm)
  · rw [Metric.mem_ball, dist_zero_right] at hxball
    rw [← hc] at hxball
    have heq :
        ∑ i, c i • b i =
          WithLp.toLp 2 (M.mulVec fun i => (c i : ℝ)) := by
      apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
      ext j
      simp [b, matrixEuclideanBasisTwo, matrixEuclideanEquivTwo,
        matrixEuclideanLinearTwo, LinearMap.comp_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
      ring
    rw [heq] at hxball
    exact hxball

theorem exists_int_vector_norm_lt_two_of_real_volume
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0) (r : ℝ)
    (hr : 0 ≤ r)
    (hvolume : |M.det| * 4 < r ^ 2 * Real.pi) :
    ∃ c : Fin 2 → ℤ, c ≠ 0 ∧
      ‖WithLp.toLp 2 (M.mulVec fun i => (c i : ℝ))‖ < r := by
  apply exists_int_vector_norm_lt_two M hM r
  rw [← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (abs_nonneg M.det),
    ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ r ^ 2)]
  have hright : 0 < r ^ 2 * Real.pi :=
    lt_of_le_of_lt (mul_nonneg (abs_nonneg M.det) (by norm_num)) hvolume
  exact (ENNReal.ofReal_lt_ofReal_iff hright).2 hvolume

end

end Submission.Minkowski
