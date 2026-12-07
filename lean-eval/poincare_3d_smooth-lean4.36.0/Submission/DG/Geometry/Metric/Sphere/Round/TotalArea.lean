-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/LinearAlgebra/OrthogonalFixedVector.lean, DifferentialGeometry/Geometry/Metric/LinearAlgebra/NormalFixedVector.lean, DifferentialGeometry/Geometry/Metric/Sphere/Round/GraphParametrization.lean, DifferentialGeometry/Geometry/Metric/Sphere/Round/Area.lean, DifferentialGeometry/Geometry/Metric/Sphere/Round/TotalArea.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Submission.DG.Geometry.Metric.Coordinates.ChartGram
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Submission.DG.Geometry.Metric.Sphere.Round.Metric
import Submission.DG.Geometry.Comparison.Volume.Model
import Submission.DG.Analysis.Integration.Measure.Parametric.AreaFormula
import Submission.DG.Analysis.Integration.Measure.Riemannian.Euclidean
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Submission.DG.Topology.Manifold.SphereDirection

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/LinearAlgebra/OrthogonalFixedVector.lean ======
section


noncomputable section

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma det_adjoint (f : E →ₗ[ℝ] E) : f.adjoint.det = f.det := by
  let b := stdOrthonormalBasis ℝ E
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis f,
    LinearMap.toMatrix_adjoint]
  simp


theorem det_sub_one_eq_det_mul (A : E ≃ₗᵢ[ℝ] E) :
    (A.toLinearMap - 1).det = A.toLinearMap.det * (1 - A.toLinearMap).det := by
  have hfactor : A.toLinearMap - 1 =
      A.toLinearMap * (1 - A.symm.toLinearMap) := by
    ext x
    simp
  rw [hfactor, map_mul, ← A.adjoint_toLinearMap_eq_symm]
  have hadj : 1 - A.toLinearMap.adjoint = (1 - A.toLinearMap).adjoint := by
    simp
  rw [hadj, det_adjoint]

theorem exists_unit_fixed_vector_of_det_ne (A : E ≃ₗᵢ[ℝ] E)
    (hdet : A.toLinearMap.det ≠ (-1 : ℝ) ^ Module.finrank ℝ E) :
    ∃ v : E, ‖v‖ = 1 ∧ A v = v := by
  have hneg : A.toLinearMap - 1 = (-1 : ℝ) • (1 - A.toLinearMap) := by
    module
  have heq := det_sub_one_eq_det_mul A
  rw [hneg, LinearMap.det_smul] at heq
  have hzero : (1 - A.toLinearMap).det = 0 := by
    exact (mul_eq_mul_right_iff.mp heq).resolve_left hdet.symm
  obtain ⟨v, hv, hv0⟩ := (LinearMap.ker (1 - A.toLinearMap)).ne_bot_iff.mp
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero)
  have hfix : A v = v := by
    change v - A v = 0 at hv
    exact (sub_eq_zero.mp hv).symm
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · simp [norm_smul, norm_ne_zero_iff.mpr hv0]
  · simp [hfix]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/LinearAlgebra/OrthogonalFixedVector.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/LinearAlgebra/NormalFixedVector.lean ======
section


noncomputable section

namespace DifferentialGeometry.Geometry

open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma map_mem_normal (A : E ≃ₗᵢ[ℝ] E) {u : E} (hu : A u = u)
    {v : E} (hv : v ∈ (ℝ ∙ u)ᗮ) : A v ∈ (ℝ ∙ u)ᗮ := by
  rw [mem_orthogonal_singleton_iff_inner_left] at hv ⊢
  rw [← hu, A.inner_map_map]
  exact hv


def normalIsometry (A : E ≃ₗᵢ[ℝ] E) {u : E} (hu : A u = u) :
    (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ where
  toFun v := ⟨A v, map_mem_normal A hu v.property⟩
  invFun v := ⟨A.symm v, map_mem_normal A.symm
    (by rw [A.symm_apply_eq, hu]) v.property⟩
  left_inv v := by ext; simp
  right_inv v := by ext; simp
  map_add' v w := by ext; simp
  map_smul' c v := by ext; simp
  norm_map' v := A.norm_map v

omit [FiniteDimensional ℝ E] in
@[simp]
lemma normalIsometry_apply (A : E ≃ₗᵢ[ℝ] E) {u : E} (hu : A u = u)
    (v : (ℝ ∙ u)ᗮ) : (normalIsometry A hu v : E) = A v := rfl


theorem det_normalIsometry (A : E ≃ₗᵢ[ℝ] E) {u : E} (hu : A u = u) :
    (normalIsometry A hu).toLinearMap.det = A.toLinearMap.det := by
  let K := ℝ ∙ u
  let e := K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal
  have hline (v : K) : A (v : E) = v := by
    obtain ⟨c, hc⟩ := mem_span_singleton.mp v.property
    rw [← hc, map_smul, hu]
  have hconj : e.symm.toLinearMap ∘ₗ A.toLinearMap ∘ₗ e.toLinearMap =
      (LinearMap.id : K →ₗ[ℝ] K).prodMap (normalIsometry A hu).toLinearMap := by
    apply LinearMap.ext
    intro v
    apply e.injective
    change e (e.symm (A (e v))) = e (v.1, normalIsometry A hu v.2)
    rw [e.apply_symm_apply]
    change A ((v.1 : E) + v.2) = (v.1 : E) + A v.2
    rw [map_add, hline]
  have hd := congrArg LinearMap.det hconj
  have hc := LinearMap.det_conj A.toLinearMap e.symm
  simp only [LinearEquiv.symm_symm] at hc
  rw [hc, LinearMap.det_prodMap, LinearMap.det_id, one_mul] at hd
  exact hd.symm

theorem finrank_normal {u : E} (hu : u ≠ 0) :
    Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E - 1 := by
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu] at h
  omega


theorem exists_unit_normal_fixed_vector (A : E ≃ₗᵢ[ℝ] E) {u : E}
    (hu : u ≠ 0) (hfix : A u = u)
    (hdet : A.toLinearMap.det ≠ (-1 : ℝ) ^ (Module.finrank ℝ E - 1)) :
    ∃ v : E, ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧ A v = v := by
  have hd : (normalIsometry A hfix).toLinearMap.det ≠
      (-1 : ℝ) ^ Module.finrank ℝ (ℝ ∙ u)ᗮ := by
    rwa [det_normalIsometry, finrank_normal hu]
  obtain ⟨v, hv, hAv⟩ := exists_unit_fixed_vector_of_det_ne (normalIsometry A hfix) hd
  refine ⟨v, hv, ?_, congrArg Subtype.val hAv⟩
  exact mem_orthogonal_singleton_iff_inner_right.mp v.property


theorem exists_unit_normal_fixed_vector_of_even (A : E ≃ₗᵢ[ℝ] E) {u : E}
    (hu : u ≠ 0) (hfix : A u = u) (hn : 2 ≤ Module.finrank ℝ E)
    (heven : Even (Module.finrank ℝ E)) (hdet : A.toLinearMap.det = 1) :
    ∃ v : E, ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧ A v = v := by
  apply exists_unit_normal_fixed_vector A hu hfix
  have hp := (Nat.Even.sub_odd (by omega : 1 ≤ Module.finrank ℝ E) heven odd_one).neg_one_pow (α := ℝ)
  rw [hdet, hp]
  norm_num


theorem exists_unit_normal_fixed_vector_of_odd (A : E ≃ₗᵢ[ℝ] E) {u : E}
    (hu : u ≠ 0) (hfix : A u = u)
    (hodd : Odd (Module.finrank ℝ E)) (hdet : A.toLinearMap.det = -1) :
    ∃ v : E, ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧ A v = v := by
  apply exists_unit_normal_fixed_vector A hu hfix
  rw [hdet, (Nat.Odd.sub_odd hodd odd_one).neg_one_pow]
  norm_num

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/LinearAlgebra/NormalFixedVector.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Sphere/Round/GraphParametrization.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Manifold Metric Set Module
open scoped Manifold ContDiff RealInnerProductSpace ENNReal Topology

namespace DifferentialGeometry.Geometry

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {v : E3}

noncomputable def sphereGraphMap (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) (y : E2) : E3 :=
  (R y : E3) + Real.sqrt (1 - ‖y‖ ^ 2) • v

noncomputable def sphereGraphCLM (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) : E2 →L[ℝ] E3 :=
  (Submodule.subtypeL (ℝ ∙ v)ᗮ).comp R.toContinuousLinearMap

theorem sphereGraphMap_inner_base (hv : ‖v‖ = 1) (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) (y : E2) :
    ⟪sphereGraphMap R y, v⟫ = Real.sqrt (1 - ‖y‖ ^ 2) := by
  have h0 : ⟪(R y : E3), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R y).property
  rw [sphereGraphMap, inner_add_left, h0, zero_add, real_inner_smul_left,
    real_inner_self_eq_norm_mul_norm, hv]
  ring

theorem sphereGraphMap_norm_sq (hv : ‖v‖ = 1) (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    (y : E2) (hy : ‖y‖ ≤ 1) : ‖sphereGraphMap R y‖ ^ 2 = 1 := by
  have h0 : ⟪(R y : E3), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R y).property
  have hnorm : ‖(R y : E3)‖ = ‖y‖ := by
    rw [Submodule.norm_coe, R.norm_map]
  have h1 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have horth : ⟪(R y : E3), Real.sqrt (1 - ‖y‖ ^ 2) • v⟫ = 0 := by
    rw [real_inner_smul_right, h0, mul_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (R y : E3)
    (Real.sqrt (1 - ‖y‖ ^ 2) • v) horth
  have h3 : ‖(R y : E3) + Real.sqrt (1 - ‖y‖ ^ 2) • v‖ ^ 2 =
      ‖(R y : E3)‖ ^ 2 + ‖Real.sqrt (1 - ‖y‖ ^ 2) • v‖ ^ 2 := by nlinarith [h2]
  rw [sphereGraphMap, h3, hnorm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    hv, mul_one, Real.sq_sqrt h1]
  ring

theorem hasFDerivAt_sphereGraphMap (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E2} (hy : ‖y‖ < 1) :
    HasFDerivAt (sphereGraphMap (v := v) R)
      (sphereGraphCLM (v := v) R +
        (((1 / (2 * Real.sqrt (1 - ‖y‖ ^ 2))) • (-(2 • innerSL ℝ y))).smulRight v)) y := by
  have h1 : ‖y‖ ^ 2 < 1 := by nlinarith [hy, norm_nonneg y]
  have hne : 1 - ‖y‖ ^ 2 ≠ 0 := by nlinarith
  have hbase : HasFDerivAt (fun y : E2 => 1 - ‖y‖ ^ 2) (-(2 • innerSL ℝ y)) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub 1
  have hsqrt := hbase.sqrt hne
  have hsmul : HasFDerivAt (fun y : E2 => Real.sqrt (1 - ‖y‖ ^ 2) • v)
      (((1 / (2 * Real.sqrt (1 - ‖y‖ ^ 2))) • (-(2 • innerSL ℝ y))).smulRight v) y :=
    hsqrt.smul_const v
  exact (ContinuousLinearMap.hasFDerivAt (sphereGraphCLM (v := v) R)).add hsmul

theorem fderiv_sphereGraphMap_apply (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E2} (hy : ‖y‖ < 1) (z : E2) :
    fderiv ℝ (sphereGraphMap (v := v) R) y z =
      (R z : E3) + (-(⟪y, z⟫ / Real.sqrt (1 - ‖y‖ ^ 2))) • v := by
  rw [(hasFDerivAt_sphereGraphMap (v := v) R hy).fderiv]
  have hφpos : 0 < Real.sqrt (1 - ‖y‖ ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])
  have hscalar : (1 / (2 * Real.sqrt (1 - ‖y‖ ^ 2))) • (-(2 • ⟪y, z⟫)) =
      -(⟪y, z⟫ / Real.sqrt (1 - ‖y‖ ^ 2)) := by
    rw [smul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, neg_apply,
    sphereGraphCLM, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    innerSL_apply_apply]
  change (R z : E3) + ((1 / (2 * Real.sqrt (1 - ‖y‖ ^ 2))) • (-(2 • ⟪y, z⟫))) • v =
    (R z : E3) + (-(⟪y, z⟫ / Real.sqrt (1 - ‖y‖ ^ 2))) • v
  rw [hscalar]


section GraphGram

noncomputable def chartModelBasisTwo : Module.Basis (Fin 2) ℝ E2 :=
  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E2).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))

noncomputable def sphereGraphGram : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => ⟪(chartModelBasisTwo i : E2), (chartModelBasisTwo j : E2)⟫

theorem sphereGraphGram_one_zero : sphereGraphGram 1 0 = sphereGraphGram 0 1 := by
  simp only [sphereGraphGram, Matrix.of_apply, real_inner_comm]

theorem inner_fderiv_sphereGraphMap (hv : ‖v‖ = 1) (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E2} (hy : ‖y‖ < 1) (z z' : E2) :
    ⟪fderiv ℝ (sphereGraphMap (v := v) R) y z,
        fderiv ℝ (sphereGraphMap (v := v) R) y z'⟫ =
      ⟪z, z'⟫ + (⟪y, z⟫ * ⟪y, z'⟫) / (1 - ‖y‖ ^ 2) := by
  have h0z : ⟪(R z : E3), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R z).property
  have h1z : ⟪v, (R z : E3)⟫ = 0 := by rw [real_inner_comm, h0z]
  have h0z' : ⟪(R z' : E3), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R z').property
  have h1z' : ⟪v, (R z' : E3)⟫ = 0 := by rw [real_inner_comm, h0z']
  have hRR : ⟪(R z : E3), (R z' : E3)⟫ = ⟪z, z'⟫ := by
    rw [← Submodule.coe_inner (𝕜 := ℝ) (W := (ℝ ∙ v)ᗮ) (R z) (R z')]
    exact R.inner_map_map z z'
  rw [fderiv_sphereGraphMap_apply (v := v) R hy z,
    fderiv_sphereGraphMap_apply (v := v) R hy z']
  have hsq : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [hy, norm_nonneg y]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h0z, h1z', hRR, real_inner_self_eq_norm_mul_norm, hv, mul_one, mul_zero,
    zero_add]
  rw [div_eq_mul_inv]
  field_simp
  rw [Real.sq_sqrt hsq]
  ring

theorem inner_y_chartBasis (y : E2) (i : Fin 2) :
    ⟪y, (chartModelBasisTwo i : E2)⟫ =
      sphereGraphGram 0 i * (chartModelBasisTwo.repr y 0) +
        sphereGraphGram 1 i * (chartModelBasisTwo.repr y 1) := by
  conv_lhs => rw [← chartModelBasisTwo.sum_repr y]
  rw [Fin.sum_univ_two, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [sphereGraphGram, Matrix.of_apply]
  ring

theorem norm_sq_eq_chart (y : E2) :
    ‖y‖ ^ 2 = sphereGraphGram 0 0 * (chartModelBasisTwo.repr y 0) ^ 2 +
      (sphereGraphGram 0 1 + sphereGraphGram 1 0) *
        (chartModelBasisTwo.repr y 0 * chartModelBasisTwo.repr y 1) +
      sphereGraphGram 1 1 * (chartModelBasisTwo.repr y 1) ^ 2 := by
  set c : Fin 2 → ℝ := fun i => chartModelBasisTwo.repr y i with hc
  have hdecomp : y = ∑ i, c i • (chartModelBasisTwo i : E2) :=
    (chartModelBasisTwo.sum_repr y).symm
  have h : ‖y‖ ^ 2 = ⟪y, y⟫ := by
    rw [real_inner_self_eq_norm_mul_norm]; ring
  conv_lhs => rw [h, hdecomp]
  simp only [Fin.sum_univ_two, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  simp only [sphereGraphGram, Matrix.of_apply, hc]
  ring

theorem sphereGraphGram_matrix_eq (hv : ‖v‖ = 1) (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E2} (hy : ‖y‖ < 1) :
    (Matrix.of fun i j => ⟪fderiv ℝ (sphereGraphMap (v := v) R) y (chartModelBasisTwo i),
        fderiv ℝ (sphereGraphMap (v := v) R) y (chartModelBasisTwo j)⟫) =
      sphereGraphGram + (1 - ‖y‖ ^ 2)⁻¹ •
        Matrix.vecMulVec (fun i => ⟪y, (chartModelBasisTwo i : E2)⟫)
          (fun i => ⟪y, (chartModelBasisTwo i : E2)⟫) := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.of_apply]
  rw [inner_fderiv_sphereGraphMap hv R hy, sphereGraphGram, Matrix.of_apply]
  rw [div_eq_mul_inv]
  ring

end GraphGram

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Sphere/Round/GraphParametrization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Sphere/Round/Area.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Manifold Metric Set Module MeasureTheory
open DifferentialGeometry.Integral.Measure (paramDensity paramGramMatrix paramGramMatrix_apply
  modelHaar riemannianVolumeMeasure)
open scoped Manifold ContDiff RealInnerProductSpace ENNReal Topology Matrix

namespace DifferentialGeometry.Geometry

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

private instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
private instance : Fact (Module.finrank ℝ E2 = 1 + 1) := ⟨by simp⟩

variable {v : E3}

private local instance : MeasurableSpace E2 := borel E2
private local instance : BorelSpace E2 := ⟨rfl⟩

theorem det_add_smul_vecMulVec_transpose_mulVec (B : Matrix (Fin 2) (Fin 2) ℝ)
    (c : Fin 2 → ℝ) (k : ℝ) :
    (B + k • Matrix.vecMulVec (Bᵀ *ᵥ c) (Bᵀ *ᵥ c)).det =
      B.det * (1 + k * (dotProduct c (B *ᵥ c))) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.det_fin_two,
    Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_two, dotProduct]
  ring

private def graphDomain : TopologicalSpace.Opens E2 := ⟨ball (0 : E2) 1, isOpen_ball⟩

private theorem mem_graphDomain_iff {y : E2} : y ∈ graphDomain ↔ y ∈ ball (0 : E2) 1 := Iff.rfl

noncomputable def sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) : E2 → sphere (0 : E3) 1 :=
  fun y => by
    classical
    exact if hy : y ∈ ball (0 : E2) 1 then
      ⟨sphereGraphMap R y, by
        rw [mem_sphere_zero_iff_norm]
        have hle : ‖y‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.mp hy)
        have h := sphereGraphMap_norm_sq hv R y hle
        nlinarith [norm_nonneg (sphereGraphMap R y)]⟩
    else ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩

theorem coe_sphereGraphParametrization (hv : ‖v‖ = 1) (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E2} (hy : y ∈ ball (0 : E2) 1) :
    (sphereGraphParametrization hv R y : E3) = sphereGraphMap R y := by
  rw [sphereGraphParametrization, dite_eq_left hy]

private theorem contDiffAt_sphereGraphMap (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E2} (hy : ‖y‖ < 1) :
    ContDiffAt ℝ ∞ (sphereGraphMap (v := v) R) y := by
  have hpos : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hR : ContDiffAt ℝ ∞ (fun z : E2 => (R z : E3)) y :=
    ((Submodule.subtypeL (ℝ ∙ v)ᗮ).contDiff.comp R.contDiff).contDiffAt
  have hsq : ContDiffAt ℝ ∞ (fun z : E2 => ‖z‖ ^ 2) y := (contDiff_norm_sq ℝ).contDiffAt
  have hsub : ContDiffAt ℝ ∞ (fun z : E2 => 1 - ‖z‖ ^ 2) y := contDiffAt_const.sub hsq
  have hsqrt : ContDiffAt ℝ ∞ (fun z : E2 => Real.sqrt (1 - ‖z‖ ^ 2)) y :=
    hsub.sqrt (by positivity)
  have hsmul : ContDiffAt ℝ ∞ (fun z : E2 => Real.sqrt (1 - ‖z‖ ^ 2) • v) y :=
    hsqrt.smul contDiffAt_const
  exact hR.add hsmul

private theorem sphereGraphMap_mem_sphere (hv : ‖v‖ = 1) (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E2} (hy : ‖y‖ < 1) :
    sphereGraphMap (v := v) R y ∈ sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hle : ‖y‖ ≤ 1 := le_of_lt hy
  have h := sphereGraphMap_norm_sq hv R y hle
  nlinarith [norm_nonneg (sphereGraphMap R y)]

private theorem contMDiff_sphereGraphMap_domain (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (fun y : graphDomain => sphereGraphMap R (y : E2)) := by
  intro y
  exact (contMDiffAt_subtype_iff (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E3)) (U := graphDomain)
    (f := sphereGraphMap R)).mpr
    ((contDiffAt_sphereGraphMap R (mem_ball_zero_iff.mp (mem_graphDomain_iff.mp y.2))).contMDiffAt)

private theorem contMDiff_sphereGraphPoint_domain (hv : ‖v‖ = 1) (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    ContMDiff 𝓘(ℝ, E2) (𝓡 2) ∞ (fun y : graphDomain =>
      (⟨sphereGraphMap R (y : E2),
        sphereGraphMap_mem_sphere hv R (mem_ball_zero_iff.mp (mem_graphDomain_iff.mp y.2))⟩ :
          sphere (0 : E3) 1)) :=
  ContMDiff.codRestrict_sphere (n := 2) (contMDiff_sphereGraphMap_domain (v := v) R) _

private theorem contMDiffAt_sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : E2} (hy : y ∈ graphDomain) :
    ContMDiffAt 𝓘(ℝ, E2) (𝓡 2) ∞ (sphereGraphParametrization hv R) y := by
  have hcod := contMDiff_sphereGraphPoint_domain hv R
  have heq : (fun z : graphDomain => sphereGraphParametrization hv R (z : E2)) =
      fun z : graphDomain =>
        (⟨sphereGraphMap R (z : E2), sphereGraphMap_mem_sphere hv R
          (mem_ball_zero_iff.mp (mem_graphDomain_iff.mp z.2))⟩ : sphere (0 : E3) 1) := by
    funext z
    rw [sphereGraphParametrization, dite_eq_left (mem_graphDomain_iff.mp z.2)]
  have hsub : ContMDiffAt 𝓘(ℝ, E2) (𝓡 2) ∞
      (fun z : graphDomain => sphereGraphParametrization hv R (z : E2)) ⟨y, hy⟩ := by
    rw [heq]
    exact hcod ⟨y, hy⟩
  exact (contMDiffAt_subtype_iff (I := 𝓘(ℝ, E2)) (I' := 𝓡 2) (U := graphDomain)
    (f := sphereGraphParametrization hv R) (x := ⟨y, hy⟩)).mp hsub

theorem contMDiffOn_sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    ContMDiffOn 𝓘(ℝ, E2) (𝓡 2) 1 (sphereGraphParametrization hv R)
      (ball (0 : E2) 1) :=
  fun y hy => ((contMDiffAt_sphereGraphParametrization hv R hy).contMDiffWithinAt).of_le (by simp)

theorem sphereGraphParametrization_injOn (hv : ‖v‖ = 1) (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    Set.InjOn (sphereGraphParametrization hv R) (ball (0 : E2) 1) := by
  intro y hy y' hy' h
  have hcoe := congrArg (fun w : sphere (0 : E3) 1 => (w : E3)) h
  simp only [coe_sphereGraphParametrization hv R hy,
    coe_sphereGraphParametrization hv R hy'] at hcoe
  have hsq : Real.sqrt (1 - ‖y‖ ^ 2) = Real.sqrt (1 - ‖y'‖ ^ 2) := by
    have := congrArg (fun w : E3 => ⟪w, v⟫) hcoe
    simpa only [sphereGraphMap_inner_base hv R y, sphereGraphMap_inner_base hv R y'] using this
  have hnorm : ‖y‖ = ‖y'‖ := by
    have hle : ‖y‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.mp hy)
    have hle' : ‖y'‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.mp hy')
    have h1 : 1 - ‖y‖ ^ 2 = 1 - ‖y'‖ ^ 2 := by
      refine (Real.sqrt_inj ?_ ?_).mp hsq <;> nlinarith [norm_nonneg y, norm_nonneg y', hle, hle']
    have h2 : ‖y‖ ^ 2 = ‖y'‖ ^ 2 := by linarith
    nlinarith [norm_nonneg y, norm_nonneg y']
  have hR : (R y : E3) = (R y' : E3) := by
    have h4 : (R y : E3) + Real.sqrt (1 - ‖y‖ ^ 2) • v =
        (R y' : E3) + Real.sqrt (1 - ‖y'‖ ^ 2) • v := hcoe
    rw [hsq] at h4
    exact add_right_cancel h4
  have hRy : R y = R y' := Subtype.ext hR
  exact R.injective hRy

theorem dIncl_mfderiv_sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : E2} (hy : ‖y‖ < 1) (z : E2) :
    dIncl (n := 2) (sphereGraphParametrization hv R y)
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) (sphereGraphParametrization hv R) y z) =
      fderiv ℝ (sphereGraphMap (v := v) R) y z := by
  have hyU : y ∈ graphDomain := mem_graphDomain_iff.mpr (mem_ball_zero_iff.mpr hy)
  have hdiffΨ : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) (sphereGraphParametrization hv R) y :=
    (contMDiffAt_sphereGraphParametrization hv R hyU).mdifferentiableAt
      (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hdiffι : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) ((↑) : sphere (0 : E3) 1 → E3)
      (sphereGraphParametrization hv R y) :=
    (contMDiff_coe_sphere (n := 2)).contMDiffAt.mdifferentiableAt
      (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, E2)) (I' := 𝓡 2) (I'' := 𝓘(ℝ, E3))
    (f := sphereGraphParametrization hv R) (g := ((↑) : sphere (0 : E3) 1 → E3))
    y hdiffι hdiffΨ z
  have hcoe : ((↑) : sphere (0 : E3) 1 → E3) ∘ sphereGraphParametrization hv R
      =ᶠ[𝓝 y] sphereGraphMap (v := v) R := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with w hw
    exact coe_sphereGraphParametrization hv R hw
  rw [mfderiv_eq_fderiv, hcoe.fderiv_eq] at hcomp
  have hkey : dIncl (n := 2) (sphereGraphParametrization hv R y)
      (mfderiv 𝓘(ℝ, E2) (𝓡 2) (sphereGraphParametrization hv R) y z) =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : sphere (0 : E3) 1 → E3)
        (sphereGraphParametrization hv R y)
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) (sphereGraphParametrization hv R) y z) := by
    with_unfolding_all rfl
  exact hkey.trans hcomp.symm

private noncomputable def graphBasisIndex : Fin (Module.finrank ℝ E2) ≃ Fin 2 :=
  finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))

theorem chartModelBasisTwo_apply_index (i : Fin 2) :
    chartModelBasisTwo i =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E2) (graphBasisIndex.symm i) := by
  rw [chartModelBasisTwo, graphBasisIndex, Basis.reindex_apply]

theorem paramGramMatrix_roundMetric_sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : E2} (hy : ‖y‖ < 1) :
    paramGramMatrix (I := 𝓡 2) (roundMetric (E := E3) (n := 2))
        (sphereGraphParametrization hv R) y =
      Matrix.reindex graphBasisIndex.symm graphBasisIndex.symm
        (sphereGraphGram + (1 - ‖y‖ ^ 2)⁻¹ • Matrix.vecMulVec
          (fun i => ⟪y, (chartModelBasisTwo i : E2)⟫)
          (fun i => ⟪y, (chartModelBasisTwo i : E2)⟫)) := by
  ext i j
  rw [paramGramMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, roundMetric_inner,
    dIncl_mfderiv_sphereGraphParametrization hv R hy,
    dIncl_mfderiv_sphereGraphParametrization hv R hy]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, sphereGraphGram,
    Matrix.of_apply, chartModelBasisTwo_apply_index, Equiv.apply_symm_apply]
  rw [inner_fderiv_sphereGraphMap hv R hy, div_eq_mul_inv]
  ring

theorem paramDensity_roundMetric_sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : E2} (hy : ‖y‖ < 1) :
    paramDensity (I := 𝓡 2) (roundMetric (E := E3) (n := 2))
        (sphereGraphParametrization hv R) y =
      Real.sqrt sphereGraphGram.det * Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹) := by
  have hw : (fun i : Fin 2 => ⟪y, (chartModelBasisTwo i : E2)⟫) =
      sphereGraphGramᵀ *ᵥ (chartModelBasisTwo.repr y) := by
    funext i
    rw [inner_y_chartBasis]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.transpose_apply]
  have hc : (chartModelBasisTwo.repr y) ⬝ᵥ (sphereGraphGram *ᵥ chartModelBasisTwo.repr y) =
      ‖y‖ ^ 2 := by
    rw [norm_sq_eq_chart y]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have hk : 1 + (1 - ‖y‖ ^ 2)⁻¹ * ‖y‖ ^ 2 = (1 - ‖y‖ ^ 2)⁻¹ := by
    have hne : 1 - ‖y‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg y]
    field_simp
    ring
  rw [paramDensity, paramGramMatrix_roundMetric_sphereGraphParametrization hv R hy,
    Matrix.det_reindex_self, hw, det_add_smul_vecMulVec_transpose_mulVec, hc, hk]
  exact Real.sqrt_mul' _ (inv_nonneg.mpr (by nlinarith [norm_nonneg y]))

private theorem sphereGraphGram_eq_reindex_chartModelBasis :
    sphereGraphGram = Matrix.reindex graphBasisIndex graphBasisIndex
      (Matrix.of fun i j =>
        ⟪(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E2 i : E2),
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E2 j : E2)⟫) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, sphereGraphGram, Matrix.of_apply,
    Matrix.of_apply, chartModelBasisTwo_apply_index, chartModelBasisTwo_apply_index]

private theorem volume_eq_smul_modelHaar :
    (volume : Measure E2) =
      ENNReal.ofReal (Real.sqrt sphereGraphGram.det) • modelHaar (E := E2) := by
  have hdet : (Matrix.det (Matrix.of fun i j =>
      ⟪(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E2 i : E2),
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E2 j : E2)⟫)) =
      sphereGraphGram.det := by
    rw [sphereGraphGram_eq_reindex_chartModelBasis, Matrix.det_reindex_self]
  have h := DifferentialGeometry.Integral.Measure.addHaar_withDensity_sqrt_det_gramMatrix_eq_volume
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E2)
  rw [← h, modelHaar, withDensity_const, hdet]

theorem riemannianVolumeMeasure_roundMetric_sphereGraphParametrization_image_eq (hv : ‖v‖ = 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    riemannianVolumeMeasure (I := 𝓡 2) (M := sphere (0 : E3) 1)
        (roundMetric (E := E3) (n := 2)) (sphereGraphParametrization hv R '' ball (0 : E2) 1) =
      ∫⁻ y in ball (0 : E2) 1, ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))
        ∂(volume : Measure E2) := by
  rw [DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_image_eq
    (I := 𝓡 2) (M := sphere (0 : E3) 1)
    (roundMetric (E := E3) (n := 2)) isOpen_ball measurableSet_ball (Subset.rfl)
    (contMDiffOn_sphereGraphParametrization hv R) (sphereGraphParametrization_injOn hv R)]
  calc ∫⁻ y in ball (0 : E2) 1,
        ENNReal.ofReal (paramDensity (I := 𝓡 2) (roundMetric (E := E3) (n := 2))
          (sphereGraphParametrization hv R) y) ∂modelHaar (E := E2)
      = ∫⁻ y in ball (0 : E2) 1, ENNReal.ofReal (Real.sqrt sphereGraphGram.det) *
          ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹)) ∂modelHaar (E := E2) := by
        refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
        rw [paramDensity_roundMetric_sphereGraphParametrization hv R (mem_ball_zero_iff.mp hy),
          ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ = ENNReal.ofReal (Real.sqrt sphereGraphGram.det) *
          ∫⁻ y in ball (0 : E2) 1, ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))
            ∂modelHaar (E := E2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ∫⁻ y in ball (0 : E2) 1, ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))
          ∂(volume : Measure E2) := by
        rw [volume_eq_smul_modelHaar, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

private theorem integral_Ioi_tangentDensity :
    ∫ y in Ioi (0 : ℝ), y * Real.sqrt ((1 - y ^ 2)⁻¹) = 1 := by
  have hderiv : ∀ x ∈ Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      HasDerivAt Real.sin (Real.cos x) x := fun x _ => Real.hasDerivAt_sin x
  have hcos : ∀ x ∈ Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      0 ≤ Real.cos x := by
    intro x hx
    rw [min_eq_left (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      max_eq_right (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hx
    exact (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩).le
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := Real.pi / 2) (f := Real.sin) (f' := Real.cos)
    (g := fun u : ℝ => u * Real.sqrt ((1 - u ^ 2)⁻¹))
    Real.continuous_sin.continuousOn hderiv hcos
  have hleft : ∫ x in (0 : ℝ)..Real.pi / 2,
        ((fun u : ℝ => u * Real.sqrt ((1 - u ^ 2)⁻¹)) ∘ Real.sin) x * Real.cos x =
      ∫ x in (0 : ℝ)..Real.pi / 2, Real.sin x := by
    refine intervalIntegral.integral_congr_ae ?_
    have hnull : ∀ᵐ x : ℝ, x ≠ Real.pi / 2 := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hnull] with x hxne hxI
    simp only [Function.comp_apply]
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hxI
    have hx0 : 0 < x := hxI.1
    have hxlt : x < Real.pi / 2 := lt_of_le_of_ne hxI.2 hxne
    have hpos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx0, Real.pi_pos], hxlt⟩
    have hsq : 1 - Real.sin x ^ 2 = Real.cos x ^ 2 := by
      have := Real.sin_sq_add_cos_sq x
      linarith
    rw [hsq, Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_pos hpos]
    field_simp
  rw [hleft, integral_sin, Real.cos_zero, Real.cos_pi_div_two, sub_zero,
    Real.sin_zero, Real.sin_pi_div_two] at hsub
  have hIoi : ∫ y in Ioi (0 : ℝ), y * Real.sqrt ((1 - y ^ 2)⁻¹) =
      ∫ y in (0 : ℝ)..1, y * Real.sqrt ((1 - y ^ 2)⁻¹) := by
    rw [intervalIntegral.integral_of_le (f := fun y : ℝ => y * Real.sqrt ((1 - y ^ 2)⁻¹))
        (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hy]
      by_cases hy1 : y ∈ Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hy1]
      · rw [Set.indicator_of_notMem hy1]
        have hge : 1 ≤ y := le_of_not_gt fun hlt => hy1 ⟨hy, hlt.le⟩
        have hneg : 1 - y ^ 2 ≤ 0 := by nlinarith
        rw [Real.sqrt_eq_zero_of_nonpos (inv_nonpos.mpr hneg), mul_zero]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem]
      intro hmem
      exact hy (Ioc_subset_Ioi_self hmem)
  rw [hIoi, ← hsub]

private noncomputable def tangentProfile : ℝ → ℝ :=
  fun r => if r < 1 then Real.sqrt ((1 - r ^ 2)⁻¹) else 0

private theorem tangentProfile_apply_of_lt {r : ℝ} (hr : r < 1) :
    tangentProfile r = Real.sqrt ((1 - r ^ 2)⁻¹) := ite_eq_left hr

private theorem tangentProfile_apply_of_ge {r : ℝ} (hr : 1 ≤ r) : tangentProfile r = 0 :=
  ite_eq_right (not_lt.mpr hr)

private theorem tangentProfile_mul_eq (r : ℝ) :
    r * tangentProfile r = r * Real.sqrt ((1 - r ^ 2)⁻¹) := by
  by_cases h : r < 1
  · rw [tangentProfile_apply_of_lt h]
  · rw [tangentProfile_apply_of_ge (le_of_not_gt h)]
    rcases eq_or_lt_of_le (le_of_not_gt h) with h1 | h1
    · rw [← h1]
      simp
    · have hneg : (1 - r ^ 2)⁻¹ ≤ 0 := inv_nonpos.mpr (by nlinarith)
      rw [Real.sqrt_eq_zero_of_nonpos hneg, mul_zero]

private theorem tangentProfile_nonneg (r : ℝ) : 0 ≤ tangentProfile r := by
  by_cases h : r < 1
  · rw [tangentProfile_apply_of_lt h]
    exact Real.sqrt_nonneg _
  · rw [tangentProfile_apply_of_ge (le_of_not_gt h)]

private theorem tangentProfile_measurable : Measurable tangentProfile := by
  refine Measurable.ite measurableSet_Iio ?_ measurable_const
  fun_prop

private theorem integral_tangentProfile :
    ∫ y in Ioi (0 : ℝ), y * tangentProfile y = 1 := by
  rw [funext tangentProfile_mul_eq]
  exact integral_Ioi_tangentDensity

private theorem volumeReal_ball_one :
    (volume : Measure E2).real (ball (0 : E2) 1) = Real.pi := by
  have hG : Real.Gamma (2 : ℝ) = 1 := by
    have h2 : (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 := by norm_num
    rw [h2, Real.Gamma_nat_eq_factorial]
    norm_num
  have harg : (↑(2 : ℕ) : ℝ) / 2 + 1 = 2 := by norm_num
  rw [Measure.real_def, InnerProductSpace.volume_ball (0 : E2) (1 : ℝ),
    finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul,
    Real.sq_sqrt Real.pi_pos.le, harg, hG, div_one,
    ENNReal.toReal_ofReal Real.pi_pos.le]

private theorem integral_tangentProfile_norm :
    ∫ y : E2, tangentProfile ‖y‖ ∂(volume : Measure E2) = 2 * Real.pi := by
  have h := MeasureTheory.integral_fun_norm_addHaar (volume : Measure E2) tangentProfile
  rw [h, volumeReal_ball_one]
  have hfin : Module.finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  rw [hfin]
  have hprof : (∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • tangentProfile y) = 1 := by
    have hfun : (fun y : ℝ => y ^ (2 - 1) • tangentProfile y) =
        fun y : ℝ => y * tangentProfile y := by
      funext y
      have h21 : (2 : ℕ) - 1 = 1 := rfl
      rw [h21, pow_one, smul_eq_mul]
    rw [hfun]
    exact integral_tangentProfile
  rw [hprof]
  norm_num

theorem lintegral_sphereGraphDensity_eq :
    ∫⁻ y in ball (0 : E2) 1, ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))
        ∂(volume : Measure E2) = ENNReal.ofReal (2 * Real.pi) := by
  have hpoint : ∀ y : E2, (ball (0 : E2) 1).indicator
      (fun y : E2 => ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))) y =
      ENNReal.ofReal (tangentProfile ‖y‖) := by
    intro y
    by_cases hy : y ∈ ball (0 : E2) 1
    · rw [Set.indicator_of_mem hy,
        tangentProfile_apply_of_lt (mem_ball_zero_iff.mp hy)]
    · have hge : 1 ≤ ‖y‖ := by
        rw [mem_ball_zero_iff, not_lt] at hy
        exact hy
      rw [Set.indicator_of_notMem hy, tangentProfile_apply_of_ge hge, ENNReal.ofReal_zero]
  have hind : (fun y : E2 => (ball (0 : E2) 1).indicator
        (fun y : E2 => ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))) y) =
      fun y : E2 => ENNReal.ofReal (tangentProfile ‖y‖) := funext hpoint
  rw [← lintegral_indicator measurableSet_ball, hind]
  have hnonneg : 0 ≤ᵐ[volume] fun y : E2 => tangentProfile ‖y‖ :=
    Filter.Eventually.of_forall fun y => tangentProfile_nonneg ‖y‖
  have hmeas : AEStronglyMeasurable (fun y : E2 => tangentProfile ‖y‖) volume :=
    (tangentProfile_measurable.comp measurable_norm).aestronglyMeasurable
  have h3 := MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnonneg hmeas
  rw [integral_tangentProfile_norm] at h3
  have hne : (∫⁻ y : E2, ENNReal.ofReal (tangentProfile ‖y‖) ∂(volume : Measure E2)) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at h3
    have hpos : 0 < 2 * Real.pi := by positivity
    linarith
  rw [← ENNReal.ofReal_toReal hne, h3]

private theorem sphereGraphParametrization_mem_image (hv : ‖v‖ = 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {x : sphere (0 : E3) 1} (hx : 0 < ⟪(x : E3), v⟫) :
    x ∈ sphereGraphParametrization hv R '' ball (0 : E2) 1 := by
  have hxnorm : ‖(x : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  set p : E3 := (x : E3) - ⟪(x : E3), v⟫ • v with hp
  have hpv : ⟪p, v⟫ = 0 := by
    rw [hp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_mul_norm, hv, mul_one]
    ring
  have hpmem : p ∈ (ℝ ∙ v)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hpv
  set y : E2 := R.symm ⟨p, hpmem⟩ with hy
  have hRy : (R y : E3) = p := by
    have h1 : R y = (⟨p, hpmem⟩ : (ℝ ∙ v)ᗮ) := R.apply_symm_apply ⟨p, hpmem⟩
    exact congrArg Subtype.val h1
  have hynorm : ‖y‖ = ‖p‖ := by
    rw [← R.norm_map y]
    exact congrArg (fun z : E3 => ‖z‖) hRy
  have hdecomp : (x : E3) = p + ⟪(x : E3), v⟫ • v := by
    rw [hp]
    abel
  have hinner : ⟪p, ⟪(x : E3), v⟫ • v⟫ = 0 := by
    rw [real_inner_smul_right, hpv, mul_zero]
  have hsq : 1 = ‖y‖ ^ 2 + ⟪(x : E3), v⟫ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      p (⟪(x : E3), v⟫ • v) hinner
    rw [← hdecomp] at h
    rw [← hynorm] at h
    rw [norm_smul, Real.norm_eq_abs, hv, mul_one, abs_of_pos hx] at h
    nlinarith [h, hxnorm]
  have hlt : ‖y‖ < 1 := by
    have hpos : 0 < ⟪(x : E3), v⟫ ^ 2 := pow_pos hx 2
    nlinarith [norm_nonneg y]
  have hsqrt : Real.sqrt (1 - ‖y‖ ^ 2) = ⟪(x : E3), v⟫ := by
    have h1 : 1 - ‖y‖ ^ 2 = ⟪(x : E3), v⟫ ^ 2 := by linarith [hsq]
    rw [h1, Real.sqrt_sq hx.le]
  refine ⟨y, mem_ball_zero_iff.mpr hlt, ?_⟩
  refine Subtype.ext ?_
  rw [coe_sphereGraphParametrization hv R (mem_ball_zero_iff.mpr hlt), sphereGraphMap, hRy, hsqrt]
  exact hdecomp.symm

private theorem sphereGraphParametrization_image_subset (hv : ‖v‖ = 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    sphereGraphParametrization hv R '' ball (0 : E2) 1 ⊆
      {x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), v⟫} := by
  rintro x ⟨y, hy, rfl⟩
  change 0 < ⟪(sphereGraphParametrization hv R y : E3), v⟫
  rw [coe_sphereGraphParametrization hv R hy, sphereGraphMap_inner_base hv R y]
  exact Real.sqrt_pos.mpr (by
    have := mem_ball_zero_iff.mp hy
    nlinarith [norm_nonneg y])

private theorem sphereGraphParametrization_image_eq (hv : ‖v‖ = 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    sphereGraphParametrization hv R '' ball (0 : E2) 1 =
      {x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), v⟫} :=
  Set.Subset.antisymm (sphereGraphParametrization_image_subset hv R)
    fun _ hx => sphereGraphParametrization_mem_image hv R hx

private theorem measurableSet_sphereGraphParametrization_image (hv : ‖v‖ = 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    MeasurableSet (sphereGraphParametrization hv R '' ball (0 : E2) 1) := by
  rw [sphereGraphParametrization_image_eq hv R]
  have hcont : Continuous (fun x : sphere (0 : E3) 1 => ⟪(x : E3), v⟫) :=
    continuous_subtype_val.inner continuous_const
  exact (isOpen_lt continuous_const hcont).measurableSet

theorem riemannianVolumeMeasure_roundMetric_sphereGraphParametrization_image_eq_two_pi
    (hv : ‖v‖ = 1) (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    riemannianVolumeMeasure (I := 𝓡 2) (M := sphere (0 : E3) 1)
        (roundMetric (E := E3) (n := 2)) (sphereGraphParametrization hv R '' ball (0 : E2) 1) =
      ENNReal.ofReal (2 * Real.pi) := by
  rw [riemannianVolumeMeasure_roundMetric_sphereGraphParametrization_image_eq hv R,
    lintegral_sphereGraphDensity_eq]

theorem riemannianVolumeMeasure_roundMetric_sphereGraphParametrization_image_neg_eq_two_pi
    (hv' : ‖(-v : E3)‖ = 1) (R' : E2 ≃ₗᵢ[ℝ] (ℝ ∙ ((-v : E3)))ᗮ) :
    riemannianVolumeMeasure (I := 𝓡 2) (M := sphere (0 : E3) 1) (roundMetric (E := E3) (n := 2))
        (sphereGraphParametrization (v := -v) hv' R' '' ball (0 : E2) 1) =
      ENNReal.ofReal (2 * Real.pi) := by
  rw [riemannianVolumeMeasure_roundMetric_sphereGraphParametrization_image_eq (v := -v) hv' R',
    lintegral_sphereGraphDensity_eq]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Sphere/Round/Area.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Sphere/Round/TotalArea.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Manifold Metric Set Module MeasureTheory
open DifferentialGeometry.Integral.Measure (paramDensity paramGramMatrix paramGramMatrix_apply
  modelHaar riemannianVolumeMeasure)
open scoped Manifold ContDiff RealInnerProductSpace ENNReal Topology Matrix

namespace DifferentialGeometry.Geometry

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

private instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
private instance : Fact (Module.finrank ℝ E2 = 1 + 1) := ⟨by simp⟩

private local instance : MeasurableSpace E2 := borel E2
private local instance : BorelSpace E2 := ⟨rfl⟩
private local instance : MeasurableSpace (sphere (0 : E3) 1) := borel _
private local instance : BorelSpace (sphere (0 : E3) 1) := ⟨rfl⟩

local notation "sphereVolume" =>
  riemannianVolumeMeasure (I := 𝓡 2) (M := sphere (0 : E3) 1)
    (roundMetric (E := E3) (n := 2))

private theorem coe_ne_zero_of_isometryEquiv {base : sphere (0 : E3) 1}
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E3))ᗮ) {y : E2} (hy : y ≠ 0) : (R y : E3) ≠ 0 := by
  intro h
  have hzero : R y = 0 := Subtype.ext h
  exact hy (R.injective (by simpa using hzero))

private def equatorialDirection (base : sphere (0 : E3) 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E3))ᗮ) : E2 → sphere (0 : E3) 1 :=
  fun y => DifferentialGeometry.Topology.Manifold.sphereDirection base (R y : E3)

private theorem contMDiffOn_equatorialDirection (base : sphere (0 : E3) 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E3))ᗮ) :
    ContMDiffOn 𝓘(ℝ, E2) (𝓡 2) ∞ (equatorialDirection base R) ({0}ᶜ : Set E2) := by
  have hR : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (fun y : E2 => (R y : E3)) ({0}ᶜ : Set E2) :=
    ((Submodule.subtypeL (ℝ ∙ (base : E3))ᗮ).contDiff.comp R.contDiff).contDiffOn.contMDiffOn
  have hsd := DifferentialGeometry.Topology.Manifold.contMDiffOn_sphereDirection
    (E := E3) (n := 2) base
  have hmaps : ({0}ᶜ : Set E2) ⊆ (fun y : E2 => (R y : E3)) ⁻¹' ({0}ᶜ : Set E3) :=
    fun y hy => coe_ne_zero_of_isometryEquiv R (Set.mem_compl_singleton_iff.mp hy)
  exact (hsd.comp hR hmaps).congr (fun y _ => rfl)

private theorem equatorialDirection_smul (base : sphere (0 : E3) 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E3))ᗮ) {y : E2} (hy : y ≠ 0) {s : ℝ} (hs : 0 < s) :
    equatorialDirection base R (s • y) = equatorialDirection base R y := by
  have hRy : (R y : E3) ≠ 0 := coe_ne_zero_of_isometryEquiv R hy
  have h1 : (R (s • y) : E3) =
      (s * ‖(R y : E3)‖) •
        ((DifferentialGeometry.Topology.Manifold.sphereDirection base (R y : E3) : E3)) := by
    rw [map_smul, Submodule.coe_smul]
    conv_lhs => rw [← DifferentialGeometry.Topology.Manifold.norm_smul_sphereDirection base hRy]
    rw [smul_smul]
  simp only [equatorialDirection]
  rw [h1]
  exact DifferentialGeometry.Topology.Manifold.sphereDirection_pos_smul base
    (DifferentialGeometry.Topology.Manifold.sphereDirection base (R y : E3))
    (mul_pos hs (norm_pos_iff.mpr hRy))

private theorem mfderiv_equatorialDirection_self (base : sphere (0 : E3) 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E3))ᗮ) {y : E2} (hy : y ≠ 0) :
    mfderiv 𝓘(ℝ, E2) (𝓡 2) (equatorialDirection base R) y y = 0 := by
  have hyc : y ∈ ({0}ᶜ : Set E2) := Set.mem_compl_singleton_iff.mpr hy
  have hMd : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) (equatorialDirection base R) y :=
    ((contMDiffOn_equatorialDirection base R).contMDiffAt
      (isOpen_compl_singleton.mem_nhds hyc)).mdifferentiableAt (by decide)
  let c : ℝ → E2 := fun s => s • y
  have hc1 : c 1 = y := by simp [c]
  have hderiv : HasDerivAt c y 1 := by
    simpa [c] using (hasDerivAt_id (1 : ℝ)).smul_const y
  have hcMd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) c 1 :=
    mdifferentiableAt_iff_differentiableAt.mpr hderiv.differentiableAt
  have hMd' : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) (equatorialDirection base R) (c 1) := by
    simpa [hc1] using hMd
  have hev : ((equatorialDirection base R) ∘ c) =ᶠ[𝓝 (1 : ℝ)]
      (fun _ => equatorialDirection base R y) := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)] with s hs
    exact equatorialDirection_smul base R hy hs
  have hzero : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((equatorialDirection base R) ∘ c) 1 = 0 := by
    rw [hev.mfderiv_eq]
    exact (mfderiv_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2)
      (x := (1 : ℝ)) (c := equatorialDirection base R y))
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E2)) (I'' := 𝓡 2)
    (f := c) (g := equatorialDirection base R) 1 hMd' hcMd (1 : ℝ)
  have hcderiv : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) c 1) (1 : ℝ) = y := by
    have hd : deriv c 1 = y := by simpa using hderiv.deriv
    have hfd : (fderiv ℝ c 1) (1 : ℝ) = deriv c 1 := rfl
    have hmd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) c 1 = fderiv ℝ c 1 := mfderiv_eq_fderiv
    rw [hmd]
    exact hfd.trans hd
  have hL : (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((equatorialDirection base R) ∘ c) 1) (1 : ℝ) = 0 := by
    rw [hzero]; rfl
  rw [hL, hcderiv, hc1] at hcomp
  exact hcomp.symm

private theorem paramDensity_equatorialDirection_eq_zero (base : sphere (0 : E3) 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E3))ᗮ) {y : E2} (hy : y ≠ 0) :
    paramDensity (I := 𝓡 2) (roundMetric (E := E3) (n := 2))
      (equatorialDirection base R) y = 0 := by
  let B := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E2
  let t : Fin (Module.finrank ℝ E2) → ℝ := B.repr y
  let A : Fin (Module.finrank ℝ E2) → E3 := fun i =>
    dIncl (n := 2) (equatorialDirection base R y)
      (mfderiv 𝓘(ℝ, E2) (𝓡 2) (equatorialDirection base R) y (B i))
  have ht_ne : t ≠ 0 := by
    intro h
    have hy0 : y = 0 := by
      conv_lhs => rw [← B.sum_repr y]
      simp [t, h]
    exact hy hy0
  have hsum : ∑ i, t i • mfderiv 𝓘(ℝ, E2) (𝓡 2) (equatorialDirection base R) y (B i) =
      mfderiv 𝓘(ℝ, E2) (𝓡 2) (equatorialDirection base R) y y := by
    have h1 : ∑ i, t i • mfderiv 𝓘(ℝ, E2) (𝓡 2) (equatorialDirection base R) y (B i) =
        ∑ i, mfderiv 𝓘(ℝ, E2) (𝓡 2) (equatorialDirection base R) y (t i • B i) :=
      Finset.sum_congr rfl (fun i _ =>
        (map_smul (mfderiv 𝓘(ℝ, E2) (𝓡 2) (equatorialDirection base R) y) (t i) (B i)).symm)
    have h2 : ∑ i, mfderiv 𝓘(ℝ, E2) (𝓡 2) (equatorialDirection base R) y (t i • B i) =
        mfderiv 𝓘(ℝ, E2) (𝓡 2) (equatorialDirection base R) y (∑ i, t i • B i) :=
      (map_sum (mfderiv 𝓘(ℝ, E2) (𝓡 2) (equatorialDirection base R) y)
        (fun i => t i • B i) Finset.univ).symm
    rw [h1, h2]
    congr 1
    exact B.sum_repr y
  have hmul : (paramGramMatrix (I := 𝓡 2) (roundMetric (E := E3) (n := 2))
      (equatorialDirection base R) y).mulVec t = 0 := by
    funext j
    rw [Matrix.mulVec_apply, dotProduct]
    calc ∑ i, paramGramMatrix (I := 𝓡 2) (roundMetric (E := E3) (n := 2))
            (equatorialDirection base R) y j i * t i
        = ∑ i, ⟪A j, A i⟫ * t i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [paramGramMatrix_apply, roundMetric_inner]
      _ = ∑ i, ⟪A j, t i • A i⟫ := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [real_inner_smul_right]
          ring
      _ = ⟪A j, ∑ i, t i • A i⟫ := (inner_sum _ _ _).symm
      _ = ⟪A j, dIncl (n := 2) (equatorialDirection base R y)
            (∑ i, t i • mfderiv 𝓘(ℝ, E2) (𝓡 2) (equatorialDirection base R) y (B i))⟫ := by
          congr 1
          exact (Finset.sum_congr rfl (fun i _ =>
            (map_smul (dIncl (n := 2) (equatorialDirection base R y)) (t i)
              (mfderiv 𝓘(ℝ, E2) (𝓡 2) (equatorialDirection base R) y (B i))).symm)).trans
            (map_sum (dIncl (n := 2) (equatorialDirection base R y))
              (fun i => t i • mfderiv 𝓘(ℝ, E2) (𝓡 2) (equatorialDirection base R) y (B i))
              Finset.univ).symm
      _ = ⟪A j, dIncl (n := 2) (equatorialDirection base R y)
            (mfderiv 𝓘(ℝ, E2) (𝓡 2) (equatorialDirection base R) y y)⟫ :=
          congrArg (fun z => ⟪A j, dIncl (n := 2) (equatorialDirection base R y) z⟫) hsum
      _ = ⟪A j, (0 : E3)⟫ := by
          rw [mfderiv_equatorialDirection_self base R hy, map_zero]
      _ = 0 := inner_zero_right _
  have hdet : (paramGramMatrix (I := 𝓡 2) (roundMetric (E := E3) (n := 2))
      (equatorialDirection base R) y).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨t, ht_ne, hmul⟩
  rw [paramDensity, hdet, Real.sqrt_zero]

private theorem equatorialDirection_image_eq (base : sphere (0 : E3) 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E3))ᗮ) :
    equatorialDirection base R '' sphere (0 : E2) 1 =
      {x : sphere (0 : E3) 1 | ⟪(x : E3), (base : E3)⟫ = 0} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hn : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    have hyne : y ≠ 0 := by intro h; rw [h, norm_zero] at hn; norm_num at hn
    have hRy : (R y : E3) ≠ 0 := coe_ne_zero_of_isometryEquiv R hyne
    change ⟪(DifferentialGeometry.Topology.Manifold.sphereDirection base (R y : E3) : E3),
      (base : E3)⟫ = 0
    rw [DifferentialGeometry.Topology.Manifold.coe_sphereDirection base hRy,
      real_inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R y).property, mul_zero]
  · intro hx
    have hp : (x : E3) ∈ (ℝ ∙ (base : E3))ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hx
    have hx1 : ‖(x : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    refine ⟨R.symm ⟨(x : E3), hp⟩, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      have hnorm : ‖R.symm ⟨(x : E3), hp⟩‖ = ‖(x : E3)‖ := by
        simp [(R.symm).norm_map ⟨(x : E3), hp⟩]
      rw [hnorm, hx1]
    · apply Subtype.ext
      have hRy : (R (R.symm ⟨(x : E3), hp⟩) : E3) = (x : E3) :=
        congrArg Subtype.val (R.apply_symm_apply ⟨(x : E3), hp⟩)
      have hne : (R (R.symm ⟨(x : E3), hp⟩) : E3) ≠ 0 := by
        rw [hRy]; intro h; rw [h, norm_zero] at hx1; norm_num at hx1
      simp only [equatorialDirection]
      rw [DifferentialGeometry.Topology.Manifold.coe_sphereDirection base hne, hRy, hx1,
        inv_one, one_smul]

theorem riemannianVolumeMeasure_roundMetric_equator_eq_zero (base : sphere (0 : E3) 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E3))ᗮ) :
    riemannianVolumeMeasure (I := 𝓡 2) (M := sphere (0 : E3) 1) (roundMetric (E := E3) (n := 2))
      {x : sphere (0 : E3) 1 | ⟪(x : E3), (base : E3)⟫ = 0} = 0 := by
  have himg := equatorialDirection_image_eq base R
  have hmeas : MeasurableSet (equatorialDirection base R '' sphere (0 : E2) 1) := by
    rw [himg]
    exact (isClosed_eq (continuous_subtype_val.inner continuous_const)
      continuous_const).measurableSet
  have hsub : {x : sphere (0 : E3) 1 | ⟪(x : E3), (base : E3)⟫ = 0} ⊆
      equatorialDirection base R '' sphere (0 : E2) 1 := by
    rw [himg]
  have hKU : sphere (0 : E2) 1 ⊆ ({0}ᶜ : Set E2) := by
    intro y hy h
    have hn : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    rw [h, norm_zero] at hn
    norm_num at hn
  have hf : ContMDiffOn 𝓘(ℝ, E2) (𝓡 2) 1 (equatorialDirection base R)
      ({0}ᶜ : Set E2) :=
    (contMDiffOn_equatorialDirection base R).of_le (by simp)
  have hbound : riemannianVolumeMeasure (I := 𝓡 2) (M := sphere (0 : E3) 1)
        (roundMetric (E := E3) (n := 2))
        {x : sphere (0 : E3) 1 | ⟪(x : E3), (base : E3)⟫ = 0} ≤
      ∫⁻ y in sphere (0 : E2) 1,
        ENNReal.ofReal (paramDensity (I := 𝓡 2) (roundMetric (E := E3) (n := 2))
          (equatorialDirection base R) y) ∂modelHaar (E := E2) :=
    le_trans (measure_mono hsub)
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_image_le (I := 𝓡 2)
        (M := sphere (0 : E3) 1) (roundMetric (E := E3) (n := 2))
        (f := equatorialDirection base R) (U := {0}ᶜ) (K := sphere (0 : E2) 1)
        isOpen_compl_singleton isClosed_sphere.measurableSet hKU hf hmeas)
  have hzero : ∫⁻ y in sphere (0 : E2) 1,
        ENNReal.ofReal (paramDensity (I := 𝓡 2) (roundMetric (E := E3) (n := 2))
          (equatorialDirection base R) y) ∂modelHaar (E := E2) = 0 := by
    have hpt : ∀ y ∈ sphere (0 : E2) 1,
        ENNReal.ofReal (paramDensity (I := 𝓡 2) (roundMetric (E := E3) (n := 2))
          (equatorialDirection base R) y) = (0 : ℝ≥0∞) := by
      intro y hy
      have hn : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
      have hyne : y ≠ 0 := by intro h; rw [h, norm_zero] at hn; norm_num at hn
      rw [paramDensity_equatorialDirection_eq_zero base R hyne, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun isClosed_sphere.measurableSet hpt]
    simp
  exact le_antisymm (hbound.trans_eq hzero) zero_le

theorem sphereGraphParametrization_image_eq_openHemisphere {v : E3} (hv : ‖v‖ = 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    sphereGraphParametrization hv R '' ball (0 : E2) 1 =
      {x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), v⟫} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨y, hy, rfl⟩
    change 0 < ⟪(sphereGraphParametrization hv R y : E3), v⟫
    rw [coe_sphereGraphParametrization hv R hy, sphereGraphMap_inner_base hv R y]
    exact Real.sqrt_pos.mpr (by
      have := mem_ball_zero_iff.mp hy
      nlinarith [norm_nonneg y])
  · intro x hx
    have hxnorm : ‖(x : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    set p : E3 := (x : E3) - ⟪(x : E3), v⟫ • v with hp
    have hpv : ⟪p, v⟫ = 0 := by
      rw [hp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_mul_norm, hv, mul_one]
      ring
    have hpmem : p ∈ (ℝ ∙ v)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hpv
    set y : E2 := R.symm ⟨p, hpmem⟩ with hy
    have hRy : (R y : E3) = p := by
      have h1 : R y = (⟨p, hpmem⟩ : (ℝ ∙ v)ᗮ) := R.apply_symm_apply ⟨p, hpmem⟩
      exact congrArg Subtype.val h1
    have hynorm : ‖y‖ = ‖p‖ := by
      rw [← R.norm_map y]
      exact congrArg (fun z : E3 => ‖z‖) hRy
    have hdecomp : (x : E3) = p + ⟪(x : E3), v⟫ • v := by
      rw [hp]; abel
    have hinner : ⟪p, ⟪(x : E3), v⟫ • v⟫ = 0 := by
      rw [real_inner_smul_right, hpv, mul_zero]
    have hsq : 1 = ‖y‖ ^ 2 + ⟪(x : E3), v⟫ ^ 2 := by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        p (⟪(x : E3), v⟫ • v) hinner
      rw [← hdecomp] at h
      rw [← hynorm] at h
      rw [norm_smul, Real.norm_eq_abs, hv, mul_one, abs_of_pos hx] at h
      nlinarith [h, hxnorm]
    have hlt : ‖y‖ < 1 := by
      have hpos : 0 < ⟪(x : E3), v⟫ ^ 2 := pow_pos hx 2
      nlinarith [norm_nonneg y]
    have hsqrt : Real.sqrt (1 - ‖y‖ ^ 2) = ⟪(x : E3), v⟫ := by
      have h1 : 1 - ‖y‖ ^ 2 = ⟪(x : E3), v⟫ ^ 2 := by linarith [hsq]
      rw [h1, Real.sqrt_sq (show (0 : ℝ) < ⟪(x : E3), v⟫ from hx).le]
    refine ⟨y, mem_ball_zero_iff.mpr hlt, ?_⟩
    refine Subtype.ext ?_
    rw [coe_sphereGraphParametrization hv R (mem_ball_zero_iff.mpr hlt), sphereGraphMap, hRy, hsqrt]
    exact hdecomp.symm

private noncomputable def roundSphereBasis : OrthonormalBasis (Fin 3) ℝ E3 :=
  (stdOrthonormalBasis ℝ E3).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)))

private noncomputable def roundSphereBasePoint : sphere (0 : E3) 1 :=
  ⟨roundSphereBasis 0, mem_sphere_zero_iff_norm.mpr (roundSphereBasis.orthonormal.1 0)⟩

private noncomputable def sphereFrameFor (v : E3) (hv : v ≠ 0) :
    E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ :=
  ((stdOrthonormalBasis ℝ ((ℝ ∙ v)ᗮ)).reindex
    (finCongr (by rw [finrank_normal hv, finrank_euclideanSpace_fin]))).repr.symm

private theorem riemannianVolumeMeasure_roundMetric_sphere_univ_eq_of_frame {v : E3}
    (hv : ‖v‖ = 1) (hv' : ‖(-v : E3)‖ = 1)
    (R : E2 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) (R' : E2 ≃ₗᵢ[ℝ] (ℝ ∙ (-v : E3))ᗮ) :
    sphereVolume (univ : Set (sphere (0 : E3) 1)) = ENNReal.ofReal (4 * Real.pi) := by
  have hAeq : sphereVolume {x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), v⟫} =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [← sphereGraphParametrization_image_eq_openHemisphere hv R]
    exact riemannianVolumeMeasure_roundMetric_sphereGraphParametrization_image_eq_two_pi hv R
  have hBeq : sphereVolume {x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), (-v : E3)⟫} =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [← sphereGraphParametrization_image_eq_openHemisphere hv' R']
    exact riemannianVolumeMeasure_roundMetric_sphereGraphParametrization_image_neg_eq_two_pi hv' R'
  have hCeq : sphereVolume {x : sphere (0 : E3) 1 | ⟪(x : E3), v⟫ = 0} = 0 :=
    riemannianVolumeMeasure_roundMetric_equator_eq_zero
      ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩ R
  have hsum4 : ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal (2 * Real.pi) =
      ENNReal.ofReal (4 * Real.pi) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hcover : (univ : Set (sphere (0 : E3) 1)) ⊆
      {x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), v⟫} ∪
        {x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), (-v : E3)⟫} ∪
          {x : sphere (0 : E3) 1 | ⟪(x : E3), v⟫ = 0} := by
    intro x _
    rcases lt_trichotomy ⟪(x : E3), v⟫ 0 with h | h | h
    · refine Or.inl (Or.inr ?_)
      change 0 < ⟪(x : E3), (-v : E3)⟫
      rw [inner_neg_right]
      linarith
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hupper_meas : MeasurableSet {x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), v⟫} :=
    (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)).measurableSet
  have hlower_meas : MeasurableSet {x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), (-v : E3)⟫} :=
    (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)).measurableSet
  have hdisj : Disjoint {x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), v⟫}
      {x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), (-v : E3)⟫} := by
    rw [Set.disjoint_left]
    intro x hx hy
    have hxv : 0 < ⟪(x : E3), v⟫ := hx
    have hyv : 0 < ⟪(x : E3), (-v : E3)⟫ := hy
    rw [inner_neg_right] at hyv
    linarith
  have hub : sphereVolume (univ : Set (sphere (0 : E3) 1)) ≤ ENNReal.ofReal (4 * Real.pi) := by
    refine le_trans (measure_mono hcover) ?_
    calc sphereVolume ({x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), v⟫} ∪
          {x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), (-v : E3)⟫} ∪
            {x : sphere (0 : E3) 1 | ⟪(x : E3), v⟫ = 0})
        ≤ sphereVolume ({x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), v⟫} ∪
            {x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), (-v : E3)⟫}) +
          sphereVolume {x : sphere (0 : E3) 1 | ⟪(x : E3), v⟫ = 0} :=
          measure_union_le _ _
      _ ≤ (sphereVolume {x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), v⟫} +
            sphereVolume {x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), (-v : E3)⟫}) +
          sphereVolume {x : sphere (0 : E3) 1 | ⟪(x : E3), v⟫ = 0} :=
          add_le_add (measure_union_le _ _) le_rfl
      _ = ENNReal.ofReal (4 * Real.pi) := by
          rw [hAeq, hBeq, hCeq, add_zero, hsum4]
  have hlb : ENNReal.ofReal (4 * Real.pi) ≤ sphereVolume (univ : Set (sphere (0 : E3) 1)) := by
    have h1 : sphereVolume ({x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), v⟫} ∪
        {x : sphere (0 : E3) 1 | 0 < ⟪(x : E3), (-v : E3)⟫}) ≤
        sphereVolume (univ : Set (sphere (0 : E3) 1)) :=
      measure_mono (Set.subset_univ _)
    rw [measure_union hdisj hlower_meas, hAeq, hBeq, hsum4] at h1
    exact h1
  exact le_antisymm hub hlb

theorem riemannianVolumeMeasure_roundMetric_sphere_univ_eq :
    sphereVolume (univ : Set (sphere (0 : E3) 1)) = ENNReal.ofReal (4 * Real.pi) := by
  have hv : ‖((roundSphereBasePoint : E3))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp roundSphereBasePoint.property
  have hvne : (roundSphereBasePoint : E3) ≠ 0 := by
    intro h; rw [h, norm_zero] at hv; norm_num at hv
  have hv' : ‖(-(roundSphereBasePoint : E3))‖ = 1 := by rw [norm_neg]; exact hv
  have hvne' : (-(roundSphereBasePoint : E3)) ≠ 0 := by
    intro h; rw [h, norm_zero] at hv'; norm_num at hv'
  exact riemannianVolumeMeasure_roundMetric_sphere_univ_eq_of_frame hv hv'
    (sphereFrameFor _ hvne) (sphereFrameFor _ hvne')

theorem riemannianVolumeMeasure_roundMetric_sphere_univ_real_eq :
    Measure.real sphereVolume (univ : Set (sphere (0 : E3) 1)) = 4 * Real.pi := by
  rw [Measure.real_def, riemannianVolumeMeasure_roundMetric_sphere_univ_eq,
    ENNReal.toReal_ofReal (by positivity)]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Sphere/Round/TotalArea.lean ======
