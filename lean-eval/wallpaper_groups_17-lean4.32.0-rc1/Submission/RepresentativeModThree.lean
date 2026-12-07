import Submission.RepresentativeModTwo

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix
open scoped MatrixGroups

namespace EuclideanCocycleRealization

variable {P : Type*} [Group P]

/--
The lattice displacement equation for a realized point-group element is
equivalent to its two integral coordinate equations.
-/
theorem realizedLinearPart_displacement_eq_iff
    (R : EuclideanCocycleRealization P)
    (a : P) (m n k p q : ℤ) :
    (R.realizedLinearPart a).1 (R.latticeVector m n) -
          R.latticeVector m n =
        k • R.latticeVector p q ↔
      (R.cocycle.matrix a :
            Matrix (Fin 2) (Fin 2) ℤ) 0 0 * m +
            (R.cocycle.matrix a :
              Matrix (Fin 2) (Fin 2) ℤ) 0 1 * n -
          m =
        k * p ∧
      (R.cocycle.matrix a :
            Matrix (Fin 2) (Fin 2) ℤ) 1 0 * m +
            (R.cocycle.matrix a :
              Matrix (Fin 2) (Fin 2) ℤ) 1 1 * n -
          n =
        k * q := by
  constructor
  · intro h
    have hc := congrArg R.coordinates h
    simp only [map_sub, map_zsmul, R.realizedLinearPart_val,
      LinearIsometryEquiv.coe_toLinearEquiv,
      R.coordinates_latticeVector] at hc
    rw [R.coordinates_linear_matrix, R.coordinates_latticeVector,
      integralMatrixLinearMap_standardPlaneVector] at hc
    have hzero :=
      congrArg (fun u : E 2 => (standardBasis 2).repr u 0) hc
    have hone :=
      congrArg (fun u : E 2 => (standardBasis 2).repr u 1) hc
    constructor
    · have hzero' := hzero
      simp [standardPlaneVector, sub_eq_add_neg] at hzero'
      exact_mod_cast hzero'
    · have hone' := hone
      simp [standardPlaneVector, sub_eq_add_neg] at hone'
      exact_mod_cast hone'
  · rintro ⟨hzero, hone⟩
    apply R.coordinates.injective
    simp only [map_sub, map_zsmul, R.realizedLinearPart_val,
      LinearIsometryEquiv.coe_toLinearEquiv,
      R.coordinates_latticeVector]
    rw [R.coordinates_linear_matrix, R.coordinates_latticeVector,
      integralMatrixLinearMap_standardPlaneVector]
    apply (standardBasis 2).repr.injective
    ext i
    fin_cases i
    · simp [standardPlaneVector, sub_eq_add_neg]
      exact_mod_cast hzero
    · simp [standardPlaneVector, sub_eq_add_neg]
      exact_mod_cast hone

end EuclideanCocycleRealization

private theorem zsmul_standardPlaneVector
    (k : ℤ) (x y : ℝ) :
    k • standardPlaneVector x y =
      standardPlaneVector ((k : ℝ) * x) ((k : ℝ) * y) := by
  apply (standardBasis 2).repr.injective
  ext i
  fin_cases i <;> simp

/--
The odd-axis order-three representative has a nonzero mod-three lattice class
fixed by every reflection.
-/
theorem p31m_hasCommonReflectionClassModThree :
    HasCommonReflectionClassModThree
      WallpaperCode.p31m.representative.1 := by
  change
    HasCommonReflectionClassModThree
      dihedralThreeOddZeroRealization.extensionSubgroup
  refine
    ⟨dihedralThreeOddZeroRealization.latticeVector 1 1,
      dihedralThreeOddZeroRealization.latticeVector_mem_translationLattice
        1 1, ?_, ?_⟩
  · rintro ⟨w, hw, hvw⟩
    rcases
        dihedralThreeOddZeroRealization.exists_eq_latticeVector_of_mem w hw with
      ⟨p, q, rfl⟩
    have hc := congrArg dihedralThreeOddZeroRealization.coordinates hvw
    have hzero :=
      congrArg (fun u : E 2 => (standardBasis 2).repr u 0) hc
    have hreal : (1 : ℝ) = 3 * (p : ℝ) := by
      simpa [standardPlaneVector] using hzero
    have hint : (1 : ℤ) = 3 * p := by
      exact_mod_cast hreal
    omega
  · intro A hdet
    rcases
        dihedralThreeOddZeroRealization.pointGroupEquivLinearParts.surjective
          A with
      ⟨a, rfl⟩
    have hmatrixDet :=
      (dihedralThreeOddZeroRealization.linearEquiv_det_eq_neg_one_iff_matrix_det
        a).mp hdet
    cases a with
    | r i =>
        fin_cases i <;>
          exfalso <;>
          revert hmatrixDet <;>
          decide
    | sr i =>
        fin_cases i
        · refine
            ⟨dihedralThreeOddZeroRealization.latticeVector 0 (-1),
              dihedralThreeOddZeroRealization.latticeVector_mem_translationLattice
                0 (-1), ?_⟩
          apply
            (dihedralThreeOddZeroRealization.realizedLinearPart_displacement_eq_iff
                (DihedralGroup.sr 0) 1 1 3 0 (-1)).mpr
          decide
        · refine
            ⟨dihedralThreeOddZeroRealization.latticeVector (-1) 0,
              dihedralThreeOddZeroRealization.latticeVector_mem_translationLattice
                (-1) 0, ?_⟩
          apply
            (dihedralThreeOddZeroRealization.realizedLinearPart_displacement_eq_iff
                (DihedralGroup.sr 1) 1 1 3 (-1) 0).mpr
          decide
        · refine
            ⟨dihedralThreeOddZeroRealization.latticeVector 0 0,
              dihedralThreeOddZeroRealization.latticeVector_mem_translationLattice
                0 0, ?_⟩
          apply
            (dihedralThreeOddZeroRealization.realizedLinearPart_displacement_eq_iff
                (DihedralGroup.sr 2) 1 1 3 0 0).mpr
          decide

/--
The even-axis order-three representative has no nonzero mod-three lattice
class fixed by all reflections.
-/
theorem p3m1_not_hasCommonReflectionClassModThree :
    ¬ HasCommonReflectionClassModThree
      WallpaperCode.p3m1.representative.1 := by
  change
    ¬ HasCommonReflectionClassModThree
      dihedralThreeEvenZeroRealization.extensionSubgroup
  rintro ⟨v, hv, hprimitive, hfixed⟩
  rcases
      dihedralThreeEvenZeroRealization.exists_eq_latticeVector_of_mem v hv with
    ⟨m, n, rfl⟩
  have hdetZero :
      LinearEquiv.det
          (dihedralThreeEvenZeroRealization.realizedLinearPart
            (DihedralGroup.sr 0)).1 =
        -1 := by
    apply
      (dihedralThreeEvenZeroRealization.linearEquiv_det_eq_neg_one_iff_matrix_det
          (DihedralGroup.sr 0)).mpr
    decide
  have hdetOne :
      LinearEquiv.det
          (dihedralThreeEvenZeroRealization.realizedLinearPart
            (DihedralGroup.sr 1)).1 =
        -1 := by
    apply
      (dihedralThreeEvenZeroRealization.linearEquiv_det_eq_neg_one_iff_matrix_det
          (DihedralGroup.sr 1)).mpr
    decide
  rcases
      hfixed
        (dihedralThreeEvenZeroRealization.realizedLinearPart
          (DihedralGroup.sr 0))
        hdetZero with
    ⟨w₀, hw₀, heq₀⟩
  rcases
      dihedralThreeEvenZeroRealization.exists_eq_latticeVector_of_mem w₀ hw₀ with
    ⟨p₀, q₀, rfl⟩
  have hcoords₀ :=
    (dihedralThreeEvenZeroRealization.realizedLinearPart_displacement_eq_iff
        (DihedralGroup.sr 0) m n 3 p₀ q₀).mp heq₀
  have hmatrix₀ :
      (dihedralThreeEvenZeroRealization.cocycle.matrix
          (DihedralGroup.sr 0) :
        Matrix (Fin 2) (Fin 2) ℤ) =
      nonsplitIntegralReflectionMatrix := by
    decide
  rw [hmatrix₀] at hcoords₀
  have hn : n = 3 * p₀ := by
    simpa [nonsplitIntegralReflectionMatrix] using hcoords₀.1
  rcases
      hfixed
        (dihedralThreeEvenZeroRealization.realizedLinearPart
          (DihedralGroup.sr 1))
        hdetOne with
    ⟨w₁, hw₁, heq₁⟩
  rcases
      dihedralThreeEvenZeroRealization.exists_eq_latticeVector_of_mem w₁ hw₁ with
    ⟨p₁, q₁, rfl⟩
  have hcoords₁ :=
    (dihedralThreeEvenZeroRealization.realizedLinearPart_displacement_eq_iff
        (DihedralGroup.sr 1) m n 3 p₁ q₁).mp heq₁
  have hmatrix₁ :
      (dihedralThreeEvenZeroRealization.cocycle.matrix
          (DihedralGroup.sr 1) :
        Matrix (Fin 2) (Fin 2) ℤ) =
      !![0, -1; -1, 0] := by
    decide
  rw [hmatrix₁] at hcoords₁
  have hmn : -(m + n) = 3 * p₁ := by
    have hraw := hcoords₁.1
    norm_num at hraw
    omega
  have hm : m = 3 * (-p₁ - p₀) := by
    omega
  apply hprimitive
  refine
    ⟨dihedralThreeEvenZeroRealization.latticeVector
        (-p₁ - p₀) p₀,
      dihedralThreeEvenZeroRealization.latticeVector_mem_translationLattice
        (-p₁ - p₀) p₀, ?_⟩
  apply dihedralThreeEvenZeroRealization.coordinates.injective
  simp only [map_zsmul,
    dihedralThreeEvenZeroRealization.coordinates_latticeVector]
  rw [zsmul_standardPlaneVector]
  apply (standardPlaneVector_eq_iff _ _ _ _).mpr
  constructor <;> norm_num [hm, hn]

end

end Submission.Catalogue
