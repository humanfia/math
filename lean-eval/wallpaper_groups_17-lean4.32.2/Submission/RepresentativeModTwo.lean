import Submission.CongruenceInvariants
import Submission.RealizationLatticeCoordinates
import Submission.CanonicalRepresentatives

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix
open scoped MatrixGroups

namespace EuclideanCocycleRealization

variable {P : Type*} [Group P]

/-- The lattice vector with prescribed integral coordinates. -/
def latticeVector
    (R : EuclideanCocycleRealization P) (m n : ℤ) : E 2 :=
  R.coordinates.symm (standardPlaneVector (m : ℝ) (n : ℝ))

@[simp]
theorem coordinates_latticeVector
    (R : EuclideanCocycleRealization P) (m n : ℤ) :
    R.coordinates (R.latticeVector m n) =
      standardPlaneVector (m : ℝ) (n : ℝ) := by
  simp [latticeVector]

theorem latticeVector_mem_translationLattice
    (R : EuclideanCocycleRealization P) (m n : ℤ) :
    R.latticeVector m n ∈ translationLattice R.extensionSubgroup := by
  apply (R.coordinates_mem_standardLattice_iff _).mp
  rw [R.coordinates_latticeVector]
  exact
    (mem_standardLattice_iff_coordinates _).mpr
      ⟨m, n, rfl⟩

/-- Every intrinsic lattice vector has integral realization coordinates. -/
theorem exists_eq_latticeVector_of_mem
    (R : EuclideanCocycleRealization P) (v : E 2)
    (hv : v ∈ translationLattice R.extensionSubgroup) :
    ∃ m n : ℤ, v = R.latticeVector m n := by
  have hcoords :
      R.coordinates v ∈ standardLattice 2 :=
    (R.coordinates_mem_standardLattice_iff v).mpr hv
  rcases (mem_standardLattice_iff_coordinates _).mp hcoords with
    ⟨m, n, hmn⟩
  refine ⟨m, n, ?_⟩
  apply R.coordinates.injective
  rw [R.coordinates_latticeVector]
  exact hmn

/--
A displayed split reflection acts trivially modulo two on the realization
lattice.
-/
theorem hasModTwoTrivialOrientationReverser_of_split
    (R : EuclideanCocycleRealization P) (a : P)
    (hmatrix :
      R.cocycle.matrix a = splitIntegralReflectionGL) :
    HasModTwoTrivialOrientationReverser R.extensionSubgroup := by
  refine
    ⟨R.realizedLinearPart a, ?_, ?_⟩
  · apply
      (R.linearEquiv_det_eq_neg_one_iff_matrix_det a).mpr
    rw [hmatrix]
    decide
  · intro v hv
    rcases R.exists_eq_latticeVector_of_mem v hv with
      ⟨m, n, rfl⟩
    refine
      ⟨R.latticeVector 0 (-n),
        R.latticeVector_mem_translationLattice 0 (-n), ?_⟩
    apply R.coordinates.injective
    simp only [map_sub, map_zsmul, R.coordinates_latticeVector,
      R.realizedLinearPart_val,
      LinearIsometryEquiv.coe_toLinearEquiv]
    rw [R.coordinates_linear_matrix, R.coordinates_latticeVector,
      hmatrix, integralMatrixLinearMap_standardPlaneVector]
    simp [splitIntegralReflectionGL, splitIntegralReflectionMatrix,
      standardPlaneVector]
    module

/--
If the upper-right entry of a reflection matrix is odd, that reflection
cannot act trivially modulo two on the realization lattice.
-/
theorem not_modTwoAction_of_matrix_entry_not_even
    (R : EuclideanCocycleRealization P) (a : P)
    (hodd :
      ¬ ∃ p : ℤ,
        (R.cocycle.matrix a : Matrix (Fin 2) (Fin 2) ℤ) 0 1 =
          2 * p)
    (haction :
      ∀ v : E 2, v ∈ translationLattice R.extensionSubgroup →
        ∃ w : E 2, w ∈ translationLattice R.extensionSubgroup ∧
          (R.realizedLinearPart a).1 v - v = (2 : ℤ) • w) :
    False := by
  let v := R.latticeVector 0 1
  rcases haction v (R.latticeVector_mem_translationLattice 0 1) with
    ⟨w, hw, heq⟩
  rcases R.exists_eq_latticeVector_of_mem w hw with
    ⟨p, q, rfl⟩
  have heqcoords := congrArg R.coordinates heq
  simp only [map_sub, map_zsmul, v, R.realizedLinearPart_val,
    LinearIsometryEquiv.coe_toLinearEquiv,
    R.coordinates_latticeVector] at heqcoords
  rw [R.coordinates_linear_matrix, R.coordinates_latticeVector,
    integralMatrixLinearMap_standardPlaneVector] at heqcoords
  have hfirst :=
    congrArg (fun u : E 2 => (standardBasis 2).repr u 0) heqcoords
  have hreal :
      (((R.cocycle.matrix a :
          Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ℝ) =
        2 * (p : ℝ) := by
    simpa [standardPlaneVector, sub_eq_add_neg] using hfirst
  have hint :
      (R.cocycle.matrix a :
          Matrix (Fin 2) (Fin 2) ℤ) 0 1 =
        2 * p := by
    exact_mod_cast hreal
  exact hodd ⟨p, hint⟩

end EuclideanCocycleRealization

/-- The split `pm` representative has a mod-two-trivial reflection. -/
theorem pm_hasModTwoTrivialOrientationReverser :
    HasModTwoTrivialOrientationReverser
      WallpaperCode.pm.representative.1 := by
  change
    HasModTwoTrivialOrientationReverser
      dihedralOneSplitZeroRealization.extensionSubgroup
  apply
    dihedralOneSplitZeroRealization.hasModTwoTrivialOrientationReverser_of_split
      (DihedralGroup.sr 0)
  decide

/-- The centered `cm` representative has no mod-two-trivial reflection. -/
theorem cm_not_hasModTwoTrivialOrientationReverser :
    ¬ HasModTwoTrivialOrientationReverser
      WallpaperCode.cm.representative.1 := by
  change
    ¬ HasModTwoTrivialOrientationReverser
      dihedralOneNonsplitZeroRealization.extensionSubgroup
  rintro ⟨A, hdet, haction⟩
  rcases
      dihedralOneNonsplitZeroRealization.pointGroupEquivLinearParts.surjective
        A with
    ⟨a, rfl⟩
  have hmatrixDet :=
    (dihedralOneNonsplitZeroRealization.linearEquiv_det_eq_neg_one_iff_matrix_det
      a).mp hdet
  cases a with
  | r i =>
      fin_cases i
      exfalso
      revert hmatrixDet
      decide
  | sr i =>
      fin_cases i
      apply
        dihedralOneNonsplitZeroRealization.not_modTwoAction_of_matrix_entry_not_even
          (DihedralGroup.sr 0) _ haction
      rintro ⟨p, hp⟩
      have hentry :
          (dihedralOneNonsplitZeroRealization.cocycle.matrix
              (DihedralGroup.sr 0) :
            Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 := by
        decide
      omega

/-- The split `pmm` representative has a mod-two-trivial reflection. -/
theorem pmm_hasModTwoTrivialOrientationReverser :
    HasModTwoTrivialOrientationReverser
      WallpaperCode.pmm.representative.1 := by
  change
    HasModTwoTrivialOrientationReverser
      dihedralTwoSplitZeroRealization.extensionSubgroup
  apply
    dihedralTwoSplitZeroRealization.hasModTwoTrivialOrientationReverser_of_split
      (DihedralGroup.sr 0)
  decide

/-- The centered `cmm` representative has no mod-two-trivial reflection. -/
theorem cmm_not_hasModTwoTrivialOrientationReverser :
    ¬ HasModTwoTrivialOrientationReverser
      WallpaperCode.cmm.representative.1 := by
  change
    ¬ HasModTwoTrivialOrientationReverser
      dihedralTwoNonsplitZeroRealization.extensionSubgroup
  rintro ⟨A, hdet, haction⟩
  rcases
      dihedralTwoNonsplitZeroRealization.pointGroupEquivLinearParts.surjective
        A with
    ⟨a, rfl⟩
  have hmatrixDet :=
    (dihedralTwoNonsplitZeroRealization.linearEquiv_det_eq_neg_one_iff_matrix_det
      a).mp hdet
  cases a with
  | r i =>
      fin_cases i <;>
        exfalso <;>
        revert hmatrixDet <;>
        decide
  | sr i =>
      fin_cases i
      · apply
          dihedralTwoNonsplitZeroRealization.not_modTwoAction_of_matrix_entry_not_even
            (DihedralGroup.sr 0) _ haction
        rintro ⟨p, hp⟩
        have hentry :
            (dihedralTwoNonsplitZeroRealization.cocycle.matrix
                (DihedralGroup.sr 0) :
              Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 := by
          decide
        omega
      · apply
          dihedralTwoNonsplitZeroRealization.not_modTwoAction_of_matrix_entry_not_even
            (DihedralGroup.sr 1) _ haction
        rintro ⟨p, hp⟩
        have hentry :
            (dihedralTwoNonsplitZeroRealization.cocycle.matrix
                (DihedralGroup.sr 1) :
              Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -1 := by
          decide
        omega

end

end Submission.Catalogue
