import Submission.DihedralRealizations

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix
open scoped MatrixGroups

/-- The element `1` generates every finite cyclic group `ZMod n`. -/
theorem multiplicativeZMod_mem_zpowers_one
    (n : ℕ) (x : Multiplicative (ZMod n)) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd 1) := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨k, ?_⟩
  change
    Multiplicative.ofAdd 1 ^ k =
      Multiplicative.ofAdd x.toAdd
  rw [← hk, ← ofAdd_zsmul]
  simp

/-- The canonical rotation and reflection generate `DihedralGroup n`. -/
theorem dihedral_mem_rotation_or_reflectionCoset
    (n : ℕ) (x : DihedralGroup n) :
    x ∈ Subgroup.zpowers (DihedralGroup.r 1) ∨
      ∃ k : DihedralGroup n,
        k ∈ Subgroup.zpowers (DihedralGroup.r 1) ∧
          x = DihedralGroup.sr 0 * k := by
  cases x with
  | r i =>
      left
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective i
      apply Subgroup.mem_zpowers_iff.mpr
      exact ⟨k, by rw [DihedralGroup.r_one_zpow, hk]⟩
  | sr i =>
      right
      refine ⟨DihedralGroup.r i, ?_, by simp⟩
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective i
      apply Subgroup.mem_zpowers_iff.mpr
      exact ⟨k, by rw [DihedralGroup.r_one_zpow, hk]⟩

private theorem cyclicOne_canonical :
    WallpaperCode.p1.CanonicalData cyclicOneRealization.cocycle := by
  refine ⟨Multiplicative.ofAdd 1,
    multiplicativeZMod_mem_zpowers_one 1, ?_, rfl⟩
  simp [cyclicOneRealization]

private theorem cyclicTwo_canonical :
    WallpaperCode.p2.CanonicalData cyclicTwoRealization.cocycle := by
  refine ⟨Multiplicative.ofAdd 1,
    multiplicativeZMod_mem_zpowers_one 2, ?_, rfl⟩
  simp [cyclicTwoRealization]

private theorem cyclicThree_canonical :
    WallpaperCode.p3.CanonicalData cyclicThreeRealization.cocycle := by
  refine ⟨Multiplicative.ofAdd 1,
    multiplicativeZMod_mem_zpowers_one 3, ?_, rfl⟩
  simp [cyclicThreeRealization]

private theorem cyclicFour_canonical :
    WallpaperCode.p4.CanonicalData cyclicFourRealization.cocycle := by
  refine ⟨Multiplicative.ofAdd 1,
    multiplicativeZMod_mem_zpowers_one 4, ?_, rfl⟩
  simp [cyclicFourRealization]

private theorem cyclicSix_canonical :
    WallpaperCode.p6.CanonicalData cyclicSixRealization.cocycle := by
  refine ⟨Multiplicative.ofAdd 1,
    multiplicativeZMod_mem_zpowers_one 6, ?_, rfl⟩
  simp [cyclicSixRealization]

private theorem dihedralOneSplit_zero_canonical_pm :
    WallpaperCode.pm.CanonicalData
      dihedralOneSplitZeroRealization.cocycle := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0,
    dihedral_mem_rotation_or_reflectionCoset 1, ?_, ?_, rfl, ?_⟩
  · simp [dihedralOneSplitZeroRealization,
      dihedralOneSplitMatrixHom]
  · simp [dihedralOneSplitZeroRealization,
      dihedralOneSplitMatrixHom]
  · simp [dihedralOneSplitZeroRealization,
      standardTorusHalfPoint]

private theorem pg_canonical :
    WallpaperCode.pg.CanonicalData pgRealization.cocycle := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0,
    dihedral_mem_rotation_or_reflectionCoset 1, ?_, ?_, ?_, ?_⟩
  · simp [pgRealization, pgIntegralTorusCocycle,
      dihedralHalfPointCocycle,
      dihedralReflectionResidueCocycle,
      dihedralOneSplitMatrixHom]
  · simp [pgRealization, pgIntegralTorusCocycle,
      dihedralHalfPointCocycle,
      dihedralReflectionResidueCocycle,
      dihedralOneSplitMatrixHom]
  · rfl
  · rfl

private theorem dihedralOneNonsplit_zero_canonical_cm :
    WallpaperCode.cm.CanonicalData
      dihedralOneNonsplitZeroRealization.cocycle := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0,
    dihedral_mem_rotation_or_reflectionCoset 1, ?_, ?_, rfl, rfl⟩
  · simp [dihedralOneNonsplitZeroRealization,
      dihedralOneNonsplitMatrixHom]
  · simp [dihedralOneNonsplitZeroRealization,
      dihedralOneNonsplitMatrixHom]

private theorem dihedralTwoSplit_zero_canonical_pmm :
    WallpaperCode.pmm.CanonicalData
      dihedralTwoSplitZeroRealization.cocycle := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0,
    dihedral_mem_rotation_or_reflectionCoset 2, ?_, ?_, rfl, ?_⟩
  · simp [dihedralTwoSplitZeroRealization,
      dihedralTwoSplitMatrixHom]
  · simp [dihedralTwoSplitZeroRealization,
      dihedralTwoSplitMatrixHom]
  · simp [dihedralTwoSplitZeroRealization,
      standardTorusHalfPoint]

private theorem pmg_canonical :
    WallpaperCode.pmg.CanonicalData pmgRealization.cocycle := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0,
    dihedral_mem_rotation_or_reflectionCoset 2, ?_, ?_, ?_, ?_⟩
  · simp [pmgRealization, pmgIntegralTorusCocycle,
      dihedralHalfPointCocycle,
      dihedralReflectionResidueCocycle,
      dihedralTwoSplitMatrixHom]
  · simp [pmgRealization, pmgIntegralTorusCocycle,
      dihedralHalfPointCocycle,
      dihedralReflectionResidueCocycle,
      dihedralTwoSplitMatrixHom]
  · rfl
  · exact Or.inl rfl

private theorem pgg_canonical :
    WallpaperCode.pgg.CanonicalData pggRealization.cocycle := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0,
    dihedral_mem_rotation_or_reflectionCoset 2, ?_, ?_, ?_, ?_⟩
  · simp [pggRealization, pggIntegralTorusCocycle,
      dihedralHalfPointCocycle,
      dihedralReflectionResidueCocycle,
      dihedralTwoSplitMatrixHom]
  · simp [pggRealization, pggIntegralTorusCocycle,
      dihedralHalfPointCocycle,
      dihedralReflectionResidueCocycle,
      dihedralTwoSplitMatrixHom]
  · rfl
  · rfl

private theorem dihedralTwoNonsplit_zero_canonical_cmm :
    WallpaperCode.cmm.CanonicalData
      dihedralTwoNonsplitZeroRealization.cocycle := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0,
    dihedral_mem_rotation_or_reflectionCoset 2, ?_, ?_, rfl, rfl⟩
  · simp [dihedralTwoNonsplitZeroRealization,
      dihedralTwoNonsplitMatrixHom]
  · simp [dihedralTwoNonsplitZeroRealization,
      dihedralTwoNonsplitMatrixHom]

private theorem dihedralThreeEven_zero_canonical_p3m1 :
    WallpaperCode.p3m1.CanonicalData
      dihedralThreeEvenZeroRealization.cocycle := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0,
    dihedral_mem_rotation_or_reflectionCoset 3, ?_, ?_, rfl, rfl⟩
  · simp [dihedralThreeEvenZeroRealization,
      dihedralThreeEvenMatrixHom]
  · simp [dihedralThreeEvenZeroRealization,
      dihedralThreeEvenMatrixHom]

private theorem dihedralThreeOdd_zero_canonical_p31m :
    WallpaperCode.p31m.CanonicalData
      dihedralThreeOddZeroRealization.cocycle := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0,
    dihedral_mem_rotation_or_reflectionCoset 3, ?_, ?_, rfl, rfl⟩
  · simp [dihedralThreeOddZeroRealization,
      dihedralThreeOddMatrixHom]
  · simp [dihedralThreeOddZeroRealization,
      dihedralThreeOddMatrixHom]

private theorem dihedralFour_zero_canonical_p4m :
    WallpaperCode.p4m.CanonicalData
      dihedralFourZeroRealization.cocycle := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0,
    dihedral_mem_rotation_or_reflectionCoset 4, ?_, ?_, rfl, ?_⟩
  · simp [dihedralFourZeroRealization,
      dihedralFourMatrixHom]
  · simp [dihedralFourZeroRealization,
      dihedralFourMatrixHom]
  · simp [dihedralFourZeroRealization,
      standardTorusHalfPoint]

private theorem p4g_canonical :
    WallpaperCode.p4g.CanonicalData p4gRealization.cocycle := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0,
    dihedral_mem_rotation_or_reflectionCoset 4, ?_, ?_, ?_, ?_⟩
  · simp [p4gRealization, p4gIntegralTorusCocycle,
      dihedralHalfPointCocycle,
      dihedralReflectionResidueCocycle,
      dihedralFourMatrixHom]
  · simp [p4gRealization, p4gIntegralTorusCocycle,
      dihedralHalfPointCocycle,
      dihedralReflectionResidueCocycle,
      dihedralFourMatrixHom]
  · rfl
  · rfl

private theorem dihedralSix_zero_canonical_p6m :
    WallpaperCode.p6m.CanonicalData
      dihedralSixZeroRealization.cocycle := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0,
    dihedral_mem_rotation_or_reflectionCoset 6, ?_, ?_, rfl, rfl⟩
  · simp [dihedralSixZeroRealization,
      dihedralSixMatrixHom]
  · simp [dihedralSixZeroRealization,
      dihedralSixMatrixHom]

/-- A finite Euclidean realization with its point-group instances recorded explicitly. -/
structure WallpaperRealizationPackage where
  P : Type
  group : Group P
  fintype : Fintype P
  realization : @EuclideanCocycleRealization P group

/-- The Euclidean cocycle realization assigned to each catalogue row. -/
def WallpaperCode.realization :
    WallpaperCode → WallpaperRealizationPackage
  | .p1 => ⟨Multiplicative (ZMod 1), inferInstance,
      inferInstance, cyclicOneRealization⟩
  | .p2 => ⟨Multiplicative (ZMod 2), inferInstance,
      inferInstance, cyclicTwoRealization⟩
  | .p3 => ⟨Multiplicative (ZMod 3), inferInstance,
      inferInstance, cyclicThreeRealization⟩
  | .p4 => ⟨Multiplicative (ZMod 4), inferInstance,
      inferInstance, cyclicFourRealization⟩
  | .p6 => ⟨Multiplicative (ZMod 6), inferInstance,
      inferInstance, cyclicSixRealization⟩
  | .pm => ⟨DihedralGroup 1, inferInstance,
      inferInstance, dihedralOneSplitZeroRealization⟩
  | .pg => ⟨DihedralGroup 1, inferInstance,
      inferInstance, pgRealization⟩
  | .cm => ⟨DihedralGroup 1, inferInstance,
      inferInstance, dihedralOneNonsplitZeroRealization⟩
  | .pmm => ⟨DihedralGroup 2, inferInstance,
      inferInstance, dihedralTwoSplitZeroRealization⟩
  | .pmg => ⟨DihedralGroup 2, inferInstance,
      inferInstance, pmgRealization⟩
  | .pgg => ⟨DihedralGroup 2, inferInstance,
      inferInstance, pggRealization⟩
  | .cmm => ⟨DihedralGroup 2, inferInstance,
      inferInstance, dihedralTwoNonsplitZeroRealization⟩
  | .p3m1 => ⟨DihedralGroup 3, inferInstance,
      inferInstance, dihedralThreeEvenZeroRealization⟩
  | .p31m => ⟨DihedralGroup 3, inferInstance,
      inferInstance, dihedralThreeOddZeroRealization⟩
  | .p4m => ⟨DihedralGroup 4, inferInstance,
      inferInstance, dihedralFourZeroRealization⟩
  | .p4g => ⟨DihedralGroup 4, inferInstance,
      inferInstance, p4gRealization⟩
  | .p6m => ⟨DihedralGroup 6, inferInstance,
      inferInstance, dihedralSixZeroRealization⟩

/-- The crystallographic representative assigned to each catalogue row. -/
def WallpaperCode.representative
    (code : WallpaperCode) :
    CrystallographicGroup 2 :=
  let r := code.realization
  @EuclideanCocycleRealization.crystallographicGroup
    r.P r.group r.fintype r.realization

/-- Every assigned realization has precisely its displayed canonical data. -/
theorem WallpaperCode.realization_canonical
    (code : WallpaperCode) :
    @WallpaperCode.CanonicalData
      code.realization.P code.realization.group
      code
      (@EuclideanCocycleRealization.cocycle
        code.realization.P code.realization.group
        code.realization.realization) := by
  cases code <;>
    first
    | exact cyclicOne_canonical
    | exact cyclicTwo_canonical
    | exact dihedralOneSplit_zero_canonical_pm
    | exact pg_canonical
    | exact dihedralOneNonsplit_zero_canonical_cm
    | exact dihedralTwoSplit_zero_canonical_pmm
    | exact pmg_canonical
    | exact pgg_canonical
    | exact dihedralTwoNonsplit_zero_canonical_cmm
    | exact cyclicFour_canonical
    | exact dihedralFour_zero_canonical_p4m
    | exact p4g_canonical
    | exact cyclicThree_canonical
    | exact dihedralThreeEven_zero_canonical_p3m1
    | exact dihedralThreeOdd_zero_canonical_p31m
    | exact cyclicSix_canonical
    | exact dihedralSix_zero_canonical_p6m

end

end Submission.Catalogue
