import Submission.SingularExcision.SigmaPairs
import Submission.MorseModel

namespace Submission
namespace SingularExcision
noncomputable section
open CategoryTheory CategoryTheory.Limits
open LeanEval.Geometry.MorseInequalities
open MorseAttachment MorseFiltration MorseFlow MorseHandle MorseModel
open scoped Topology

namespace CriticalCells

noncomputable def closedBallScaleHomeomorph (n : ℕ) (radius : ℝ)
    (hradius : 0 < radius) :
    ClosedBallCell (NegativeSpace n) radius ≃ₜ CellHomology.StandardDisk n where
  toFun z := ⟨radius⁻¹ • z.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hradius]
    have hz := z.property
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact (inv_mul_le_one₀ hradius).2 hz⟩
  invFun z := ⟨radius • z.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hradius]
    have hz := z.property
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    nlinarith⟩
  left_inv z := by
    apply Subtype.ext
    simp [hradius.ne']
  right_inv z := by
    apply Subtype.ext
    simp [hradius.ne']
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const_smul radius⁻¹).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_const_smul radius).comp continuous_subtype_val

noncomputable def sphereScaleHomeomorph (n : ℕ) (radius : ℝ)
    (hradius : 0 < radius) :
    SphereCell (NegativeSpace n) radius ≃ₜ CellHomology.StandardSphere n where
  toFun z := ⟨radius⁻¹ • z.1, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hradius]
    have hz := z.property
    rw [Metric.mem_sphere, dist_zero_right] at hz
    rw [hz]
    exact inv_mul_cancel₀ hradius.ne'⟩
  invFun z := ⟨radius • z.1, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hradius]
    have hz := z.property
    rw [Metric.mem_sphere, dist_zero_right] at hz
    rw [hz, mul_one]⟩
  left_inv z := by
    apply Subtype.ext
    simp [hradius.ne']
  right_inv z := by
    apply Subtype.ext
    simp [hradius.ne']
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const_smul radius⁻¹).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_const_smul radius).comp continuous_subtype_val

lemma scaleHomeomorph_boundary_commutes (n : ℕ) (radius : ℝ)
    (hradius : 0 < radius) (z : SphereCell (NegativeSpace n) radius) :
    closedBallScaleHomeomorph n radius hradius
        (sphereCellInclusion radius z) =
      (CellHomology.standardSphereInclusion n).hom
        (sphereScaleHomeomorph n radius hradius z) := rfl

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {data : CriticalValueFiltration I f} {c : data.CriticalValue}

open SimultaneousLocalAttachments

noncomputable def criticalCellPair
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) : TopPair :=
  TopPair.of (TopCat.ofHom ⟨family.boundaryAsCell x,
      family.continuous_boundaryAsCell x⟩)
    (by
      change Topology.IsEmbedding (Set.inclusion
        (family.cellCoreBoundary_subset_cellCoreDisk x))
      exact Topology.IsEmbedding.inclusion
        (family.cellCoreBoundary_subset_cellCoreDisk x))

noncomputable def criticalCellHomeomorphStandardDisk
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    family.CriticalCell x ≃ₜ
      CellHomology.StandardDisk (morseIndex I f x.1) :=
  (cellCoreDiskHomeomorphClosedBall
      (morseIndex I f x.1)
      (Module.finrank ℝ E - morseIndex I f x.1)
      (family.attachments x).radius).trans
    (closedBallScaleHomeomorph
      (morseIndex I f x.1) (family.attachments x).radius
      (family.attachments x).radius_pos)

noncomputable def criticalCellBoundaryHomeomorphStandardSphere
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    family.CriticalCellBoundary x ≃ₜ
      CellHomology.StandardSphere (morseIndex I f x.1) :=
  (cellCoreBoundaryHomeomorphSphere
      (morseIndex I f x.1)
      (Module.finrank ℝ E - morseIndex I f x.1)
      (family.attachments x).radius).trans
    (sphereScaleHomeomorph
      (morseIndex I f x.1) (family.attachments x).radius
      (family.attachments x).radius_pos)

theorem criticalCellHomeomorph_boundary_commutes
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c)
    (z : family.CriticalCellBoundary x) :
    criticalCellHomeomorphStandardDisk family x
        (family.boundaryAsCell x z) =
      (CellHomology.standardSphereInclusion (morseIndex I f x.1)).hom
        (criticalCellBoundaryHomeomorphStandardSphere family x z) := by
  change closedBallScaleHomeomorph (morseIndex I f x.1)
      (family.attachments x).radius (family.attachments x).radius_pos
      (cellCoreDiskHomeomorphClosedBall
        (morseIndex I f x.1)
        (Module.finrank ℝ E - morseIndex I f x.1)
        (family.attachments x).radius
        (family.boundaryAsCell x z)) = _
  rw [show cellCoreDiskHomeomorphClosedBall _ _ _
      (family.boundaryAsCell x z) =
        sphereCellInclusion (family.attachments x).radius
          (cellCoreBoundaryHomeomorphSphere _ _ _ z) by
    exact cellCoreHomeomorph_boundary_commutes _ _ _ z]
  exact scaleHomeomorph_boundary_commutes
    (morseIndex I f x.1) (family.attachments x).radius
    (family.attachments x).radius_pos
    (cellCoreBoundaryHomeomorphSphere
      (morseIndex I f x.1)
      (Module.finrank ℝ E - morseIndex I f x.1)
      (family.attachments x).radius z)

noncomputable def criticalCellPairIsoStandard
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    criticalCellPair family x ≅
      CellHomology.standardCellPair (morseIndex I f x.1) :=
  CategoryTheory.MorphismProperty.Arrow.isoMk
    (TopCat.isoOfHomeo
      (criticalCellBoundaryHomeomorphStandardSphere family x))
    (TopCat.isoOfHomeo (criticalCellHomeomorphStandardDisk family x))
    (by
      ext z
      exact criticalCellHomeomorph_boundary_commutes family x z)

noncomputable def criticalCellRelativeHomologyIsoStandard
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (k : ℕ) :
    RelativeSingular.RelativeSingularHomology (criticalCellPair family x) k ≅
      RelativeSingular.RelativeSingularHomology
        (CellHomology.standardCellPair (morseIndex I f x.1)) k :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ)
    (ComplexShape.down ℕ) k).mapIso
      (RelativeSingular.relativeSingularChainFunctor.mapIso
        (criticalCellPairIsoStandard family x))

noncomputable def criticalCellRelativeHomologyTopIso
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    RelativeSingular.RelativeSingularHomology
        (criticalCellPair family x) (morseIndex I f x.1) ≅
      ModuleCat.of ℝ ℝ :=
  criticalCellRelativeHomologyIsoStandard family x (morseIndex I f x.1) ≪≫
    CellHomology.standardCellRelativeHomologyTopIso (morseIndex I f x.1)

theorem criticalCellRelativeHomology_isZero_of_ne
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (k : ℕ)
    (hne : k ≠ morseIndex I f x.1) :
    IsZero (RelativeSingular.RelativeSingularHomology
      (criticalCellPair family x) k) :=
  IsZero.of_iso
    (CellHomology.standardCellRelativeHomology_isZero_of_ne
      (morseIndex I f x.1) k hne)
    (criticalCellRelativeHomologyIsoStandard family x k)

noncomputable instance criticalCellRelativeHomology_finite
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (k : ℕ) :
    Module.Finite ℝ
      (RelativeSingular.RelativeSingularHomology
        (criticalCellPair family x) k) :=
  FiniteDimensional.of_injective
    (criticalCellRelativeHomologyIsoStandard family x k).toLinearEquiv.toLinearMap
    (criticalCellRelativeHomologyIsoStandard family x k).toLinearEquiv.injective

theorem criticalCellRelativeHomology_finrank
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (k : ℕ) :
    Module.finrank ℝ
        (RelativeSingular.RelativeSingularHomology
          (criticalCellPair family x) k) =
      if k = morseIndex I f x.1 then 1 else 0 := by
  rw [(criticalCellRelativeHomologyIsoStandard family x k).toLinearEquiv.finrank_eq]
  exact CellHomology.standardCellRelativeHomology_finrank _ _

abbrev criticalCellFamilyPair
    (family : SimultaneousLocalAttachments I f data c) : TopPair :=
  sigmaTopPair fun x : CriticalFiber I f data c => criticalCellPair family x

noncomputable instance criticalCellFamilyRelativeHomology_finite
    (family : SimultaneousLocalAttachments I f data c)
    [Fintype (CriticalFiber I f data c)] (k : ℕ) :
    Module.Finite ℝ
      (RelativeSingular.RelativeSingularHomology
        (criticalCellFamilyPair family) k) :=
  FiniteDimensional.of_injective
    (relativeSigmaHomologyIso (fun x : CriticalFiber I f data c =>
      criticalCellPair family x) k).toLinearEquiv.toLinearMap
    (relativeSigmaHomologyIso (fun x : CriticalFiber I f data c =>
      criticalCellPair family x) k).toLinearEquiv.injective

theorem criticalCellFamilyRelativeHomology_finrank
    (family : SimultaneousLocalAttachments I f data c)
    [Fintype (CriticalFiber I f data c)] (k : ℕ) :
    Module.finrank ℝ
        (RelativeSingular.RelativeSingularHomology
          (criticalCellFamilyPair family) k) =
      Fintype.card {x : CriticalFiber I f data c //
        morseIndex I f x.1 = k} := by
  rw [relativeSigmaHomology_finrank]
  classical
  rw [Fintype.card_subtype]
  simp only [criticalCellRelativeHomology_finrank]
  simp [eq_comm]

abbrev degreeCells
    (_family : SimultaneousLocalAttachments I f data c) (k : ℕ) :=
  {x : CriticalFiber I f data c // morseIndex I f x.1 = k}

abbrev degreeCellModule
    (family : SimultaneousLocalAttachments I f data c) (k : ℕ) :=
  degreeCells family k →₀ ℝ

noncomputable def criticalCellFamilyRelativeHomologyFreeIso
    (family : SimultaneousLocalAttachments I f data c)
    [Fintype (CriticalFiber I f data c)] (k : ℕ) :
    RelativeSingular.RelativeSingularHomology
        (criticalCellFamilyPair family) k ≃ₗ[ℝ]
      degreeCellModule family k :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [criticalCellFamilyRelativeHomology_finrank]
    exact (Module.finrank_finsupp_self ℝ).symm)

end CriticalCells
end
end SingularExcision
end Submission
