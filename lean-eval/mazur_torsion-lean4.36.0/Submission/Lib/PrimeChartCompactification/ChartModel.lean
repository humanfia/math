import Submission.Lib.PrimeChartNormalization
import Submission.Lib.PrimeChartCompactification.ProjectiveLine
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
namespace Submission.Lib.PrimeChartCompactification.ChartModel
open AlgebraicGeometry CategoryTheory
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open scoped Polynomial
noncomputable section
private abbrev polynomialMap (p : ℕ) : (chart p).left ⟶ Spec (.of BaseRing[X]) :=
  Spec.map (CommRingCat.ofHom (lineToChart p).toRingHom) ≫
    Spec.map (CommRingCat.ofHom reciprocalLineEquiv.toRingHom)
private theorem finite_polynomialMap (p : ℕ) [Fact p.Prime] : IsFinite (polynomialMap p) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (lineToChart p).toRingHom)) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (chart_module_finite p))
  have : IsIso (CommRingCat.ofHom reciprocalLineEquiv.toRingHom) :=
    reciprocalLineEquiv.toRingEquiv.toCommRingCatIso.isIso_hom
  change IsFinite ((Spec.map (CommRingCat.ofHom (lineToChart p).toRingHom)) ≫
    Spec.map (CommRingCat.ofHom reciprocalLineEquiv.toRingHom))
  exact MorphismProperty.IsStableUnderComposition.comp_mem (P := @IsFinite) _ _
    ‹IsFinite (Spec.map (CommRingCat.ofHom (lineToChart p).toRingHom))›
    (inferInstance : IsFinite (Spec.map (CommRingCat.ofHom reciprocalLineEquiv.toRingHom)))
/-- Map to the projective line by the reciprocal modular invariant. -/
abbrev toProjectiveLine (p : ℕ) :=
  polynomialMap p ≫ ProjectiveLine.affineChart BaseRing
private theorem toProjectiveLine_structureMap (p : ℕ) :
    toProjectiveLine p ≫ ProjectiveLine.structureMap BaseRing = (chart p).hom := by
  rw [Category.assoc, ProjectiveLine.affineChart_structureMap]
  change (Spec.map _ ≫ Spec.map _) ≫ Spec.map _ = Spec.map _
  rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact congrArg (lineToChart p) (reciprocalLineEquiv.commutes r)
variable (p : ℕ) [Fact p.Prime]
local instance : IsProper (ProjectiveLine.structureMap BaseRing) := ProjectiveLine.proper_structureMap _
local instance : IsOpenImmersion (ProjectiveLine.affineChart BaseRing) :=
  ProjectiveLine.openImmersion_affineChart _
local instance : IsFinite (polynomialMap p) := finite_polynomialMap p
local instance : QuasiCompact (toProjectiveLine p) := by
  have : QuasiCompact ((toProjectiveLine p) ≫ ProjectiveLine.structureMap BaseRing) := by
    rw [toProjectiveLine_structureMap]
    exact inferInstanceAs (QuasiCompact (Spec.map _))
  exact QuasiCompact.of_comp _ (ProjectiveLine.structureMap BaseRing)
/-- The relative normalization in the prime-level chart. -/
abbrev curve : Over base :=
  Over.mk ((toProjectiveLine p).fromNormalization ≫ ProjectiveLine.structureMap BaseRing)
/-- The affine chart as a dense open in the relative normalization. -/
def inclusion : chart p ⟶ curve p :=
  Over.homMk (toProjectiveLine p).toNormalization (by
    change (toProjectiveLine p).toNormalization ≫
      (toProjectiveLine p).fromNormalization ≫ ProjectiveLine.structureMap BaseRing = _
    rw [Scheme.Hom.toNormalization_fromNormalization_assoc, toProjectiveLine_structureMap])
theorem openImmersion_inclusion : IsOpenImmersion (inclusion p).left :=
  inferInstanceAs (IsOpenImmersion (toProjectiveLine p).toNormalization)
theorem dominant_inclusion : IsDominant (inclusion p).left :=
  inferInstanceAs (IsDominant (toProjectiveLine p).toNormalization)
theorem integral_curve : IsIntegral (curve p).left := by
  have : IsIntegral (chart p).left := inferInstanceAs (IsIntegral (Spec (.of (chartAlgebra p))))
  exact inferInstanceAs (IsIntegral (toProjectiveLine p).normalization)
theorem separated_curve : IsSeparated (curve p).hom :=
  inferInstanceAs (IsSeparated ((toProjectiveLine p).fromNormalization ≫ ProjectiveLine.structureMap BaseRing))
theorem universallyClosed_curve : UniversallyClosed (curve p).hom :=
  inferInstanceAs (UniversallyClosed ((toProjectiveLine p).fromNormalization ≫ ProjectiveLine.structureMap BaseRing))
end
end Submission.Lib.PrimeChartCompactification.ChartModel
