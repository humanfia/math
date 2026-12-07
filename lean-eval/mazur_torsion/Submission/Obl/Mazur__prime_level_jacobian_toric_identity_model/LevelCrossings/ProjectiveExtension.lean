import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.PrincipalStalks
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ProjectiveCoordinates
import Submission.Obl.Mazur__prime_level_chart_compactification.ProjectiveCharts
import Submission.Lib.RationalCurveConstancy
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry CategoryTheory Polynomial
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Submission.Obl.Mazur__prime_level_chart_compactification
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (k : Type u) [Field k]
abbrev polynomialLine : Over (Spec (.of k)) := Over.mk (Spec.algebraMap k k[X])
abbrev projectiveLine : Over (Spec (.of k)) := Over.mk (structureMap k)
abbrev lineInclusion : polynomialLine k ⟶ projectiveLine k :=
  Over.homMk (affineChart k) (affineChart_structureMap k)
local instance integralLine : IsIntegral (Proj (grading k)) := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
set_option maxHeartbeats 600000 in
private theorem projective_stalk (x : Proj (grading k)) (hx : x ∉ Set.range (lineInclusion k).left) :
    ValuationRing ((Proj (grading k)).presheaf.stalk x) := by
  let C := Proj (grading k)
  have : IsIntegral C := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
  let U := coordOpen k 0
  have hxU : x ∈ U := (mem_coordinate_open k x).resolve_right fun h ↦ hx ((range_affineChart k).symm ▸ h)
  let e := coordSectionsEquiv k (finiteLineEquiv k)
  have : IsPrincipalIdealRing Γ(C,U) := IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
  let := TopCat.Presheaf.algebra_section_stalk C.presheaf (⟨x,hxU⟩ : U)
  have := (coordAffine k 0).isLocalization_stalk ⟨x,hxU⟩
  have : IsPrincipalIdealRing (C.presheaf.stalk x) :=
    principal_localization (S := C.presheaf.stalk x) ((coordAffine k 0).primeIdealOf ⟨x,hxU⟩).asIdeal.primeCompl
  exact inferInstanceAs (ValuationRing (C.presheaf.stalk x))
/-- Every parameterized affine line in a proper target has a unique
extension to the full projective line. -/
theorem extend_line (Y : Over (Spec (.of k))) [IsProper Y.hom] :
    Function.Bijective (fun h : projectiveLine k ⟶ Y ↦ lineInclusion k ≫ h) := by
  have : IsIntegral (projectiveLine k).left := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
  have : IsOpenImmersion (lineInclusion k).left := openImmersion_affineChart k
  have : Nonempty (polynomialLine k).left := ⟨(⊥ : PrimeSpectrum k[X])⟩
  have : IsDominant (lineInclusion k).left :=
    ⟨(lineInclusion k).left.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  exact Submission.Lib.SmoothCurveExtension.restrict_bijective_of_valuationRing _ (projective_stalk k)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
