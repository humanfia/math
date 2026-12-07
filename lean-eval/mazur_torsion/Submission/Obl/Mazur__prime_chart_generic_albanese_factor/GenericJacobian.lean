import Submission.Lib.ModularCuspChart
import Submission.Obl.Mazur__prime_chart_generic_albanese_factor.Model
import Submission.Obl.Mazur__prime_chart_generic_albanese_factor.Restriction
namespace Submission.Obl.Mazur__prime_chart_generic_albanese_factor
open AlgebraicGeometry CategoryTheory MonObj CartesianMonoidalCategory
open Lib.ModularCuspChart Lib.PointedAlbanese Lib.GeometricDivisors
noncomputable section
private abbrev generic := Spec.map (CommRingCat.ofHom (algebraMap BaseRing ℚ))
/-- Extend the generic Abel map of the compactification to the integral curve,
then restrict it to the open chart and apply the integral universal property. -/
theorem factor_of_generic_jacobian {U C : Over base}
    (i : U ⟶ C) [IsOpenImmersion i.left]
    [SmoothOfRelativeDimension 1 C.hom] [GeometricallyIntegral C.hom]
    (c : Section U) {J : AbelianScheme base} {a : U ⟶ J.group.X} (ha : IsAlbanese c J a)
    (P : AbelianScheme base)
    (u : (Over.pullback generic).obj C ⟶ (baseChange generic P).group.X)
    (hu : IsAlbanese (pullSection generic (c ≫ i)) (baseChange generic P) u)
    (extend : Function.Surjective (fun b : C ⟶ P.group.X => (Over.pullback generic).map b))
    (B : AbelianScheme (Spec (.of ℚ))) (f : (Over.pullback generic).obj U ⟶ B.group.X)
    (hf : (Over.pullback generic).map c ≫ f = toUnit _ ≫ η[B.group.X]) :
    ∃ h : (Over.pullback generic).mapGrp.obj J.group ⟶ B.group,
      (Over.pullback generic).map a ≫ h.hom.hom = f := by
  have := B.proper
  obtain ⟨g, hg⟩ := (generic_restriction_bijective generic i c B.group.X).surjective f
  obtain ⟨b, hb⟩ := extend u
  change (Over.pullback generic).map b = u at hb
  have hgen : IsAlbanese (pullSection generic (c ≫ i)) (baseChange generic P)
      ((Over.pullback generic).map b) := hb.symm ▸ hu
  have : IsSchemeTheoreticallyDominant generic :=
    Lib.GroupHomExtension.generic_point_schematically_dense BaseRing ℚ
  have hpoint := pointed_of_base_change generic (c ≫ i) P b hgen.1
  exact factor_of_compactification generic i ha P b hpoint hgen B f hf g hg
end
end Submission.Obl.Mazur__prime_chart_generic_albanese_factor
