import Submission.Obl.Mazur__hecke_translate_unramified_stalk.QuotientTranslate
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.FiberQuotientExpansion
import Submission.Obl.Mazur__prime_level_chart_compactification
import Submission.Obl.Mazur__prime_level_chart_albanese.Compactification
import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory Limits MonObj IsLocalRing
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.CuspTangent
open Submission.Lib.GeometricDivisors Submission.Lib.AbelSumDetection.SpecialChart
open Submission.Obl.Mazur__prime_level_chart_albanese
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
theorem extend_chart_albanese {p : ℕ} {C : Over base}
    [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] [GeometricallyIntegral C.hom]
    (j : chart p ⟶ C) [IsOpenImmersion j.left]
    (J : AbelianScheme base) (a : chart p ⟶ J.group.X) (ha : IsAlbanese (infinity p) J a) :
    ∃ b : C ⟶ J.group.X, j ≫ b = a ∧ IsAlbanese (infinity p ≫ j) J b := by
  have hr (B : AbelianScheme base) := restriction_from_compactification j B
    (Submission.Mazur.abelian_scheme_neron_extension_for_curves_at_five C
      inferInstance inferInstance inferInstance B)
  obtain ⟨b, hb⟩ := (hr J).surjective a
  change j ≫ b = a at hb
  refine ⟨b, hb, by simpa only [Category.assoc, hb] using ha.1, ?_⟩
  intro B g hg
  obtain ⟨f, ⟨hf, hfac⟩, hu⟩ := ha.2 B (j ≫ g) (by rwa [← Category.assoc])
  refine ⟨f, ⟨hf, (hr B).injective ?_⟩, ?_⟩
  · rwa [← Category.assoc, hb]
  · rintro f' ⟨hf', he⟩
    exact hu f' ⟨hf', by rw [← hb, Category.assoc, he]⟩
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
