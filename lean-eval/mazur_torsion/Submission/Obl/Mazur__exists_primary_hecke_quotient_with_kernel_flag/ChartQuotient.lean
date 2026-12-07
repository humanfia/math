import Submission.Lib.CuspidalTorsion
import Submission.Lib.SmoothCurveExtension.CurveExtension
import Submission.Lib.SmoothCurveExtension.CurveStalk
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open AlgebraicGeometry CategoryTheory MonObj CartesianMonoidalCategory
open Submission.Lib.PointedAlbanese Submission.Lib.CuspidalTorsion
open Submission.Lib.SmoothCurveExtension Submission.Lib.GeometricDivisors
universe u
variable {k : Type u} [Field k]
variable {U C : Over (Spec (.of k))}
/-- Removing points from a smooth integral curve preserves its pointed Albanese
property for maps into abelian varieties. -/
theorem isAlbanese_on_open [PerfectField k] (c : Over.mk (𝟙 (Spec (.of k))) ⟶ U) (i : U ⟶ C)
    [IsOpenImmersion i.left] [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]
    {J : AbelianScheme (Spec (.of k))} (a : C ⟶ J.group.X)
    (ha : IsAlbanese (c ≫ i) J a) : IsAlbanese c J (i ≫ a) := by
  have : Nonempty U.left := ⟨c.left (IsLocalRing.closedPoint k)⟩
  have : IsDominant i.left :=
    ⟨i.left.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  refine ⟨(Category.assoc c i a).symm.trans ha.1, ?_⟩
  intro B f hf
  have := B.proper
  obtain ⟨g, hg⟩ := (restrict_bijective_of_valuationRing (B := B.group.X) i
    (fun x _ ↦ valuationRing_stalk_of_smooth_curve C.hom x)).2 f
  change i ≫ g = f at hg
  obtain ⟨h, ⟨hh, he⟩, hu⟩ := ha.2 B g (by rw [Category.assoc, hg]; exact hf)
  refine ⟨h, ⟨hh, by rw [Category.assoc, he, hg]⟩, ?_⟩
  rintro h' ⟨hh', he'⟩
  refine hu h' ⟨hh', restrict_injective i ?_⟩
  simpa only [Category.assoc, hg] using he'
/-- Simplicity turns the homomorphism induced by a nonconstant pointed map
from the Albanese source into a surjection. -/
theorem simple_quotient_of_chart (c : Over.mk (𝟙 (Spec (.of k))) ⟶ U)
    {J B : AbelianScheme (Spec (.of k))} (a : U ⟶ J.group.X) (ha : IsAlbanese c J a)
    (f : U ⟶ B.group.X) (hf : c ≫ f = η[B.group.X]) (hn : f ≠ 1) (hs : IsSimple B) :
    ∃ h : J.group ⟶ B.group, a ≫ h.hom.hom = f ∧ Surjective h.hom.hom.left := by
  obtain ⟨t, ⟨ht, he⟩, _⟩ := ha.2 B f hf
  let h : J.group ⟶ B.group := Grp.homMk t
  refine ⟨h, he, hs.2 J h ?_⟩
  intro e
  change t = 1 at e
  exact hn (he.symm.trans (e ▸ comp_one a))
/-- The pointedness hypothesis in the frozen statement gives pointedness at
the actual section, whose domain is the terminal object over the new base. -/
theorem pointed_pullSection {S T : Scheme.{u}} (b : T ⟶ S) {V : Over S}
    (c : Over.mk (𝟙 S) ⟶ V) {B : AbelianScheme T} (f : (Over.pullback b).obj V ⟶ B.group.X)
    (hf : (Over.pullback b).map c ≫ f = 1) : pullSection b c ≫ f = η[B.group.X] := by
  change (_ ≫ (Over.pullback b).map c) ≫ f = _
  rw [Category.assoc, hf, comp_one, one_eq_one]
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
