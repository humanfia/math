import Submission.Lib.FinitaryPresentationTools
import Submission.Obl.dsol_gen_free_resolution.FreeCover
import Submission.Seed.LeanCondensed.Projects.LightSolidFilteredScaffold

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Submission.Obl.dsol_m_cw_extension_from_finite

open CategoryTheory Limits Opposite
open Submission.Lib.FinitaryPresentation Submission.Lib.FinitaryPresentationTools
open Submission.Obl.dsol_gen_free_resolution
open LightCondensed.LightSolidFilteredScaffold

local instance : HasColimitsOfSize.{0,0} LightCondAb := Sheaf.instHasColimitsOfSize

local instance : HasCoproducts.{0} LightCondAb :=
  fun J => HasColimitsOfSize.has_colimits_of_shape (Discrete J)

abbrev smallPresentationGenerator (i : TestObject) : LightCondAb :=
  (LightCondensed.free ℤ).obj (testObject i).toCondensed

abbrev smallPresentationSections (i : TestObject) : LightCondAb ⥤ Type :=
  lightCondAbPoints (testObject i) ⋙ forget (ModuleCat ℤ)

/-- The small section functors are corepresented by free light profinite objects. -/
def smallPresentationCorepresentable (i : TestObject) :
    (smallPresentationSections i).CorepresentableBy (smallPresentationGenerator i) where
  homEquiv := freeYonedaEquiv (testObject i) _
  homEquiv_comp g f := freeYonedaEquiv_comp (testObject i) f g

/-- The natural small free cover, using the accepted general generator construction. -/
abbrev smallFreeCover : LightCondAb ⥤ LightCondAb :=
  generatorCover smallPresentationGenerator smallPresentationSections

def smallFreeCoverπ : smallFreeCover ⟶ 𝟭 LightCondAb :=
  generatorCoverπ smallPresentationGenerator smallPresentationSections
    smallPresentationCorepresentable

theorem smallFreeCoverπ_epi (M : LightCondAb) : Epi (smallFreeCoverπ.app M) := by
  apply generatorCoverπ_epi _ _ smallPresentationCorepresentable _ M
  intro X Y f g h
  have := freeCoverπ_epi X
  apply (cancel_epi (freeCoverπ X)).mp
  apply Sigma.hom_ext
  intro j
  dsimp only [freeCoverπ]
  simpa only [Sigma.ι_comp_desc_assoc] using
    h j.1 ((freeYonedaEquiv (testObject j.1) X).symm j.2)

local instance (M : LightCondAb) : Epi (smallFreeCoverπ.app M) := smallFreeCoverπ_epi M

/-- Sections on the site commute with small filtered colimits. -/
theorem smallPresentationSections_preservesFilteredColimits (i : TestObject) :
    PreservesFilteredColimitsOfSize.{0,0} (smallPresentationSections i) := by
  have := lightCondAbPoints_preservesFilteredColimits (testObject i)
  infer_instance

theorem smallFreeCover_preservesFilteredColimits :
    PreservesFilteredColimitsOfSize.{0,0} smallFreeCover :=
  generatorCover_preservesFilteredColimits _ _ smallPresentationCorepresentable
    smallPresentationSections_preservesFilteredColimits

/-- Flattening the iterated coproduct identifies it with the accepted small free cover. -/
def smallFreeCoverIso (M : LightCondAb) : smallFreeCover.obj M ≅ freeCover M :=
  sigmaSigmaIso (fun i : TestObject => (smallPresentationSections i).obj M)
    (fun i _ => smallPresentationGenerator i)

theorem smallFreeCover_freeCoproduct (M : LightCondAb) : FreeCoproduct (smallFreeCover.obj M) :=
  (freeCover_freeCoproduct M).of_iso (smallFreeCoverIso M).symm

/-- The relations in the natural free presentation. -/
abbrev smallFreeRelations : LightCondAb ⥤ LightCondAb := kernel smallFreeCoverπ

theorem smallFreeRelations_preservesFilteredColimits :
    PreservesFilteredColimitsOfSize.{0,0} smallFreeRelations := by
  have := smallFreeCover_preservesFilteredColimits
  exact functorKernel_preservesFilteredColimits smallFreeCoverπ

end Submission.Obl.dsol_m_cw_extension_from_finite
