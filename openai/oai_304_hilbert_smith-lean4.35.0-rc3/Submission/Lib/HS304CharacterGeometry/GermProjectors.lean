-- Adapted from: here:o166
import Submission.Lib.HS304CharacterGeometry.Localization

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

namespace Submission.Lib.HS304CharacterGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

namespace LocalizedTheory.Germs

variable {j : ℕ} {T : Geometry j} {X : TestSpace} {U : Opens X.top}
  (L : LocalizedTheory T X U) [hs : (supportIn T X U).IsTriangulated] (G : L.Germs)

/-- Boolean projector identities pass through the concrete germ homomorphisms. -/
def mapProjectors (b : X.top) (hb : b ∈ U) (A : (T.duality X).Form) {Γ : Type*}
    (P : HS304CategoricalForms.SpectralProjectors
      (elementaryForm (T.localTheory.duality (puncture X b)) (restrictedForm T X b A)) Γ) :
    HS304CategoricalForms.SpectralProjectors
      (elementaryForm L.duality (L.projection.toDualityFunctor.mapForm A)) Γ := by
  let e : Set Γ → ((coreRestriction T X b).obj A.obj ⟶ (coreRestriction T X b).obj A.obj) :=
    fun E => P.projector E
  have he (E : Set Γ) : e E ≫ e E = e E := P.idempotent E
  have hself (E : Set Γ) :
      (elementaryForm (T.localTheory.duality (puncture X b)) (restrictedForm T X b A)).SelfAdjoint
        (e E) := P.selfAdjoint E
  refine {
    projector := fun E => G.hom b hb A.obj A.obj (e E)
    idempotent := fun E => (G.composition b hb A.obj A.obj A.obj (e E) (e E)).symm.trans
      (congrArg (G.hom b hb A.obj A.obj) (he E))
    selfAdjoint := fun E => G.selfAdjoint b hb A (e E) (hself E)
    empty := ?_
    univ := ?_
    union := ?_
    orthogonal := ?_ }
  · have h0 : e ∅ = 0 := P.empty
    exact (congrArg (G.hom b hb A.obj A.obj) h0).trans (map_zero _)
  · have h1 : e Set.univ = 𝟙 _ := P.univ
    exact (congrArg (G.hom b hb A.obj A.obj) h1).trans (G.identity b hb A.obj)
  · intro E F hEF
    have hu : e (E ∪ F) = e E + e F := P.union E F hEF
    exact (congrArg (G.hom b hb A.obj A.obj) hu).trans
      ((G.hom b hb A.obj A.obj).map_add (e E) (e F))
  · intro E F hEF
    have ho : e E ≫ e F = 0 := P.orthogonal E F hEF
    exact (G.composition b hb A.obj A.obj A.obj (e E) (e F)).symm.trans
      ((congrArg (G.hom b hb A.obj A.obj) ho).trans (map_zero _))

end LocalizedTheory.Germs

end
end Submission.Lib.HS304CharacterGeometry
