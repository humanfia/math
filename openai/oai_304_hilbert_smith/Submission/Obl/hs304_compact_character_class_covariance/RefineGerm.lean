import Submission.Obl.hs304_compact_character_class_covariance.Projection
import Submission.Obl.hs304_compact_character_class_covariance.Support

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance refineDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance refineTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance refineLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} {T : Geometry j} {X : TestSpace} {U V : Opens X.top}
  (Q : LocalizedTheory T X U) (R : LocalizedTheory T X V)
  [hQ : (supportIn T X U).IsTriangulated] [hR : (supportIn T X V).IsTriangulated]

/-- A localization roof still represents the same germ after enlarging the support open. -/
theorem hasGerm_refine (hUV : U ≤ V)
    (F : QuotientCategory T X U ⥤ QuotientCategory T X V)
    (σ : Q.projection.functor ⋙ F ≅ R.projection.functor)
    (b : X.top) {A B : TestCategory X.top}
    {f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B}
    {q : Q.projection.functor.obj A ⟶ Q.projection.functor.obj B}
    (hq : Q.HasGerm b f q) :
    R.HasGerm b f ((σ.app A).inv ≫ F.map q ≫ (σ.app B).hom) := by
  obtain ⟨M, s, t, hs, his, he, N, l, hl, hc, hg⟩ := hq
  letI := his
  letI := projection_isLocalization T X V R
  have hsR := ObjectProperty.trW_monotone (supportIn_mono T X hUV) s hs
  haveI : IsIso (R.projection.functor.map s) :=
    Localization.inverts R.projection.functor (supportIn T X V).trW s hsR
  have hq0 : Q.projection.functor.map s ≫ q = Q.projection.functor.map t := by
    rw [he, IsIso.hom_inv_id_assoc]
  refine ⟨M, s, t, hsR, inferInstance, ?_, N, l, hl, ?_, hg⟩
  · apply (cancel_epi (R.projection.functor.map s)).mp
    rw [IsIso.hom_inv_id_assoc]
    have hsn := σ.inv.naturality s
    change R.projection.functor.map s ≫ (σ.app A).inv =
      (σ.app M).inv ≫ F.map (Q.projection.functor.map s) at hsn
    have htn := σ.hom.naturality t
    change F.map (Q.projection.functor.map t) ≫ (σ.app B).hom =
      (σ.app M).hom ≫ R.projection.functor.map t at htn
    rw [reassoc_of% hsn, ← F.map_comp_assoc, hq0, htn, Iso.inv_hom_id_assoc]
  · intro x hx
    apply hc
    exact fun hxU => hx (hUV hxU)

/-- The germ homomorphisms commute with the actual quotient-refinement functor. -/
theorem germHom_refine (hUV : U ≤ V)
    (F : QuotientCategory T X U ⥤ QuotientCategory T X V)
    (σ : Q.projection.functor ⋙ F ≅ R.projection.functor)
    (G : Q.Germs) (H : R.Germs) (b : X.top) (hb : b ∈ U)
    (A B : TestCategory X.top)
    (f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B) :
    F.map (G.hom b hb A B f) ≫ (σ.app B).hom =
      (σ.app A).hom ≫ H.hom b (hUV hb) A B f := by
  have h := H.unique b (hUV hb) A B f _
    (hasGerm_refine Q R hUV F σ b (G.represents b hb A B f))
  rw [← h]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end
end Submission.Obl.hs304_compact_character_class_covariance
