import Submission.Obl.hs304_compact_character_class_covariance.NeighborhoodGhosts
import Submission.Obl.hs304_compact_character_class_covariance.MappedProjectors

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_proper_germ_quotient_identity
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance projectorComparisonDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance projectorComparisonTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance projectorComparisonLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The supplied germ lift has one actual support roof whose denominator
is invertible on the same representing neighborhood. -/
theorem germHom_strongRoof {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X : TestSpace) (U : Opens X.top) (Q : LocalizedTheory T X U)
    [hs : (supportIn T X U).IsTriangulated] (G : Q.Germs)
    (b : X.top) (hb : b ∈ U) (A B : TestCategory X.top)
    (f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B) :
    ∃ (V : TestSpace) (l : C(V.top, (puncture X b).top)) (hl : Topology.IsOpenEmbedding l),
      (U : Set X.top)ᶜ ⊆ Set.range ((punctureInclusion X b).comp l) ∧
      ∃ (M : TestCategory X.top) (s : M ⟶ A) (t : M ⟶ B),
        (supportIn T X U).trW s ∧
        IsIso ((T.localTheory.restrict (puncture X b) V l hl).functor.map
          ((coreRestriction T X b).map s)) ∧
        (T.localTheory.restrict (puncture X b) V l hl).functor.map
          ((coreRestriction T X b).map t) =
            (T.localTheory.restrict (puncture X b) V l hl).functor.map
              ((coreRestriction T X b).map s) ≫
                (T.localTheory.restrict (puncture X b) V l hl).functor.map f ∧
        Q.projection.functor.map s ≫ G.hom b hb A B f = Q.projection.functor.map t := by
  letI := Q.projection.additive
  letI := projection_isLocalization_openSupport T X U Q
  have hcover : (Set.range (openTestInclusion X U))ᶜ ⊆ Set.range (punctureInclusion X b) := by
    rw [range_openTestInclusion]
    intro x hx
    have hxb : x ≠ b := fun h => hx (h ▸ hb)
    exact ⟨⟨x, hxb⟩, rfl⟩
  obtain ⟨V, l, hl, hV, M, s, t, hsOpen, hsLocal, ht⟩ :=
    (hT X (openTestSpace X U) (openTestInclusion X U)
      (openTestInclusion_isOpenEmbedding X U) (puncture X b) (punctureInclusion X b)
      (punctureInclusion_open X b) hcover).1 A B f
  haveI : IsIso (Q.projection.functor.map s) := Localization.inverts Q.projection.functor
    (openSupport X (openTestSpace X U) (openTestInclusion X U)).trW s hsOpen
  let q := inv (Q.projection.functor.map s) ≫ Q.projection.functor.map t
  have hsSupport : (supportIn T X U).trW s := by
    rw [supportIn_eq_openSupport T X U]
    exact hsOpen
  have hq : Q.HasGerm b f q := by
    refine ⟨M, s, t, hsSupport, inferInstance, rfl, V, l, hl, ?_, ?_⟩
    · simpa only [range_openTestInclusion] using hV
    · rw [(T.localTheory.restrict (puncture X b) V l hl).functor.map_comp]
      exact ht.symm
  have hqeq := G.unique b hb A B f q hq
  refine ⟨V, l, hl, ?_, M, s, t, hsSupport, hsLocal, ht, ?_⟩
  · simpa only [range_openTestInclusion] using hV
  rw [← hqeq]
  simp only [q, IsIso.hom_inv_id_assoc]

/-- The supplied germ lift has a representative in the accepted GermRep
calculus, retaining the locally invertible denominator. -/
theorem germHom_germRep {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X : TestSpace) (U : Opens X.top) (Q : LocalizedTheory T X U)
    [hs : (supportIn T X U).IsTriangulated] (G : Q.Germs)
    (b : X.top) (hb : b ∈ U) (A B : TestCategory X.top)
    (f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B) :
    GermRep T X (openTestSpace X U) (openTestInclusion X U)
      (puncture X b) (punctureInclusion X b) (punctureInclusion_open X b)
      Q.projection.functor (G.hom b hb A B f) f := by
  obtain ⟨V, l, hl, hV, M, s, t, hsSupport, hsLocal, ht, hq⟩ :=
    germHom_strongRoof T hT X U Q G b hb A B f
  letI := projection_isLocalization T X U Q
  haveI : IsIso (Q.projection.functor.map s) :=
    Localization.inverts Q.projection.functor (supportIn T X U).trW s hsSupport
  refine ⟨V, l, hl, ?_, M, s, t, inferInstance, hsLocal, ht, hq⟩
  simpa only [range_openTestInclusion] using hV

/-- Two quotient projector arrows represented on the same complement
neighborhood have equal exact native classes if their local cohomology maps agree. -/
theorem nativeProjectorClass_eq_of_neighborhood_representatives {j : ℕ} (T : Geometry j)
    (hT : GermLocalization T) (X : TestSpace) (U : Opens X.top)
    (Q : LocalizedTheory T X U) [hs : (supportIn T X U).IsTriangulated]
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hN : (U : Set X.top)ᶜ ⊆ Set.range k)
    (A : (T.duality X).Form) {Γ : Type*}
    (P P' : Submission.Lib.HS304CategoricalForms.SpectralProjectors
      (elementaryForm Q.duality (Q.projection.toDualityFunctor.mapForm A)) Γ)
    (E : Set Γ)
    (a a' : End (((T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X N k hk).functor).obj A.obj))
    (hq : GermRep T X (openTestSpace X U) (openTestInclusion X U) N k hk
      Q.projection.functor (P.projector E) a)
    (hq' : GermRep T X (openTestSpace X U) (openTestInclusion X U) N k hk
      Q.projection.functor (P'.projector E) a')
    (ha : ∀ r : ℤ, (localInclusion (T.localData N) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) r).map a =
        (localInclusion (T.localData N) ⋙
          DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) r).map a') :
    nativeProjectorClass Q.duality (Q.projection.toDualityFunctor.mapForm A) P E =
      nativeProjectorClass Q.duality (Q.projection.toDualityFunctor.mapForm A) P' E := by
  letI := Q.projection.additive
  have hN' : (Set.range (openTestInclusion X U))ᶜ ⊆ Set.range k := by
    simpa only [range_openTestInclusion] using hN
  have hdiff := NeighborhoodRoofs.sub T hT X (openTestSpace X U) (openTestInclusion X U)
    (openTestInclusion_isOpenEmbedding X U) N k hk hN' Q.projection.functor
    (projection_isLocalization_openSupport T X U Q) hq hq'
  apply nativeProjectorClass_eq_of_neighborhood_cohomology T hT X U Q N k hk hN A P P' E
    (a - a') hdiff
  intro r
  let F := localInclusion (T.localData N) ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) r
  change F.map (a - a') = 0
  have h : F.map a = F.map a' := ha r
  rw [F.map_sub, h, sub_self]

end
end Submission.Obl.hs304_compact_character_class_covariance
