-- Adapted from: here:o028
import Submission.Lib.HS304TestTopology.OpenRestriction

/-!
# Ordinary sheaf direct image over an open base region

Open restriction commutes with ordinary direct image for every module
sheaf. The comparison is induced by equality of the actual section opens;
it requires neither properness nor a condition on the fibers.
-/

namespace Submission.Lib.HS304TestTopology

open CategoryTheory TopologicalSpace Topology Opposite Set

/-- The two opens of the source that compute an ordinary open base-change
comparison are the same open set. -/
theorem openBaseChange_sectionOpens {X Y : TopCat.{0}} (q : X ⟶ Y)
    (U : Opens Y) (O : Opens U) :
    (Opens.map q).obj ((openInclusion_isOpenEmbedding U).functor.obj O) =
      (openInclusion_isOpenEmbedding ((Opens.map q).obj U)).functor.obj
        ((Opens.map (restrictedProjection q U)).obj O) := by
  ext x
  change (∃ y : U, y ∈ O ∧ y.1 = q x) ↔
    ∃ z : q ⁻¹' (U : Set Y), restrictedProjection q U z ∈ O ∧ z.1 = x
  constructor
  · rintro ⟨y, hy, he⟩
    have hx : q x ∈ U := he ▸ y.2
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    change (⟨q x, hx⟩ : U) ∈ O
    exact (show y = (⟨q x, hx⟩ : U) from Subtype.ext he) ▸ hy
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨q z.1, z.2⟩, hz, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Open base change for actual ordinary module sheaves, as a natural
isomorphism of the actual sheaf functors. -/
noncomputable def pushforwardOpenRestrictionIso (R : Type) [Ring R]
    {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    TopCat.Sheaf.pushforward (ModuleCat.{0} R) q ⋙ coefficientRestriction R U ≅
      coefficientRestriction R ((Opens.map q).obj U) ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} R) (restrictedProjection q U) := by
  refine NatIso.ofComponents (fun F => ?_) ?_
  · let eta :
        ((coefficientRestriction R U).obj
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).obj F)).obj ≅
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) (restrictedProjection q U)).obj
          ((coefficientRestriction R ((Opens.map q).obj U)).obj F)).obj :=
      NatIso.ofComponents
        (fun O => F.obj.mapIso (eqToIso
          (congrArg op (openBaseChange_sectionOpens q U O.unop)))) (by
            intro O P i
            change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
            rw [← F.obj.map_comp, ← F.obj.map_comp]
            congr 1)
    exact (fullyFaithfulSheafToPresheaf
      (Opens.grothendieckTopology (TopCat.of U)) (ModuleCat.{0} R)).preimageIso eta
  · intro F G f
    apply (TopCat.Sheaf.forget (ModuleCat.{0} R) (TopCat.of U)).map_injective
    apply NatTrans.ext
    funext O
    exact (f.hom.naturality _).symm

end Submission.Lib.HS304TestTopology
