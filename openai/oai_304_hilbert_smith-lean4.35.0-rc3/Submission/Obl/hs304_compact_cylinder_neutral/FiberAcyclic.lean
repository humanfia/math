import Submission.Obl.hs304_compact_cylinder_neutral.FiberStalk
import Submission.Obl.hs304_compact_cylinder_neutral.CompactRestriction
import Submission.Obl.hs304_compact_cylinder_neutral.CompactCohomology
import Submission.Lib.HS304DerivedSheaves.SheafAdjunction
import Submission.Lib.HS304DerivedSheaves.DerivedAcyclicComposition

/-! Acyclicity for proper direct image is local on compact fibres. This
allows inverse-image complexes to compute a proper derived direct image
even when their terms are not compact-extending on the whole source. -/

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {W Y : TopCat.{0}} [T2Space W]

/-- The restriction to every fibre extends sections near its compact subsets. -/
def HasCompactFiberExtension (f : W ⟶ Y)
    (F : TopCat.Sheaf (ModuleCat.{0} K) W) : Prop :=
  ∀ y : Y, HasCompactSectionExtension
    ((TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)).obj F)

theorem hasCompactFiberExtension_of_iso (f : W ⟶ Y)
    {F G : TopCat.Sheaf (ModuleCat.{0} K) W} (e : F ≅ G)
    (hF : HasCompactFiberExtension f F) : HasCompactFiberExtension f G :=
  fun y => hasCompactSectionExtension_of_iso
    ((TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)).mapIso e) (hF y)

theorem injective_hasCompactFiberExtension (f : W ⟶ Y)
    (F : TopCat.Sheaf (ModuleCat.{0} K) W) [Injective F] :
    HasCompactFiberExtension f F :=
  fun y => hasCompactSectionExtension_pullback_of_isInducing (fiberInclusion f y)
    (fiberInclusion_isInducing f y) F (injective_hasCompactSectionExtension F)

theorem hasCompactFiberExtension_biprod (f : W ⟶ Y)
    (F G : TopCat.Sheaf (ModuleCat.{0} K) W)
    (hF : HasCompactFiberExtension f F) (hG : HasCompactFiberExtension f G) :
    HasCompactFiberExtension f (F ⊞ G) := by
  intro y
  let P := TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)
  have : P.Additive := by dsimp only [P]; infer_instance
  have : PreservesBinaryBiproducts P := preservesBinaryBiproducts_of_preservesBiproducts P
  exact hasCompactSectionExtension_of_iso (P.mapBiprod F G).symm
    (hasCompactSectionExtension_biprod _ _ (hF y) (hG y))

theorem hasCompactFiberExtension_of_shortExact (f : W ⟶ Y)
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} K) W)) (hS : S.ShortExact)
    (h₁ : HasCompactFiberExtension f S.X₁) (h₂ : HasCompactFiberExtension f S.X₂) :
    HasCompactFiberExtension f S.X₃ := by
  intro y
  exact hasCompactSectionExtension_of_shortExact
    (S.map (TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)))
    (hS.map_of_exact _) (h₁ y) (h₂ y)

/-- Inverse image of an injective has compact extension on each fibre if
the map restricted to that fibre is inducing. This condition holds on a
cartesian base-change square. -/
theorem hasCompactFiberExtension_pullback
    {Z : TopCat.{0}} [T2Space Z] (f : W ⟶ Y) (u : W ⟶ Z)
    (hu : ∀ y : Y, Topology.IsInducing (fiberInclusion f y ≫ u))
    (I : TopCat.Sheaf (ModuleCat.{0} K) Z) [Injective I] :
    HasCompactFiberExtension f ((TopCat.Sheaf.pullback (ModuleCat.{0} K) u).obj I) := by
  intro y
  exact hasCompactSectionExtension_of_iso ((pullbackCompIso K (fiberInclusion f y) u).app I)
    (hasCompactSectionExtension_pullback_of_isInducing (fiberInclusion f y ≫ u)
      (hu y) I (injective_hasCompactSectionExtension I))

/-- Proper direct image preserves a short exact sequence when its kernel
is compact-extending on each compact fibre. -/
theorem closed_compact_pushforward_shortExact_of_fiberExtension
    (f : W ⟶ Y) (hf : IsClosedMap f)
    (hK : ∀ y : Y, IsCompact (f ⁻¹' {y}))
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} K) W)) (hS : S.ShortExact)
    (hker : HasCompactFiberExtension f S.X₁) :
    (S.map (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f)).ShortExact := by
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} K) f
  have : Epi (P.map S.g) := by
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
    rw [TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks]
    intro y t
    have : CompactSpace (fiberSpace f y) := isCompact_iff_compactSpace.mp (hK y)
    let R := TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)
    have hΓ := compact_globalSections_shortExact (S.map R) (hS.map_of_exact R) (hker y)
    obtain ⟨s, hs⟩ := (ModuleCat.epi_iff_surjective
      ((moduleSheafGlobalSections (K := K) (fiberSpace f y)).map (R.map S.g))).mp hΓ.epi_g
        (stalkToFiber f y S.X₃ t)
    obtain ⟨a, ha⟩ := (stalkToFiber_bijective f hf hK y S.X₂).2 s
    refine ⟨a, (stalkToFiber_bijective f hf hK y S.X₃).1 ?_⟩
    have hn := congrArg (fun b => b a) ((stalkToFiberNat f y).naturality S.g)
    change stalkToFiber f y S.X₃ ((sheafStalk (K := K) y).map (P.map S.g) a) =
      (moduleSheafGlobalSections (K := K) (fiberSpace f y)).map (R.map S.g)
        (stalkToFiber f y S.X₂ a) at hn
    exact hn.trans (by rw [ha]; exact hs)
  have hleft := (((Functor.preservesFiniteLimits_tfae P).out 2 4 rfl rfl).mpr
    (inferInstance : PreservesFiniteLimits P)) S ⟨hS.exact, hS.mono_f⟩
  exact
    { exact := hleft.1
      mono_f := hleft.2
      epi_g := by change Epi (P.map S.g); infer_instance }

variable [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) W)]
  [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Y)]

/-- A complex of sheaves compact-extending on each fibre computes the
actual proper derived direct image termwise. -/
theorem closed_compact_rightDerivedFunctorPlusUnit_isIso_of_fiberExtension
    (f : W ⟶ Y) (hf : IsClosedMap f)
    (hK : ∀ y : Y, IsCompact (f ⁻¹' {y}))
    (L : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{0} K) W))
    (hL : ∀ n : ℤ, HasCompactFiberExtension f (L.obj.X n)) :
    IsIso ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).rightDerivedFunctorPlusUnit.app L) := by
  apply rightDerivedFunctorPlusUnit_isIso_of_extensionClass
    (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f) (HasCompactFiberExtension f)
    (fun e h => hasCompactFiberExtension_of_iso f e h)
    (fun A hA => @injective_hasCompactFiberExtension K _ W Y _ f A hA)
    (fun A B hA hB => hasCompactFiberExtension_biprod f A B hA hB)
    (fun S hS h₁ h₂ => hasCompactFiberExtension_of_shortExact f S hS h₁ h₂)
    (fun S hS h₁ => closed_compact_pushforward_shortExact_of_fiberExtension f hf hK S hS h₁)
    L hL

/-- The actual derived inverse image can be followed by a proper derived
direct image, using injectives in the original space, when inverse image
is inducing on each of the proper map's fibres. -/
def derivedPullbackPushforwardIsoOfFiberInducing
    {Z : TopCat.{0}} [T2Space Z]
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Z)]
    (f : W ⟶ Y) (hf : IsClosedMap f)
    (hK : ∀ y : Y, IsCompact (f ⁻¹' {y})) (u : W ⟶ Z)
    (hu : ∀ y : Y, Topology.IsInducing (fiberInclusion f y ≫ u)) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} K) u ⋙
      TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).rightDerivedFunctorPlus ≅
      derivedPullback (R := K) u ⋙ derivedPushforward (R := K) f := by
  apply derivedCompositionIsoOfAcyclic
  intro L
  apply closed_compact_rightDerivedFunctorPlusUnit_isIso_of_fiberExtension f hf hK
  intro n
  change HasCompactFiberExtension f
    ((TopCat.Sheaf.pullback (ModuleCat.{0} K) u).obj
      ((InjectiveObject.ι _).obj (L.obj.X n)))
  exact hasCompactFiberExtension_pullback f u hu _

end
end Submission.Obl.hs304_compact_cylinder_neutral
