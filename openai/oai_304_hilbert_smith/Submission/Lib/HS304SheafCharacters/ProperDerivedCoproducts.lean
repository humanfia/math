-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.ProperCompactDerived
import Submission.Lib.HS304SheafCharacters.ProperCoproducts
import Submission.Lib.HS304SheafCharacters.DerivedClassCoproducts

/-!
# Proper total direct image commutes with uniformly bounded coproducts

Compact section extension supplies a coproduct-stable acyclic class.
Uniform injective models then give the actual bounded below derived
direct-image coproduct comparison.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

attribute [local instance] Submission.Lib.HS304CoefficientSheaf.modulePushforward_additive

noncomputable section

open CategoryTheory CategoryTheory.Limits

variable {K : Type} [Field K] {X Y : TopCat.{0}} [T2Space X]
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) X)]
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Y)]
    {ι : Type}

/-- Actual proper derived direct image preserves any coproduct whose
summands have one common cohomological lower bound. -/
theorem closed_compact_rightDerivedFunctorPlus_preservesCoproduct
    (q : X ⟶ Y) (hq : IsClosedMap q)
    (hK : ∀ y : Y, IsCompact (q ⁻¹' {y}))
    (A : ι → DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X))
    (b : ℤ) (hA : ∀ i, (A i).IsGE b) :
    PreservesColimit (Discrete.functor A)
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).rightDerivedFunctorPlus := by
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} K) q
  have : PreservesColimitsOfShape (Discrete ι) P :=
    closed_compact_pushforward_preservesCoproducts q hq hK
  apply rightDerivedFunctorPlus_preserves_uniformCoproduct P HasCompactSectionExtension
    (fun e h => hasCompactSectionExtension_of_iso e h)
    (fun F hF => @injective_hasCompactSectionExtension K _ X F hF)
    (fun F G hF hG => hasCompactSectionExtension_biprod F G hF hG)
    (fun S hS h₁ h₂ => hasCompactSectionExtension_of_shortExact S hS h₁ h₂)
    (fun S hS h₁ => closed_compact_pushforward_shortExact q hq hK S hS h₁)
    (fun F hF => hasCompactSectionExtension_coproduct F hF) A b hA

/-- In particular, proper derived direct image commutes with arbitrary
coproducts of the canonical degree-zero generators. -/
theorem closed_compact_rightDerivedFunctorPlus_preserves_singleCoproduct
    (q : X ⟶ Y) (hq : IsClosedMap q)
    (hK : ∀ y : Y, IsCompact (q ⁻¹' {y}))
    (F : ι → TopCat.Sheaf (ModuleCat.{0} K) X) :
    PreservesColimit (Discrete.functor (fun i =>
      (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) 0).obj (F i)))
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).rightDerivedFunctorPlus :=
  closed_compact_rightDerivedFunctorPlus_preservesCoproduct q hq hK _ 0 (fun _ => inferInstance)

end

end Submission.Lib.HS304SheafCharacters
