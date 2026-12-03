import Submission.Obl.hs304_verdier_core_stability.Excision
import Submission.Lib.HS304DerivedSheaves.SheafComposition

set_option autoImplicit false

/-!
# Mayer-Vietoris for the constant sheaf of a closed cover

If `Y = A ∪ B` with `A`, `B` closed, the actual degree-zero constant complex of
`Y` lies in every triangulated, isomorphism-closed property containing the
derived direct images of the constants of `A`, of `B` and of `A ∩ B`.
-/

namespace Submission.Obl.hs304_verdier_core_stability

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters

noncomputable section

local instance closedCoverDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance closedCoverPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where
  map_add := by intros; rfl

/-- Degree-zero complexes of real sheaves. -/
abbrev single0 (X : TopCat.{0}) : RealSheaf X ⥤ Ambient X :=
  DerivedCategory.Plus.singleFunctor (RealSheaf X) 0

/-- The degree-zero locally constant sheaf is the actual constant complex. -/
def singleLCIso (X : TopCat.{0}) :
    (single0 X).obj (locallyConstantModuleSheaf ℝ X) ≅ realConstantComplex X :=
  (single0 X).mapIso (constantSheafLocallyConstantIso ℝ X).symm

/-- The closed direct image of the locally constant sheaf, in degree zero, is the
derived direct image of the constant complex. -/
def closedLCIso {Y : TopCat.{0}} {S : Set Y} (hS : IsClosed S) :
    (single0 Y).obj ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hS)).obj
      (locallyConstantModuleSheaf ℝ (TopCat.of S))) ≅
      (derivedPush (TopCat.closedIncl hS)).obj (realConstantComplex (TopCat.of S)) :=
  (single0 Y).mapIso ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hS)).mapIso
    (constantSheafLocallyConstantIso ℝ (TopCat.of S)).symm) ≪≫
    closedSinglePushIso hS (realConstant (TopCat.of S))

/-- The same for a closed subset of a closed subset. -/
def closedLCIso₂ {Y : TopCat.{0}} {S : Set Y} (hS : IsClosed S) {T : Set (TopCat.of S)}
    (hT : IsClosed T) :
    (single0 Y).obj ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hS)).obj
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hT)).obj
        (locallyConstantModuleSheaf ℝ (TopCat.of T)))) ≅
      (derivedPush (TopCat.closedIncl hT ≫ TopCat.closedIncl hS)).obj
        (realConstantComplex (TopCat.of T)) :=
  closedSinglePushIso hS _ ≪≫ (derivedPush (TopCat.closedIncl hS)).mapIso (closedLCIso hT) ≪≫
    (Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso (R := ℝ)
      (TopCat.closedIncl hT) (TopCat.closedIncl hS)).symm.app _

/-- Mayer-Vietoris for a cover by two closed sets. -/
theorem constant_prop_of_closedCover {Y : TopCat.{0}} {A B : Set Y} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : A ∪ B = Set.univ)
    (P : ObjectProperty (Ambient Y)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (h₁ : P ((derivedPush (TopCat.closedIncl hA)).obj (realConstantComplex (TopCat.of A))))
    (h₂ : P ((derivedPush (TopCat.closedIncl hB)).obj (realConstantComplex (TopCat.of B))))
    (h₃ : P ((derivedPush (TopCat.closedIncl (traceOn_isClosed (B := B) hA) ≫
      TopCat.closedIncl hB)).obj (realConstantComplex (TopCat.of (traceOn A B))))) :
    P (realConstantComplex Y) := by
  have hSb : ((vanishingShortComplex (traceOn_isClosed (B := B) hA)).map
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hB))).ShortExact := by
    haveI := closedPush_exact hB
    haveI := Functor.preservesFiniteLimits_of_preservesHomology
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hB))
    haveI := Functor.preservesFiniteColimits_of_preservesHomology
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hB))
    exact (vanishingShortComplex_shortExact _).map_of_exact _
  have hV : P ((single0 Y).obj ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ)
      (TopCat.closedIncl hB)).obj (vanishingSheaf (traceOn A B)))) :=
    single_prop_of_shortExact₁ P hSb (P.prop_of_iso (closedLCIso hB).symm h₂)
      (P.prop_of_iso (closedLCIso₂ hB _).symm h₃)
  have hVA : P ((single0 Y).obj (vanishingSheaf A)) :=
    P.prop_of_iso ((single0 Y).mapIso (excisionIso hA hB hAB)).symm hV
  have hLC : P ((single0 Y).obj (locallyConstantModuleSheaf ℝ Y)) :=
    single_prop_of_shortExact₂ P (vanishingShortComplex_shortExact hA) hVA
      (P.prop_of_iso (closedLCIso hA).symm h₁)
  exact P.prop_of_iso (singleLCIso Y) hLC

end

end Submission.Obl.hs304_verdier_core_stability
