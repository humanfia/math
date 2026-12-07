import Submission.Lib.HS304CoefficientSheaf.ExactDirectImage
import Submission.Lib.HS304CoefficientSheaf.ProfiniteOrbit
import Submission.Lib.HS304OrbitQuotient

/-!
# Exactness input for compact profinite orbit maps

The geometric local-surjectivity theorem applies to the actual compact orbit
projection. There is no dimension assumption on the orbit space.
-/

namespace Submission.Lib.HS304CoefficientSheaf

open CategoryTheory TopologicalSpace

local instance orbitModulePushforward_additive (R : Type) [Ring R]
    {X Y : TopCat.{0}} (q : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).Additive :=
  modulePushforward_additive R q

abbrev addOrbitProjection (G X : Type) [AddGroup G] [TopologicalSpace G]
    [TopologicalSpace X] [AddAction G X] :
    TopCat.of X ⟶ TopCat.of (Quotient (AddAction.orbitRel G X)) :=
  TopCat.ofHom ⟨Quotient.mk'', continuous_quot_mk⟩

/-- Direct image along a compact profinite orbit map preserves local
surjectivity of arbitrary module-sheaf morphisms. -/
theorem addOrbit_pushforward_locallySurjective (R G X : Type) [Ring R] [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [AddAction G X] [ContinuousVAdd G X]
    {F H : (TopCat.of X).Sheaf (ModuleCat.{0} R)} (f : F ⟶ H)
    (hf : TopCat.Presheaf.IsLocallySurjective f.hom) :
    TopCat.Presheaf.IsLocallySurjective
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) (addOrbitProjection G X)).map f).hom := by
  letI : T2Space (Quotient (AddAction.orbitRel G X)) :=
    Submission.Lib.HS304OrbitQuotient.addOrbitQuotient_t2Space G X
  apply closed_zeroDimensional_pushforward_locallySurjective R (addOrbitProjection G X)
  · exact (addOrbitProjection G X).hom.continuous.isClosedMap
  · exact compact_addOrbitQuotient_fiber
  · exact zeroDimensional_addOrbitQuotient_fiber
  · exact hf

section

variable (R G X : Type) [Ring R] [AddGroup G]
  [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [AddAction G X] [ContinuousVAdd G X]

/-- The actual module-sheaf direct image of a compact profinite orbit
projection is exact. -/
theorem addOrbit_pushforward_exact :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) (addOrbitProjection G X)).PreservesHomology := by
  letI : T2Space (Quotient (AddAction.orbitRel G X)) :=
    Submission.Lib.HS304OrbitQuotient.addOrbitQuotient_t2Space G X
  exact closed_zeroDimensional_pushforward_exact R (addOrbitProjection G X)
    (addOrbitProjection G X).hom.continuous.isClosedMap
    compact_addOrbitQuotient_fiber zeroDimensional_addOrbitQuotient_fiber

/-- Every positive right-derived image along a compact profinite orbit
projection vanishes, for every module sheaf. -/
theorem addOrbit_rightDerived_isZero (F : (TopCat.of X).Sheaf (ModuleCat.{0} R)) (n : ℕ) :
    CategoryTheory.Limits.IsZero
      (((TopCat.Sheaf.pushforward (ModuleCat.{0} R) (addOrbitProjection G X)).rightDerived
        (n + 1)).obj F) := by
  have := addOrbit_pushforward_exact R G X
  exact rightDerived_isZero_of_exact _ F n

end

end Submission.Lib.HS304CoefficientSheaf
