import Submission.Lib.HS304CoefficientSheaf.ProperZeroDimensional

/-!
# Exact direct image for compact zero-dimensional fibers

This connects the explicit local-lift theorem to exactness of the actual
module-sheaf pushforward functor and vanishing of its positive right-derived
functors.
-/

namespace Submission.Lib.HS304CoefficientSheaf

open CategoryTheory TopologicalSpace

local instance modulePushforward_additive (R : Type) [Ring R]
    {X Y : TopCat.{0}} (q : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).Additive where
  map_add := by intros; rfl

set_option maxHeartbeats 300000 in
theorem closed_zeroDimensional_pushforward_preservesEpimorphisms (R : Type) [Ring R]
    {X Y : TopCat.{0}} [T2Space X] (q : X ⟶ Y) (hq : IsClosedMap q)
    (hK : ∀ y : Y, IsCompact (q ⁻¹' {y}))
    (hzero : ∀ y : Y, TotallyDisconnectedSpace (q ⁻¹' {y})) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).PreservesEpimorphisms where
  preserves f hf := by
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
    exact closed_zeroDimensional_pushforward_locallySurjective R q hq hK hzero f
      ((TopCat.Sheaf.isLocallySurjective_iff_epi f).mpr hf)

/-- The actual direct-image functor of a closed map with compact
zero-dimensional fibers is exact on arbitrary module sheaves. -/
theorem closed_zeroDimensional_pushforward_exact (R : Type) [Ring R]
    {X Y : TopCat.{0}} [T2Space X] (q : X ⟶ Y) (hq : IsClosedMap q)
    (hK : ∀ y : Y, IsCompact (q ⁻¹' {y}))
    (hzero : ∀ y : Y, TotallyDisconnectedSpace (q ⁻¹' {y})) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).PreservesHomology := by
  have := closed_zeroDimensional_pushforward_preservesEpimorphisms R q hq hK hzero
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- All positive right-derived direct images vanish for closed maps with
compact zero-dimensional fibers. -/
theorem closed_zeroDimensional_rightDerived_isZero (R : Type) [Ring R]
    {X Y : TopCat.{0}} [T2Space X] (q : X ⟶ Y) (hq : IsClosedMap q)
    (hK : ∀ y : Y, IsCompact (q ⁻¹' {y}))
    (hzero : ∀ y : Y, TotallyDisconnectedSpace (q ⁻¹' {y}))
    (F : X.Sheaf (ModuleCat.{0} R)) (n : ℕ) :
    CategoryTheory.Limits.IsZero
      (((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).rightDerived (n + 1)).obj F) := by
  have := closed_zeroDimensional_pushforward_exact R q hq hK hzero
  exact rightDerived_isZero_of_exact _ F n

/-- The canonical bounded-below derived direct-image comparison is an
isomorphism for every complex when the fibers are compact zero-dimensional.
The derived-category instances here are choices of localizations and can
always be supplied by `HasDerivedCategory.standard`. -/
theorem closed_zeroDimensional_derivedUnit_isIso (R : Type) [Ring R]
    {X Y : TopCat.{0}} [T2Space X]
    [HasDerivedCategory (X.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} R))]
    (q : X ⟶ Y) (hq : IsClosedMap q)
    (hK : ∀ y : Y, IsCompact (q ⁻¹' {y}))
    (hzero : ∀ y : Y, TotallyDisconnectedSpace (q ⁻¹' {y}))
    (K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} R))) :
    IsIso ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).rightDerivedFunctorPlusUnit.app K) := by
  have := closed_zeroDimensional_pushforward_exact R q hq hK hzero
  exact rightDerivedFunctorPlusUnit_isIso_of_exact _ K

end Submission.Lib.HS304CoefficientSheaf
