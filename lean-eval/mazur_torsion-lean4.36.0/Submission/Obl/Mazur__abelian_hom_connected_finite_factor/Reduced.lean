import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Stein
import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Submission.Lib.AbelianHomExtension
namespace Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open CategoryTheory Limits AlgebraicGeometry TensorProduct
universe u
set_option backward.isDefEq.respectTransparency false
theorem geometricallyReduced_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :
    GeometricallyReduced f := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x ↦ ?_⟩
  exact Submission.Lib.AbelianHomExtension.reduced_smooth_over_domain K (pullback.snd f x)
variable {X Y S T : Scheme.{u}}
private theorem isPullback_baseChangeMap (q : X ⟶ Y) (f : Y ⟶ S) (g : T ⟶ S) :
    IsPullback (pullback.fst (q ≫ f) g)
      (pullback.map _ _ _ _ q (𝟙 T) (𝟙 S) (by simp) (by simp))
      q (pullback.fst f g) := by
  apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback f g)
  · simpa using IsPullback.of_hasPullback (q ≫ f) g
  · simp
/-- Geometric reducedness descends along a map that is an isomorphism on sections
after flat base change. Every field extension of the base field is flat. -/
theorem geometricallyReduced_of_comp [Subsingleton S] [IsIntegral S]
    (q : X ⟶ Y) [QuasiCompact q] [QuasiSeparated q] (f : Y ⟶ S)
    (hs : IsoOnSections q) [GeometricallyReduced (q ≫ f)] : GeometricallyReduced f := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ g ↦ ?_⟩
  let p := pullback.map (q ≫ f) g f g q (𝟙 _) (𝟙 S) (by simp) (by simp)
  have H := isPullback_baseChangeMap q f g
  have h' := hs.of_isPullback H
  have := pullback_of_geometrically (P := IsReduced)
    (GeometricallyReduced.geometrically_isReduced (f := q ≫ f)) K g
  constructor
  intro U
  have hi : IsIso (p.app U) := h' U
  exact isReduced_of_injective (p.app U).hom (ConcreteCategory.bijective_of_isIso (p.app U)).injective
theorem geometricallyConnected_of_comp (q : X ⟶ Y) [Surjective q] (f : Y ⟶ S)
    [GeometricallyConnected (q ≫ f)] : GeometricallyConnected f := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ g ↦ ?_⟩
  let p := pullback.map (q ≫ f) g f g q (𝟙 _) (𝟙 S) (by simp) (by simp)
  have h' : Surjective p := MorphismProperty.of_isPullback (isPullback_baseChangeMap q f g)
    (inferInstance : Surjective q)
  have := pullback_of_geometrically (P := (ConnectedSpace ·))
    (GeometricallyConnected.geometrically_connectedSpace (f := q ≫ f)) K g
  exact h'.surj.connectedSpace p.continuous
end Submission.Obl.Mazur__abelian_hom_connected_finite_factor
