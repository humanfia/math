import Submission.Obl.hs304_localization_cone_pullback.UnimodularCore
import Submission.Obl.hs304_localization_cone_pullback.UnimodularNilpotent

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_localization_cone_pullback

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality

universe v u
variable {K : Type u} [Category.{v} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K]
  [HasBinaryBiproducts K] [Linear ℚ K]

/-- Discriminant-cone surgery for categories with both enriched squares.
The resulting lagrangian has the actual cone object of the map to the
nonsingular form. -/
theorem unimodularConeLagrangians_of_biEnriched (D : Duality K) (hD : D.IsExact)
    (hE : Enriched.BiEnrichedOctahedra K) : UnimodularConeLagrangians D hD := by
  intro X B f A c e hS hA
  obtain ⟨L, a, w, hT⟩ := distinguished_cocone_triangle f
  obtain ⟨i, p, hO, hai, hie, hcp, hpe, hUpper, hLower⟩ :=
    exists_biUnimodular_cone_diagram D hD hE B f a w hT c e hS
  obtain ⟨b, hc, hi, hlast⟩ := exists_unimodular_bilinear_completion D hD B f a c e i p
    A.pairing (positiveCone_leftSquare D hD A c e hA) hUpper hLower
  have hip : i ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hO
  have ht := unimodular_completion_transpose_error_nilpotent D hD B f a A c e hA
    i p b hc hi w hie hcp hip hUpper hlast
  obtain ⟨Λ, hΛ⟩ := unimodular_lagrangian_of_bilinear D hD B a A
    (f ≫ B.pairing.hom ≫ D.map f) c e hS hA i p hO b hc hi ht
  cases hΛ
  exact ⟨Λ, a, w, hT⟩

end Submission.Obl.hs304_localization_cone_pullback
