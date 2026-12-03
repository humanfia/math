/-
Adapted from the shared own-tree o102 code of session x0358,
commit f3a8aa1b7332383147a07afa1b8d3d02b00a5783, file Submission/Lib/HS304RationalBar/Functors.lean.
The author's original attribution comments are retained below.
This adaptation uses the published source while the shared-library intake is full.
-/
/-
Adapted from: here:o102
Developed on the o102 desk by session x0358.
-/
import Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar.Multilinear

open CategoryTheory
noncomputable section
namespace Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar
variable (R : Type) [CommRing R]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The additive inhomogeneous bar complex, functorial in linear maps. -/
def additiveBarFunctor : ModuleCat R ⥤ ChainComplex (ModuleCat R) ℕ where
  obj V := groupHomology.inhomogeneousChains (Rep.trivial R (Multiplicative V) R)
  map l := additiveBarMap l.hom
  map_id V := by
    ext n : 1
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro g
    apply LinearMap.ext_ring
    simp [additiveBarMap, groupHomology.chainsMap, Representation.IntertwiningMap.id,
      Function.comp_def]
  map_comp l m := by
    ext n : 1
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro g
    apply LinearMap.ext_ring
    simp [additiveBarMap, groupHomology.chainsMap, Representation.IntertwiningMap.id,
      Function.comp_def]

/-- Exterior powers in their corresponding degrees, with zero differentials. -/
def exteriorBarComplexFunctor : ModuleCat R ⥤ ChainComplex (ModuleCat R) ℕ where
  obj V := exteriorBarComplex (R := R) (V := V)
  map l := exteriorBarComplexMap l.hom
  map_id V := by
    ext n : 1
    apply ModuleCat.hom_ext
    simp [exteriorBarComplexMap, exteriorPower.map_id]
    rfl
  map_comp l m := by
    ext n : 1
    apply ModuleCat.hom_ext
    simp [exteriorBarComplexMap, exteriorPower.map_comp]
    rfl

/-- The natural wedge projection from additive bar chains to exterior powers. -/
def exteriorBarNatTrans : additiveBarFunctor R ⟶ exteriorBarComplexFunctor R where
  app V := exteriorBarProjection (R := R) (V := V)
  naturality _ _ l := exteriorBarProjection_natural l.hom

end Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar
