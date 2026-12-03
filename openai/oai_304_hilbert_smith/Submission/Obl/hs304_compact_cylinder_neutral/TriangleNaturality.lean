import Submission.Obl.hs304_compact_cylinder_neutral.OpenClosedTriangle

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_germ_calculus
open scoped Submission.Obl.hs304_compact_source_germ_calculus
open scoped Submission.Lib.HS304DerivedSheaves

section Abstract

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Vanishing from the shifted first object to the third target makes the
connecting square follow from the first two squares of distinguished triangles. -/
theorem triangle_connecting_naturality (T T' : Triangle C)
    (hT : T ∈ distTriang C) (hT' : T' ∈ distTriang C)
    (a : T.obj₁ ⟶ T'.obj₁) (b : T.obj₂ ⟶ T'.obj₂) (c : T.obj₃ ⟶ T'.obj₃)
    (h₁ : T.mor₁ ≫ b = a ≫ T'.mor₁) (h₂ : T.mor₂ ≫ c = b ≫ T'.mor₂)
    (hvanish : ∀ f : T.obj₁⟦(1 : ℤ)⟧ ⟶ T'.obj₃, f = 0) :
    T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map a = c ≫ T'.mor₃ := by
  obtain ⟨c', hc₂, hc₃⟩ := complete_distinguished_triangle_morphism T T' hT hT' a b h₁
  have hz : T.mor₂ ≫ (c' - c) = 0 := by
    rw [Preadditive.comp_sub, hc₂, h₂, sub_self]
  obtain ⟨m, hm⟩ := Triangle.yoneda_exact₃ T hT (c' - c) hz
  have hc : c' = c := sub_eq_zero.mp (hm.trans (by rw [hvanish m, comp_zero]))
  simpa only [hc] using hc₃

end Abstract

noncomputable section

local instance triangleNaturalityDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance triangleNaturalityModuleDerivedChoice : HasDerivedCategory (ModuleCat.{0} ℝ) :=
  HasDerivedCategory.standard (ModuleCat.{0} ℝ)

/-- The open restriction of an actual disjoint closed image vanishes. -/
theorem restriction_closedPush_isZero {X U K : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) (i : K ⟶ X) (hi : Topology.IsClosedEmbedding i)
    (hd : Disjoint (Set.range j) (Set.range i)) (A : Ambient K) :
    IsZero ((derivedRestriction j hj).obj ((OpenClosedTriangle.closedPush i).obj A)) := by
  apply (isZero_derivedRestriction_iff j hj _).mpr
  intro u r
  have hx : j u ∉ Set.range i := fun hx =>
    Set.disjoint_left.mp hd (Set.mem_range_self u) hx
  have hz := Submission.Obl.hs304_open_core_image_duality.AmbientSupport.derivedPushforward_stalk_isZero_of_not_mem_range
    i hi.isClosed_range A (j u) hx
  exact (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.exactDerived_isZero_iff_image_homology
    (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) (j u)) _).mp hz r

/-- Maps from a shifted extension by zero to an object killed by open
restriction vanish, by the actual derived adjunction. -/
theorem extension_shift_hom_eq_zero {X U : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) (A : Ambient U) (B : Ambient X)
    (hB : IsZero ((derivedRestriction j hj).obj B))
    (f : ((derivedExtension j hj).obj A)⟦(1 : ℤ)⟧ ⟶ B) : f = 0 := by
  let e : (derivedExtension j hj).obj (A⟦(1 : ℤ)⟧) ≅
      ((derivedExtension j hj).obj A)⟦(1 : ℤ)⟧ :=
    (derivedExtension j hj).commShiftIso (1 : ℤ) |>.app A
  apply (cancel_epi e.hom).mp
  apply ((derivedExtensionAdjunction j hj).homEquiv (A⟦(1 : ℤ)⟧) B).injective
  exact hB.eq_of_tgt _ _

end
end Submission.Obl.hs304_compact_cylinder_neutral
