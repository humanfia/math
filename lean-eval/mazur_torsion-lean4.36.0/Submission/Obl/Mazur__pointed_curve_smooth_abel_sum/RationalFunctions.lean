import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.LinearAlgebra.Dimension.Finrank
namespace Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped nonZeroDivisors
universe u
set_option backward.isDefEq.respectTransparency false
variable {X Y Z : Scheme.{u}}
theorem map_generic (f : X ⟶ Y) [IrreducibleSpace X] [IrreducibleSpace Y] [IsDominant f] :
    f (genericPoint X) = genericPoint Y := by
  apply ((genericPoint_spec Y).eq _).symm
  simpa only [Set.image_univ, f.denseRange.closure_range] using
    (genericPoint_spec X).image f.continuous
/-- The pullback of rational functions along a dominant map of integral schemes. -/
noncomputable def pullFunction (f : X ⟶ Y) [IrreducibleSpace X] [IrreducibleSpace Y]
    [IsDominant f] : Y.functionField ⟶ X.functionField :=
  eqToHom (congrArg Y.presheaf.stalk (map_generic f).symm) ≫ f.stalkMap (genericPoint X)
private theorem cast_germ {x y : X} (e : x = y) {U : X.Opens} (hx : x ∈ U) :
    X.presheaf.germ U x hx ≫ eqToHom (congrArg X.presheaf.stalk e) =
      X.presheaf.germ U y (e ▸ hx) := by subst y; simp
theorem preimage_nonempty (f : X ⟶ Y) [IsDominant f] (U : Y.Opens) [h : Nonempty U] :
    Nonempty (f ⁻¹ᵁ U) := by
  obtain ⟨_, hx, ⟨x, rfl⟩⟩ := (show Dense (Set.range f) from f.denseRange).inter_open_nonempty _ U.isOpen
    (show (U : Set Y).Nonempty from ⟨h.some.1, h.some.2⟩)
  exact ⟨⟨x, hx⟩⟩
@[reassoc]
theorem germ_pullFunction (f : X ⟶ Y) [IrreducibleSpace X] [IrreducibleSpace Y] [IsDominant f]
    (U : Y.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] :
    Y.germToFunctionField U ≫ pullFunction f =
      f.app U ≫ X.germToFunctionField (f ⁻¹ᵁ U) := by
  unfold pullFunction
  rw [← Category.assoc, cast_germ (map_generic f).symm]
  exact f.germ_stalkMap ..
private theorem pull_ext [IsIntegral X] {T : CommRingCat.{u}} {a b : X.functionField ⟶ T}
    (H : ∀ (U : X.Opens) [Nonempty U], X.germToFunctionField U ≫ a =
      X.germToFunctionField U ≫ b) : a = b := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Γ(X, U)⁰)
  exact congrArg CommRingCat.Hom.hom (H U)
theorem pullFunction_comp [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f] [IsDominant g] :
    pullFunction (f ≫ g) = pullFunction g ≫ pullFunction f := by
  apply pull_ext
  intro U _
  have := preimage_nonempty g U
  have := preimage_nonempty f (g ⁻¹ᵁ U)
  have := preimage_nonempty (f ≫ g) U
  rw [germ_pullFunction_assoc, germ_pullFunction, germ_pullFunction, Scheme.Hom.comp_app,
    Category.assoc]
  rfl
theorem appLE_germ (f : X ⟶ Y) [IrreducibleSpace X] [IrreducibleSpace Y] [IsDominant f]
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) [Nonempty V] [Nonempty U] :
    f.appLE U V h ≫ X.germToFunctionField V = Y.germToFunctionField U ≫ pullFunction f := by
  have := preimage_nonempty f U
  rw [germ_pullFunction, Scheme.Hom.appLE, Category.assoc]
  congr 1
  exact X.presheaf.germ_res _ _ _
/-- The extension of function fields obtained from a finite dominant map. -/
theorem finite_pullFunction (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsFinite f]
    [IsDominant f] : (pullFunction f).hom.Finite := by
  obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint Y ∈ (⊤ : Y.Opens) from trivial)
  have : Nonempty U := ⟨⟨_, hy⟩⟩
  have := preimage_nonempty f U
  let V := f ⁻¹ᵁ U
  have := functionField_isFractionRing_of_isAffineOpen Y U hU
  have := functionField_isFractionRing_of_isAffineOpen X V (hU.preimage f)
  let := (f.app U).hom.toAlgebra
  let := (pullFunction f).hom.toAlgebra
  let := ((X.germToFunctionField V).hom.comp (f.app U).hom).toAlgebra
  have : IsScalarTower Γ(Y, U) Γ(X, V) X.functionField := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(Y, U) Y.functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (germ_pullFunction f U).symm)
  have : Module.Finite Γ(Y, U) Γ(X, V) := f.finite_app U hU
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  have : FaithfulSMul Γ(Y, U) Γ(X, V) :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (f.app_injective U)
  have := IsIntegral.component_integral (X := X) V
  have := IsIntegral.component_integral (X := Y) U
  exact Module.Finite.of_isLocalization Γ(Y, U) Γ(X, V) Γ(Y, U)⁰
/-- Generic degree of a dominant map. -/
noncomputable def genericDegree (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f] : ℕ :=
  let := (pullFunction f).hom.toAlgebra
  Module.finrank Y.functionField X.functionField
theorem genericDegree_pos (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsFinite f] [IsDominant f] :
    0 < genericDegree f := by
  let := (pullFunction f).hom.toAlgebra
  have : Module.Finite Y.functionField X.functionField := finite_pullFunction f
  exact Module.finrank_pos
theorem genericDegree_comp [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f] [IsDominant g] :
    genericDegree (f ≫ g) = genericDegree g * genericDegree f := by
  let := (pullFunction f).hom.toAlgebra
  let := (pullFunction g).hom.toAlgebra
  let := (pullFunction (f ≫ g)).hom.toAlgebra
  have : IsScalarTower Z.functionField Y.functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (pullFunction_comp f g))
  exact (Module.finrank_mul_finrank ..).symm
end Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
