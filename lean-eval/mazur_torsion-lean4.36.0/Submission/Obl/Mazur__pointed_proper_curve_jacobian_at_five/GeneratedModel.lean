import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.ModelLifting
import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.ModelGroup
import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Reduced
import Submission.Lib.AbelianRigidity
import Submission.Lib.GeometricDivisorDescent
namespace Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open Lib.ModularCuspChart Lib.PrimeChartGenericFiber Lib.PointedAlbanese Lib.GeometricDivisors
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- An integral abelian scheme identifying a prescribed subgroup of the generic fiber. -/
structure AbelianSubgroupModel (A : AbelianScheme base) (B : AbelianScheme (Spec (.of ℚ)))
    (j : B.group.X ⟶ (baseChange genericInclusion A).group.X) where
  H : AbelianScheme base
  inclusion : H.group.X ⟶ A.group.X
  generic : B.group.X ≅ (baseChange genericInclusion H).group.X
  hom_inclusion : IsMonHom inclusion
  hom_generic : IsMonHom generic.hom
  generic_comp : generic.hom ≫ (Over.pullback genericInclusion).map inclusion = j
/-- Geometric integrality of the finite normalization model supplies all three
lifting properties and makes the resulting group scheme abelian. -/
theorem FiniteModel.abelianSubgroupModel {A : AbelianScheme base} {B : AbelianScheme (Spec (.of ℚ))}
    {j : B.group.X ⟶ (baseChange genericInclusion A).group.X} [Mono j] [IsMonHom j]
    (M : FiniteModel genericInclusion j) [GeometricallyIntegral M.N.hom] :
    Nonempty (AbelianSubgroupModel A B j) := by
  have := Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  have := Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic BaseRing ℚ
  have := Lib.GroupHomExtension.generic_point_schematically_dense BaseRing ℚ
  have := A.proper
  have := A.commutative
  have := M.finite
  have := M.flat
  have : IsProper M.N.hom := by rw [← M.inclusion.w]; infer_instance
  have hLift (W : Over base) [Flat W.hom] [GeometricallyReduced W.hom] :
      HasModelLift genericInclusion M.inclusion j W := by
    have := normalization_iso_of_geometricallyReduced (K := ℚ) W.hom
    intro a b h
    obtain ⟨f, hf, _⟩ := M.lift a b h
    exact ⟨f, hf⟩
  have : Flat (𝟙_ (Over base)).hom := inferInstanceAs (Flat (𝟙 base))
  have : GeometricallyReduced (𝟙_ (Over base)).hom :=
    Mazur__abelian_hom_connected_finite_factor.geometricallyReduced_of_smooth (𝟙 base)
  have : Flat (M.N ⊗ M.N).hom := by rw [Over.tensorObj_hom]; infer_instance
  have := geometricallyReduced_tensor M.N M.N
  obtain ⟨g, hc, hm, he⟩ := group_of_model_lifts genericInclusion M.inclusion j M.generic
    M.generic_comp (hLift _) (hLift _) (hLift _)
  let := g
  have : GeometricallyConnected M.N.hom := by
    constructor
    intro K _ x W a b sq
    have : IsIntegral W := GeometricallyIntegral.geometrically_isIntegral _ _ _ sq
    infer_instance
  let H : AbelianScheme base := ⟨⟨M.N⟩, smooth_group_of_geometricallyReduced M.N,
    inferInstance, inferInstance, hc⟩
  exact ⟨⟨H, M.inclusion, M.generic, hm, he, M.generic_comp⟩⟩
/-- Extend the pointed map to the integral model and transport its generic
degree-zero divisor generation across the specified generic isomorphism. -/
theorem AbelianSubgroupModel.generated_target {A : AbelianScheme base}
    {B : AbelianScheme (Spec (.of ℚ))} {j : B.group.X ⟶ (baseChange genericInclusion A).group.X}
    (M : AbelianSubgroupModel A B j) {C : Over base} [SmoothOfRelativeDimension 1 C.hom]
    [IsProper C.hom] [GeometricallyIntegral C.hom] (c : Section C) (a : C ⟶ A.group.X)
    (b : (Over.pullback genericInclusion).obj C ⟶ B.group.X)
    (hb : b ≫ j = (Over.pullback genericInclusion).map a)
    (hc : pullSection genericInclusion c ≫ b = η[B.group.X])
    (hs : Function.Surjective (value B b)) :
    ∃ h : C ⟶ M.H.group.X, c ≫ h = η[M.H.group.X] ∧ h ≫ M.inclusion = a ∧
      Function.Surjective (value (baseChange genericInclusion M.H) ((Over.pullback genericInclusion).map h)) := by
  let F := Over.pullback genericInclusion
  have := M.hom_generic
  have := Lib.GroupHomExtension.generic_point_schematically_dense BaseRing ℚ
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have := M.H.proper
  have := A.proper
  have : Flat (Over.mk (𝟙 base)).hom := inferInstanceAs (Flat (𝟙 base))
  obtain ⟨h, hh⟩ := Mazur.abelian_scheme_neron_extension_for_curves_at_five C
    inferInstance inferInstance inferInstance M.H (b ≫ M.generic.hom)
  change F.map h = b ≫ M.generic.hom at hh
  refine ⟨h, ?_, ?_, ?_⟩
  · apply Lib.GroupHomExtension.base_change_hom_injective genericInclusion
    change F.map (c ≫ h) = F.map η[M.H.group.X]
    apply (cancel_epi (Functor.LaxMonoidal.ε F)).mp
    rw [Functor.map_comp, ← Category.assoc, hh, ← Category.assoc]
    change (pullSection genericInclusion c ≫ b) ≫ M.generic.hom = η[(baseChange genericInclusion M.H).group.X]
    rw [hc, IsMonHom.one_hom]
  · apply Lib.GroupHomExtension.base_change_hom_injective genericInclusion
    change F.map (h ≫ M.inclusion) = F.map a
    rw [Functor.map_comp, hh, Category.assoc, M.generic_comp, hb]
  · change Function.Surjective (value (baseChange genericInclusion M.H) (F.map h))
    rw [hh]
    intro y
    obtain ⟨D, hD⟩ := hs (y ≫ M.generic.inv)
    refine ⟨D, ?_⟩
    rw [← Lib.GeometricDivisorDescent.value_comp (B := baseChange genericInclusion M.H),
      hD, Category.assoc, M.generic.inv_hom_id, Category.comp_id]
end
end Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
