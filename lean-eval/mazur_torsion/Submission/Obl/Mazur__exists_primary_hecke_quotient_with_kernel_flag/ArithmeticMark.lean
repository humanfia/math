import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticDimension
import Submission.Lib.CuspDivisorFiber
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartGenericFiber Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.GeometricDivisors
open Submission.Lib.CuspDivisorFiber (pullSection_fst)
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] Algebra.toModule Ring.toIntAlgebra
private theorem affine_inv_fst (R S A : Type) [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A] :
    (affineFiberIso R S A).inv.left ≫ pullback.fst _ (scalarMap R S) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom) := by
  change (pullbackSymmetry .. ≪≫ pullbackSpecIso' R S A).inv ≫ pullback.fst _ _ = _
  rw [Iso.trans_inv, Category.assoc, pullbackSymmetry_inv_comp_fst]
  exact pullbackSpecIso_inv_snd R S A
variable (p : ℕ) [Fact p.Prime]
theorem rationalChart_fst :
    (rationalChartIso p).hom.left ≫ pullback.fst (affine ℤ (GenericOrderComparison.A p)).hom (scalarMap ℤ ℚ) =
      pullback.fst (chart p).hom genericInclusion ≫ Spec.map (CommRingCat.ofHom (GenericOrderComparison.toChart p)) := by
  let e := affineFiberIso BaseRing ℚ (chartAlgebra p)
  let v := affineFiberIso ℤ ℚ (GenericOrderComparison.A p)
  let u := Spec.map (CommRingCat.ofHom (GenericOrderComparison.comparison p).toRingHom)
  have h : e.inv.left ≫ (rationalChartIso p).hom.left = u ≫ v.inv.left := by
    exact ((Over.forget _).mapIso e).inv_hom_id_assoc (u ≫ v.inv.left)
  have he : e.inv.left ≫ pullback.fst (chart p).hom genericInclusion =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : chartAlgebra p →ₐ[BaseRing] ℚ ⊗[BaseRing] chartAlgebra p).toRingHom) :=
    affine_inv_fst BaseRing ℚ (chartAlgebra p)
  apply (cancel_epi e.inv.left).mp
  rw [← Category.assoc,h,Category.assoc,affine_inv_fst,← Category.assoc,he]
  dsimp only [u]
  rw [← Spec.map_comp,← Spec.map_comp,Spec.map_inj]
  refine CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)
  change GenericOrderComparison.comparison p (1 ⊗ₜ[ℤ] a) = _
  rw [GenericOrderComparison.comparison_tmul,one_smul]
  rfl
def chartToIntegral : (chart p).left ⟶ (model p).left :=
  Spec.map (CommRingCat.ofHom (GenericOrderComparison.toChart p)) ≫ (inclusion p 1).left
/-- The generic open immersion forgets to the original inclusion on the integer functions. -/
theorem rationalInclusion_fst :
    (rationalInclusion p).left ≫ pullback.fst (model p).hom (scalarMap ℤ ℚ) =
      pullback.fst (chart p).hom genericInclusion ≫ chartToIntegral p := by
  change ((rationalChartIso p).hom.left ≫ _) ≫ _ = _
  rw [Category.assoc,(Submission.Lib.GroupHomExtension.base_change_square (scalarMap ℤ ℚ) (inclusion p 1)).w,
    ← Category.assoc,rationalChart_fst,Category.assoc]
  rfl
theorem chart_cusp :
    (infinity p).left ≫ chartToIntegral p = scalarMap ℤ BaseRing ≫ (cusp p).left := by
  change Spec.map _ ≫ Spec.map _ ≫ _ = Spec.map _ ≫ Spec.map _ ≫ Spec.map _ ≫ _
  rw [← Category.assoc,← Spec.map_comp,← Category.assoc,← Spec.map_comp,← Category.assoc,← Spec.map_comp]
  congr 1
theorem section_fst (S : Type) [CommRing S] :
    (sectionOver p S).left ≫ pullback.fst (model p).hom (scalarMap ℤ S) = scalarMap ℤ S ≫ (cusp p).left :=
  pullSection_fst _ _
theorem rational_cusp : infinityQ p ≫ rationalInclusion p = sectionOver p ℚ := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [Over.comp_left,Category.assoc,rationalInclusion_fst,← Category.assoc,pullSection_fst,Category.assoc,
      chart_cusp,← Category.assoc,section_fst]
    exact congrArg (· ≫ (cusp p).left) (over_int _ _)
  · exact (infinityQ p ≫ rationalInclusion p).w.trans (sectionOver p ℚ).w.symm
variable {R : Type} [CommRing R] (v : Spec (.of ℚ) ⟶ Spec (.of R))
def genericInclusionOver : chartQ p ⟶ (Over.pullback v).obj (fiber p R) :=
  rationalInclusion p ≫ (iterated p v).inv
theorem generic_open : IsOpenImmersion (genericInclusionOver p v).left := by
  have := rational_open p
  exact inferInstanceAs (IsOpenImmersion ((rationalInclusion p).left ≫ (iterated p v).inv.left))
/-- Base-changing the integral cusp twice gives the marked point of the specified rational chart. -/
theorem generic_cusp : infinityQ p ≫ genericInclusionOver p v = pullSection v (sectionOver p R) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · change ((infinityQ p).left ≫ (rationalInclusion p).left ≫ (iterated p v).inv.left) ≫ _ ≫ _ = _
      rw [Category.assoc,Category.assoc,Category.assoc,iterated_inv_fst,← Category.assoc,
        ← Over.comp_left,rational_cusp,section_fst]
      rw [← Category.assoc (pullSection v (sectionOver p R)).left,pullSection_fst,Category.assoc,section_fst,← Category.assoc]
      exact congrArg (· ≫ (cusp p).left) (over_int _ _)
    · change (_ ≫ pullback.fst (fiber p R).hom v) ≫ (fiber p R).hom = (_ ≫ pullback.fst (fiber p R).hom v) ≫ (fiber p R).hom
      rw [Category.assoc,Category.assoc,pullback.condition]
      simp only [← Category.assoc]
      exact congrArg (· ≫ v) ((infinityQ p ≫ genericInclusionOver p v).w.trans (pullSection v (sectionOver p R)).w.symm)
  · exact (infinityQ p ≫ genericInclusionOver p v).w.trans (pullSection v (sectionOver p R)).w.symm
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
