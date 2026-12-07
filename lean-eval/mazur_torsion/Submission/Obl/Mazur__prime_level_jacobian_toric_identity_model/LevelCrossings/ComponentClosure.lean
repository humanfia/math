import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ProjectiveComponents
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.SpecialPicard
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.FlatClosure
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry CategoryTheory Limits Polynomial
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.SmoothCurveExtension
open Submission.Obl.Mazur__prime_level_chart_compactification
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open scoped TensorProduct
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (k : Type u) [Field k]
/-- The unique extension of a polynomial branch into a proper curve is a
closed immersion when the ambient local rings off the chart are valuative. -/
theorem closed_component_of_valuative {U X : Over (Spec (.of k))} [IsProper X.hom]
    (j : U ⟶ X) [IsOpenImmersion j.left]
    (m : polynomialLine k ⟶ U) [IsClosedImmersion m.left]
    (v : ∀ x : X.left, x ∉ Set.range j.left → PreValuationRing (X.left.presheaf.stalk x))
    (b : projectiveLine k ⟶ X) (hb : lineInclusion k ≫ b = m ≫ j) :
    IsClosedImmersion b.left := by
  let f := m.left ≫ j.left
  have hf : f ≫ X.hom = (polynomialLine k).hom := (m ≫ j).w
  have : QuasiCompact (f ≫ X.hom) := hf.symm ▸ inferInstanceAs (QuasiCompact (Spec.map _))
  have : QuasiCompact f := QuasiCompact.of_comp f X.hom
  have : IsImmersion f := inferInstanceAs (IsImmersion (m.left ≫ j.left))
  have : IsSchemeTheoreticallyDominant f.toImage :=
    Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.schematicallyDominant_toImage f
  have : IsIntegral (polynomialLine k).left := inferInstanceAs (IsIntegral (Spec (.of k[X])))
  have : IsReduced f.image := IsSchemeTheoreticallyDominant.isReduced f.toImage
  have : IrreducibleSpace f.image := by
    rw [irreducibleSpace_def]
    change IsIrreducible (Set.univ : Set f.image)
    rw [← f.toImage.denseRange.closure_range]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ (polynomialLine k).left).image f.toImage
        f.toImage.continuous.continuousOn).closure
  let C : Over (Spec (.of k)) := Over.mk (f.imageι ≫ X.hom)
  let i : polynomialLine k ⟶ C := Over.homMk f.toImage ((f.toImage_imageι_assoc X.hom).trans hf)
  let jC : C ⟶ X := Over.homMk f.imageι
  have : IsIntegral C.left := isIntegral_of_irreducibleSpace_of_isReduced f.image
  have : IsProper C.hom := inferInstanceAs (IsProper (f.imageι ≫ X.hom))
  have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion f.toImage)
  have : IsDominant i.left := inferInstanceAs (IsDominant f.toImage)
  have hval (x : C.left) (hx : x ∉ Set.range i.left) : ValuationRing (C.left.presheaf.stalk x) := by
    have hmiss : f.imageι x ∉ Set.range j.left := fun h ↦ hx
      (mem_range_of_proper_chart i.left f.imageι m.left j.left f.toImage_imageι x h)
    have := v (f.imageι x) hmiss
    exact Function.Surjective.valuationRing (f.imageι.stalkMap x).hom (f.imageι.stalkMap_surjective x)
  have : IsProper (projectiveLine k).hom := proper_structureMap k
  obtain ⟨t,ht⟩ := (extend_line k C).surjective i
  obtain ⟨r,hr⟩ := (restrict_bijective_of_valuationRing i hval).surjective (lineInclusion k)
  change lineInclusion k ≫ t = i at ht
  change i ≫ r = lineInclusion k at hr
  have tr : t ≫ r = 𝟙 _ := (extend_line k (projectiveLine k)).injective (by
    rw [← Category.assoc,ht,hr,Category.comp_id])
  have rt : r ≫ t = 𝟙 _ := (restrict_injective i) (by
    change i ≫ r ≫ t = i ≫ 𝟙 C
    rw [← Category.assoc,hr,ht,Category.comp_id])
  have : IsIso t := ⟨r,tr,rt⟩
  have eq : b = t ≫ jC := (extend_line k X).injective (by
    rw [← Category.assoc,ht,hb]
    exact Over.OverMorphism.ext f.toImage_imageι.symm)
  rw [eq]
  exact inferInstanceAs (IsClosedImmersion (t.left ≫ f.imageι))
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
/-- The two projective components of the actual modular curve are closed
copies of the projective line over the residue field. -/
theorem projective_lines_at_level (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [Algebra (ZMod p) k] :
    ∃ Q : (ZMod p)[X], Q.Separable ∧ 0 < Q.natDegree ∧ Q ∣ X-X^(p*p) ∧
      ∃ (e : k ⊗[ℤ] chartOrder p 0 ≃ₐ[k] polynomialGluing p (Q.map (algebraMap (ZMod p) k)))
        (b : Bool → (projectiveLine k ⟶ fiber p k)),
        (e (tensorFiniteParameter p k)).val = (X,X^p) ∧
        (∀ s, lineInclusion k ≫ b s = chartComponents p 0 e s ≫ specialMark ℤ k (inclusion p 0)) ∧
        (∀ s, IsClosedImmersion (b s).left) ∧
        (∀ s x, (b s).left x ∈ chartOpen p k 0 ↔ x ∈ Set.range (lineInclusion k).left) ∧
        ∀ x, ∃ s, x ∈ Set.range (b s).left := by
  obtain ⟨Q,hs,hn,hd,e,b,he,hw,_,hpre,hcover⟩ := projective_component_cover p k
  have := proper_fiber p k
  let j := specialMark ℤ k (inclusion p 0)
  have := MorphismProperty.overPullbackMap (P := @IsOpenImmersion) (scalarMap ℤ k) _ (open_inclusion p 0)
  have : IsOpenImmersion j.left := inferInstanceAs
    (IsOpenImmersion ((affineFiberIso ℤ k (chartOrder p 0)).inv.left ≫ (chartMorphism p k 0).left))
  have hQ : Q.map (algebraMap (ZMod p) k) ∣ X-X^(p*p) := by
    simpa only [Polynomial.map_sub,Polynomial.map_pow,map_X] using
      Polynomial.map_dvd (algebraMap (ZMod p) k) hd
  refine ⟨Q,hs,hn,hd,e,b,he,hw,fun s ↦ ?_,hpre,hcover⟩
  have := chartComponents_closed p 0 e hQ s
  exact closed_component_of_valuative k j (chartComponents p 0 e s)
    (fun x hx ↦ cusp_valuative p k x (fun h ↦ hx ((chartIn_range p k 0 x).mpr h))) (b s) (hw s)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
