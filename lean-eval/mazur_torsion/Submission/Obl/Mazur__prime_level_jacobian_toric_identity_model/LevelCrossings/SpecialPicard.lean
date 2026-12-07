import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ChartSupport
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.PairOrigins
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard.AffineTorus
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry CategoryTheory Polynomial
open Submission.Lib.CurvePicard
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open NodalPicard
open scoped TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [hp : Fact p.Prime] (k : Type) [Field k] [CharP k p] [Algebra (ZMod p) k]
theorem cusp_valuative_neighborhoods (x : (fiber p k).left) (hx : x ∉ chartOpen p k 0) :
    ∃ (Y : Scheme) (j : Y ⟶ (fiber p k).left) (q : Y ⟶ Spec (.of k)),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧ IsIntegral Y ∧ Smooth q ∧
        (∀ v : Y, PreValuationRing (Y.presheaf.stalk v)) ∧
        ∀ y ∈ Set.range j, y ∉ chartOpen p k 0 → y = x := by
  obtain ⟨Q,hQ,e,he⟩ := reciprocal_chart_branches p k
  let A := polynomialGluing p Q
  let B := k ⊗[ℤ] chartOrder p 1
  let E : Spec (.of A) ≅ Spec (.of B) := Scheme.Spec.mapIso e.toCommRingCatIso.op
  let u := chartIn p k 1
  let i := E.hom ≫ u
  have := MorphismProperty.overPullbackMap (P := @IsOpenImmersion) (scalarMap ℤ k) _ (open_inclusion p 1)
  have : IsOpenImmersion u :=
    inferInstanceAs (IsOpenImmersion ((affineFiberIso ℤ k (chartOrder p 1)).inv.left ≫ (chartMorphism p k 1).left))
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (E.hom ≫ u))
  obtain ⟨v,hv⟩ := reciprocal_covers_boundary p k x hx
  let z := E.inv v
  have hz : i z = x := (congrArg (fun f : Spec (.of B) ⟶ _ ↦ f v) (E.inv_hom_id_assoc u)).trans hv
  let t := e (tensorParameter p k)
  have zeros (w : PrimeSpectrum A) (hw : i w ∉ chartOpen p k 0) : t ∈ w.asIdeal := by
    by_contra hn
    exact hw ((chart_overlap p k (E.hom w)).mpr hn)
  have hN : p*p-1 ≠ 0 := by
    have h2 := hp.out.two_le
    have : 1 < p*p := by nlinarith
    omega
  obtain ⟨Y,j,q,hj,⟨a,ha⟩,hI,hS,hv,unique⟩ :=
    pair_origins p (p*p-1) hp.out.ne_zero hN Q hQ t he z (zeros z (hz.symm ▸ hx))
  refine ⟨Y,j ≫ i,q,inferInstance,⟨a,(congrArg i ha).trans hz⟩,hI,hS,hv,?_⟩
  rintro _ ⟨w,rfl⟩ hw
  exact (congrArg i (unique (j w) ⟨w,rfl⟩ (zeros (j w) hw))).trans hz
theorem cusp_neighborhoods (x : (fiber p k).left) (hx : x ∉ chartOpen p k 0) :
    ∃ (Y : Scheme) (j : Y ⟶ (fiber p k).left) (q : Y ⟶ Spec (.of k)),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧ IsIntegral Y ∧ Smooth q ∧
        ∀ y ∈ Set.range j, y ∉ chartOpen p k 0 → y = x := by
  obtain ⟨Y,j,q,hj,hr,hI,hS,_,hu⟩ := cusp_valuative_neighborhoods p k x hx
  exact ⟨Y,j,q,hj,hr,hI,hS,hu⟩
/-- The local ring of the whole curve at a missing cusp has comparable principal ideals. -/
theorem cusp_valuative (x : (fiber p k).left) (hx : x ∉ chartOpen p k 0) :
    PreValuationRing ((fiber p k).left.presheaf.stalk x) := by
  obtain ⟨Y,j,q,hj,⟨v,rfl⟩,_,_,hv,_⟩ := cusp_valuative_neighborhoods p k x hx
  have := hv v
  let e := (asIso (j.stalkMap v)).symm.commRingCatIsoToRingEquiv
  exact Function.Surjective.preValuationRing e.toMulEquiv.toMulHom e.surjective
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
