import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.FiniteChart
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ReciprocalChart
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalCurve.ModularPencil
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
open AlgebraicGeometry CategoryTheory Limits Polynomial
open LevelCrossings NodalCurve
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open Submission.Lib.PrimeChartCompactification.ProjectiveLine Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open MarkedProjectiveLine ArithmeticCurve
open scoped TensorProduct
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
private theorem base_sections {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X Y : Scheme}
    (p : X ⟶ Spec (.of R)) (q : Y ⟶ Spec (.of S)) (f : Y ⟶ X) (H : IsPullback f q p (baseMap R S))
    (U : X.Opens) (hU : IsAffineOpen U) :
    letI := openScalars p U
    letI := openScalars q (f ⁻¹ᵁ U)
    ∃ e : Γ(Y,f ⁻¹ᵁ U) ≃ₐ[S] S ⊗[R] Γ(X,U), ∀ a, e (f.app U a) = 1 ⊗ₜ[R] a := by
  let := openScalars p U
  let := openScalars q (f ⁻¹ᵁ U)
  let A := Γ(X,U)
  let B := Γ(Y,f ⁻¹ᵁ U)
  let : Algebra A B := (f.app U).hom.toAlgebra
  let : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' (scalar_square p q f H.w U).symm
  have : Algebra.IsPushout R S A B := CommRingCat.isPushout_iff_isPushout.mp (ringSquare p q f H hU)
  let E := Algebra.IsPushout.equiv R S A B
  refine ⟨E.symm,fun a ↦ E.symm_apply_eq.mpr ?_⟩
  simp only [E,Algebra.IsPushout.equiv_tmul,map_one,one_mul]
  rfl
private theorem int_base_sections {S : Type} [CommRing S] {X Y : Scheme}
    (p : X ⟶ Spec (.of ℤ)) (q : Y ⟶ Spec (.of S)) (f : Y ⟶ X) (H : IsPullback f q p (baseMap ℤ S))
    (U : X.Opens) (hU : IsAffineOpen U) {A : Type} [CommRing A] (E : Γ(X,U) ≃+* A) :
    letI := openScalars q (f ⁻¹ᵁ U)
    ∃ e : Γ(Y,f ⁻¹ᵁ U) ≃ₐ[S] S ⊗[ℤ] A, ∀ a, e (f.app U a) = 1 ⊗ₜ[ℤ] E a := by
  let := openScalars q (f ⁻¹ᵁ U)
  have h := base_sections p q f H U hU
  rw [Subsingleton.elim (openScalars p U) (Ring.toIntAlgebra _)] at h
  obtain ⟨e,he⟩ := h
  let c := Algebra.TensorProduct.congr (R := ℤ) (AlgEquiv.refl (R := S) (A₁ := S)) E.toIntAlgEquiv
  exact ⟨e.trans c,fun a ↦ (congrArg c (he a)).trans rfl⟩
set_option maxHeartbeats 600000 in
theorem pencil_left_coordinates (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] :
    let C := fiber p k
    let P := modular_pencil p k
    letI := openScalars C.hom P.l.U
    ∃ e : Γ(C.left,P.l.U) ≃ₐ[k] k ⊗[ℤ] chartOrder p 0, e P.l.a = (1 : k) ⊗ₜ[ℤ] rawFiniteParameter p := by
  let C := fiber p k
  let f := pullback.fst (model p).hom (baseMap ℤ k)
  let m := projection p
  let U := m ⁻¹ᵁ coordOpen ℤ 0
  let E := finiteSections (parameter_ne_zero p)
  have := finite_projection p
  let := openScalars C.hom (f ⁻¹ᵁ U)
  obtain ⟨b,hb⟩ := int_base_sections (model p).hom C.hom f (.of_hasPullback ..) U ((coordAffine ℤ 0).preimage m) E
  let r := coordSection ℤ 0 1
  have hr : E (m.app _ r) = rawFiniteParameter p := by
    let v := coordSectionsEquiv ℤ (finiteLineEquiv ℤ)
    have hj : v r = X := (coordSectionsEquiv_apply ℤ _ _).trans (finiteLineEquiv_ratio ℤ)
    let := (MarkedModularOrders.lineMap (sourceParameter p)⁻¹).toAlgebra
    exact (normalizationSectionEquiv_scalar (markedLinePoint (sourceParameter p)) _ (coordAffine ℤ 0)
      (markedLinePoint_finite_open (parameter_ne_zero p)) v (finite_evaluation (parameter_ne_zero p)) r).trans
      (congrArg (MarkedModularOrders.polynomialMap (sourceParameter p)⁻¹) hj)
  refine ⟨b,?_⟩
  change b (f.app U (m.app _ r)) = _
  rw [hb,hr]
set_option maxHeartbeats 600000 in
theorem pencil_right_presentation (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Algebra (ZMod p) k] :
    let C := fiber p k
    let P := modular_pencil p k
    letI := openScalars C.hom P.r.U
    ∃ Q : k[X], Q ∣ X^(p*p-1)-1 ∧
      ∃ e : Γ(C.left,P.r.U) ≃ₐ[k] polynomialGluing p Q, (e P.r.a).val = (X,X^p) := by
  let C := fiber p k
  let f := pullback.fst (model p).hom (baseMap ℤ k)
  let m := projection p
  let U := m ⁻¹ᵁ coordOpen ℤ 1
  let E := reciprocalSections (sourceParameter p)
  have := finite_projection p
  let := openScalars C.hom (f ⁻¹ᵁ U)
  obtain ⟨b,hb⟩ := int_base_sections (model p).hom C.hom f (.of_hasPullback ..) U ((coordAffine ℤ 1).preimage m) E
  let r := coordSection ℤ 1 0
  have hr : E (m.app _ r) = rawParameter p := by
    let v := coordSectionsEquiv ℤ (affineEquiv ℤ)
    have hj : v r = X := (coordSectionsEquiv_apply ℤ _ _).trans (reciprocalLineEquiv_ratio ℤ)
    let := (MarkedModularOrders.lineMap (sourceParameter p)).toAlgebra
    exact (normalizationSectionEquiv_scalar (markedLinePoint (sourceParameter p)) _ (coordAffine ℤ 1)
      (markedLinePoint_reciprocal_open _) v (reciprocal_evaluation _) r).trans
      (congrArg (MarkedModularOrders.polynomialMap (sourceParameter p)) hj)
  obtain ⟨Q,hd,e,he⟩ := reciprocal_chart_presentation p k
  refine ⟨Q,hd,b.trans e,?_⟩
  change (e (b (f.app U (m.app _ r)))).val = _
  rw [hb,hr]
  exact he
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
