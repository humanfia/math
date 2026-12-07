import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ArithmeticCharts
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry CategoryTheory Polynomial TensorProduct
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open ArithmeticCurve
open scoped TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Algebra (ZMod p) k]
abbrev rawParameter : chartOrder p 1 := MarkedModularOrders.polynomialMap (sourceParameter p) X
abbrev tensorParameter : k ⊗[ℤ] chartOrder p 1 := 1 ⊗ₜ[ℤ] rawParameter p
private theorem present_pair {A K : Type*} [CommRing A] [Field K] (n : ℕ)
    (F : A →+* K[X] × K[X]) (I : Ideal K[X]) (d : K[X]) (t : A)
    (hd : d ∈ I) (hr : ∀ z, z ∈ F.range ↔ z.2 - z.1.comp (X^n) ∈ I)
    (ht : F t = (X,X^n)) :
    ∃ (Q : K[X]) (f : A →+* polynomialGluing n Q), Q ∣ d ∧ Function.Surjective f ∧
      RingHom.ker f = RingHom.ker F ∧ (f t).val = (X,X^n) := by
  classical
  obtain ⟨Q,hI⟩ : ∃ Q : K[X], I = Ideal.span {Q} := (IsPrincipalIdealRing.principal I).principal
  have mem (c : K[X]) : c ∈ I ↔ Q ∣ c := by rw [hI,Ideal.mem_span_singleton]
  have hQ : Q ∣ d := (mem d).mp hd
  have H (z : K[X] × K[X]) : z ∈ F.range ↔ z ∈ polynomialGluing n Q := (hr z).trans
    ((mem _).trans (mem_polynomialGluing n Q z).symm)
  let f := F.codRestrict (polynomialGluing n Q).toSubring fun z ↦ (H _).mp ⟨z,rfl⟩
  refine ⟨Q,f,hQ,?_,?_,ht⟩
  · intro z
    obtain ⟨a,ha⟩ := (H z.val).mpr z.property
    exact ⟨a,Subtype.ext ha⟩
  · ext z
    exact ⟨fun h ↦ congrArg Subtype.val (show f z = 0 from h),fun h ↦ Subtype.ext h⟩
private def tensorEquiv (L A B : Type) [Field L] [CommRing A] [CommRing B] (m : A ≃+* B) :
    (L ⊗[ℤ] A) ≃ₐ[L] (L ⊗[ℤ] B) :=
  Algebra.TensorProduct.congr (R := ℤ) (AlgEquiv.refl (R := L) (A₁ := L)) m.toIntAlgEquiv
private theorem tensorEquiv_one (L A B : Type) [Field L] [CommRing A] [CommRing B] (m : A ≃+* B) (v : A) :
    tensorEquiv L A B m (1 ⊗ₜ[ℤ] v) = (1:L) ⊗ₜ[ℤ] m v := rfl
set_option maxHeartbeats 300000 in
/-- The two branches have distinct cusp origins and the indicated common
parameter. Every node is away from either origin. -/
theorem reciprocal_chart_presentation :
    ∃ Q : k[X], Q ∣ X^(p*p-1) - 1 ∧
      ∃ e : (k ⊗[ℤ] chartOrder p 1) ≃ₐ[k] polynomialGluing p Q,
        (e (tensorParameter p k)).val = (X,X^p) := by
  classical
  obtain ⟨F,I,_,hk,hi,hr,_,hT⟩ := normalized_reciprocal_fiber_at_level p
  obtain ⟨Q,f,hd,hs,he,hmark⟩ := present_pair p F I _ _ hi hr hT
  let P := Q.map (algebraMap (ZMod p) k)
  let r := residueTensorEquiv p k f hs (he.trans hk)
  obtain ⟨m,hm⟩ := reciprocal_normalization_parameter p
  let c := tensorEquiv k (chartOrder p 1) (reciprocalJModel p) m
  refine ⟨P,?_,c.trans (r.trans (polynomialGluing_baseChange k p Q)),?_⟩
  · simpa only [P,Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one] using
      Polynomial.map_dvd (algebraMap (ZMod p) k) hd
  · let a := algebraMap ℤ[X] (reciprocalJModel p) X
    have hc : c (tensorParameter p k) = (1 : k) ⊗ₜ[ℤ] a := by
      exact (tensorEquiv_one k (chartOrder p 1) (reciprocalJModel p) m (rawParameter p)).trans
        (congrArg (fun v : reciprocalJModel p ↦ (1:k) ⊗ₜ[ℤ] v) hm)
    change (polynomialGluing_baseChange k p Q (r (c (tensorParameter p k)))).val = _
    rw [hc,show r (1 ⊗ₜ[ℤ] a) = 1 ⊗ₜ[ZMod p] f a from residueTensorEquiv_one_tmul ..,
      polynomialGluing_baseChange_one_tmul]
    rw [show (f a).val = _ from hmark]
    simp
theorem reciprocal_chart_branches :
    ∃ Q : k[X], Q ∣ X^(p*p-1) - 1 ∧
      ∃ e : (k ⊗[ℤ] chartOrder p 1) ≃+* polynomialGluing p Q,
        (e (tensorParameter p k)).val = (X,X^p) := by
  obtain ⟨Q,hd,e,he⟩ := reciprocal_chart_presentation p k
  exact ⟨Q,hd,e.toRingEquiv,he⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
