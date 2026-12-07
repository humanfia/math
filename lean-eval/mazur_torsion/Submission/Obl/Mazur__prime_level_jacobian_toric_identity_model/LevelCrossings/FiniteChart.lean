import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ArithmeticCharts
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry CategoryTheory Polynomial TensorProduct
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open scoped TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
private theorem tensorAtLevel_tmul (p : ℕ) [Fact p.Prime] (k A : Type*) [Field k] [CharP k p]
    [Algebra (ZMod p) k] [CommRing A] (c : k) (x : A) :
    tensorAtLevel p k A (c ⊗ₜ[ℤ] algebraMap A (atLevel p A) x) = c ⊗ₜ[ℤ] x := by
  unfold tensorAtLevel
  apply +allowSynthFailures IsLocalization.tensorProductEquivOfMapIncludeRight_tmul
attribute [local instance 2100] Algebra.toModule
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Algebra (ZMod p) k]
abbrev rawFiniteParameter : chartOrder p 0 := MarkedModularOrders.polynomialMap (sourceParameter p)⁻¹ X
abbrev tensorFiniteParameter : k ⊗[ℤ] chartOrder p 0 := (1:k) ⊗ₜ[ℤ] rawFiniteParameter p
/-- One presentation exhibits both geometric components as affine k-lines
and identifies their maps to the finite j-line. -/
theorem finite_chart_presentation :
    ∃ Q : (ZMod p)[X], Q.Separable ∧ 0<Q.natDegree ∧ Q ∣ X-X^(p*p) ∧
      ∃ e : (k ⊗[ℤ] chartOrder p 0) ≃ₐ[k] polynomialGluing p (Q.map (algebraMap (ZMod p) k)),
        (e (tensorFiniteParameter p k)).val = (X,X^p) := by
  obtain ⟨Q,f,hQ,hn,hd,hs,hk,hmark⟩ := reduced_crossing_polynomial p
  obtain ⟨m,hm⟩ := finite_normalization_parameter p
  let a := algebraMap ℤ[X] (primeFiniteJModel p) X
  let c := Algebra.TensorProduct.congr (R := ℤ) (AlgEquiv.refl (R := k) (A₁ := k)) m.toIntAlgEquiv
  let loc := tensorAtLevel p k (primeFiniteJModel p)
  let r := residueTensorEquiv p k f hs hk
  let e := (c.trans loc.symm).trans (r.trans (polynomialGluing_baseChange k p Q))
  have h₁ : c (tensorFiniteParameter p k) = (1:k) ⊗ₜ[ℤ] a := by
    change (1:k) ⊗ₜ[ℤ] m (rawFiniteParameter p) = _
    exact congrArg (fun v : primeFiniteJModel p ↦ (1:k) ⊗ₜ[ℤ] v) hm
  have h₂ : loc.symm ((1:k) ⊗ₜ[ℤ] a) = (1:k) ⊗ₜ[ℤ] localizedParameter p :=
    loc.symm_apply_eq.mpr (tensorAtLevel_tmul p k (primeFiniteJModel p) 1 a).symm
  refine ⟨Q,hQ,hn,hd,e,?_⟩
  change (polynomialGluing_baseChange k p Q (r (loc.symm (c (tensorFiniteParameter p k))))).val = _
  rw [h₁,h₂,show r (1 ⊗ₜ[ℤ] localizedParameter p) = 1 ⊗ₜ[ZMod p] f (localizedParameter p)
    from residueTensorEquiv_one_tmul ..,polynomialGluing_baseChange_one_tmul,hmark]
  simp
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
