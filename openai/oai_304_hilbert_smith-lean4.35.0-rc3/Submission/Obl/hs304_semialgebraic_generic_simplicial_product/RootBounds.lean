import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.PolynomialRoots
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Algebra.MvPolynomial

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Filter
open scoped Topology

noncomputable section

/-- A sum of coefficient norms gives a convenient continuous upper bound for
Cauchy's root bound. -/
theorem cauchyBound_le_coeff_sum {𝕜 : Type*} [NormedField 𝕜] (Q : Polynomial 𝕜) :
    Q.cauchyBound ≤
      (∑ k ∈ Finset.range Q.natDegree, ‖Q.coeff k‖₊) / ‖Q.leadingCoeff‖₊ + 1 := by
  unfold Polynomial.cauchyBound
  apply add_le_add _ le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sup_le fun k hk =>
    Finset.single_le_sum (f := fun i => ‖Q.coeff i‖₊) (fun i hi => bot_le) hk

/-- Root bound for a polynomial family at a parameter where its leading
coefficient remains nonzero. -/
theorem polynomial_family_root_norm_lt {𝕜 : Type*} [NormedField 𝕜]
    {ι : Type*} (P : Polynomial (MvPolynomial ι 𝕜)) (a : ι → 𝕜)
    (ha : MvPolynomial.eval a P.leadingCoeff ≠ 0) (t : 𝕜)
    (ht : Polynomial.eval₂ (MvPolynomial.eval a) t P = 0) :
    ‖t‖ < (∑ k ∈ Finset.range P.natDegree, ‖MvPolynomial.eval a (P.coeff k)‖) /
      ‖MvPolynomial.eval a P.leadingCoeff‖ + 1 := by
  let Q := P.map (MvPolynomial.eval a)
  have hQlead : Q.leadingCoeff = MvPolynomial.eval a P.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ ha
  have hQ : Q ≠ 0 := by
    intro h
    have := congrArg Polynomial.leadingCoeff h
    exact ha (by simpa [hQlead] using this)
  have htQ : Q.IsRoot t := by simpa [Q, Polynomial.IsRoot.def, Polynomial.eval_map] using ht
  have hbound := htQ.norm_lt_cauchyBound hQ |>.trans_le (cauchyBound_le_coeff_sum Q)
  have hdeg : Q.natDegree = P.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ ha
  rw [hdeg, hQlead] at hbound
  simp only [Q, Polynomial.coeff_map] at hbound
  have hreal := (NNReal.coe_lt_coe).mpr hbound
  simpa only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_sum, coe_nnnorm,
    NNReal.coe_one] using hreal

/-- Roots stay uniformly bounded near any parameter where the leading
coefficient is nonzero. No simplicity assumption is needed. -/
theorem polynomial_family_roots_locally_bounded {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} [Fintype ι] (P : Polynomial (MvPolynomial ι 𝕜)) (a : ι → 𝕜)
    (ha : MvPolynomial.eval a P.leadingCoeff ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ x in 𝓝 a, ∀ t : 𝕜,
      Polynomial.eval₂ (MvPolynomial.eval x) t P = 0 → ‖t‖ < R := by
  let B : (ι → 𝕜) → ℝ := fun x =>
    (∑ k ∈ Finset.range P.natDegree, ‖MvPolynomial.eval x (P.coeff k)‖) /
      ‖MvPolynomial.eval x P.leadingCoeff‖ + 1
  have hlead : Continuous (fun x : ι → 𝕜 => MvPolynomial.eval x P.leadingCoeff) :=
    P.leadingCoeff.continuous_eval
  have hB : ContinuousAt B a := by
    apply ContinuousAt.add _ continuousAt_const
    apply ContinuousAt.div _ hlead.continuousAt.norm (norm_ne_zero_iff.mpr ha)
    exact (continuous_finsetSum _ fun k hk => (P.coeff k).continuous_eval.norm).continuousAt
  have hBa : 0 ≤ B a := by dsimp [B]; positivity
  refine ⟨B a + 1, by linarith, ?_⟩
  have h₁ : ∀ᶠ x in 𝓝 a, B x < B a + 1 :=
    hB (Iio_mem_nhds (lt_add_one (B a)))
  have h₂ : ∀ᶠ x in 𝓝 a, MvPolynomial.eval x P.leadingCoeff ≠ 0 :=
    hlead.continuousAt.eventually_ne ha
  filter_upwards [h₁, h₂] with x hx hxl t ht
  exact (polynomial_family_root_norm_lt P x hxl t ht).trans hx

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
