/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/AffordableConicNet.lean.
   General conic-factor library export; the proofs are our own. -/
import Submission.Lib.K4ConicFactorNets.ConicParameterNet
import Submission.Lib.K4ConicFactorNets.ConicNetBudget

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

open MvPolynomial Polynomial Set

set_option maxRecDepth 4096 in
/-- A finite GLOBAL conic menu with an explicit fixed-power price.
The polynomial and the ambient family may vary arbitrarily; the constant
is fixed by its degree alone. The input is a genuine common conic-graph
domain, not conditional domination by a fine velocity palette. -/
theorem exists_affordable_conic_parameter_net (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι]
      (P : MvPolynomial (Fin 2) ℝ) (b c : ι → Polynomial ℝ) (g : ι → ℝ → ℝ)
      (Good : ι → Prop) (K E : ℝ),
      P.totalDegree ≤ q → 2 ≤ K → 0 ≤ E →
      (∀ i, Good i → (b i).natDegree ≤ 1 ∧ (c i).natDegree ≤ 2) →
      (∀ i, Good i → (b i).supNorm ≤ K ∧ (c i).supNorm ≤ K) →
      (∀ i, Good i → K⁻¹ ≤ |polynomialBinaryDisc (conicDiscriminant (b i) (c i))|) →
      (∀ i, Good i → ∀ x ∈ Icc (-1 : ℝ) 1, |g i x| ≤ K ∧
        (g i x)^2+(b i).eval x*g i x+(c i).eval x = 0) →
      (∀ i, Good i → ∀ x ∈ Icc (-1 : ℝ) 1, |MvPolynomial.eval ![x,g i x] P| ≤ E) →
      ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → C*K^(386*q)*E < |MvPolynomial.eval ![x,y] P| →
      ∃ S : Finset ι, S.card ≤ q ∧ (∀ i ∈ S, Good i) ∧
        ∀ i, Good i → ∃ j ∈ S, conicCoefficientDistance b c i j < K⁻¹ := by
  obtain ⟨C₀,hC₀,hnet⟩ := exists_conic_parameter_net_constant
  obtain ⟨C,hC,hbound⟩ := exists_conic_norming_power_constant q C₀ hC₀
  refine ⟨C,hC,?_⟩
  intro ι _ P b c g Good K E hP hK hE hdegree hsize hdisc hgraph hfit x y hx hy hlarge
  let M : ℝ := conicSliceCount q
  let V := conicNetVelocity C₀ M K
  let zeta := conicNetZeta C₀ M K
  have hM : 2 ≤ M := by
    change (2 : ℝ) ≤ conicSliceCount q
    exact_mod_cast conicSliceCount_ge_two q
  obtain ⟨hzeta,hV,hKV,hroot,hresult⟩ := conic_net_budgets C₀ M K hC₀ hM hK
  apply hnet q P b c g Good K V zeta E hP hK hV hKV hzeta.le hE hroot hresult
    hdegree hsize hdisc hgraph hfit x y hx hy
  exact (hbound K E hK hE).trans_lt hlarge

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
