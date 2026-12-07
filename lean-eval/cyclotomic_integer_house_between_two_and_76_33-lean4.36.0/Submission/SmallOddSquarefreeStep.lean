import Submission.SmallFiveCases
import Submission.SmallFiveInjectiveComplete
import Submission.PrimeSelection

namespace Submission.SmallOddSquarefreeStep

open NumberField

set_option maxHeartbeats 1000000

theorem five_step
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m)
    (hlower : ∀ q : ℕ, q.Prime → Odd q → q ∣ m → q < 5)
    (hsquarefree : ∀ q : ℕ, q.Prime → Odd q → ¬q ^ 2 ∣ m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 5,
        IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 5 r f).eval₂
            (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) = β)
    (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < (39 : ℝ) / 10)
    (g a b c : K ≃ₐ[ℚ] K)
    (hg : g β ≠ β) (ha : a β ≠ β) (hag : a β ≠ g β)
    (hb : b β ≠ β) (hbg : b β ≠ g β) (hba : b β ≠ a β)
    (hc : c β ≠ β) (hcg : c β ≠ g β)
    (hca : c β ≠ a β) (hcb : c β ≠ b β) :
    β ∈ Cassels.lowerCyclotomicField (K := K) 5 m ∨
      house β ≤ 2 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  have hm :
      LowerBudget.SmallConductorShape m :=
    PrimeSelection.eq_two_pow_or_three_mul_two_pow_of_odd_primes_lt_five
      m (NeZero.ne m) hlower hsquarefree
  have hnoninj :
      ¬Function.Injective
        (Cassels.squarefreeCoeff (K := K) 5 m f) :=
    SmallFiveInjectiveComplete.five_squarefreeCoeff_not_injective
      m hpm hm f hβ hβ_int hβ_real hβ_bounds.2 ι
        g a b c hg ha hag hb hbg hba hc hcg hca hcb
  exact SmallFiveCases.conclusion_of_five_squarefreeCoeff_not_injective
    m hpm hm f hβ hβ_int hβ_real hβ_bounds ι hM
      g a b c hg ha hag hb hbg hba hc hcg hca hcb hnoninj

end Submission.SmallOddSquarefreeStep
