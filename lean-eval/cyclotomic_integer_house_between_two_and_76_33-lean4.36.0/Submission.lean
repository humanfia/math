import Mathlib
import Submission.Classification
import Submission.ConductorLargeOrbit
import Submission.CubicOrbit
import Submission.LargeOrbit
import Submission.LogMoment
import Submission.QuarticOrbit
import Submission.SmallFiveCross
import Submission.SmallOddSquarefreeComplete

open NumberField

namespace Submission

theorem cyclotomic_integer_house_between_two_and_76_33 {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K] {β : K}
    (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K) :
    (2 < house β ∧ house β < (76 : ℝ) / 33) →
      house β = (Real.sqrt 7 + Real.sqrt 3) / 2 ∨
      house β = Real.sqrt 5 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) ∨
      house β = (1 + Real.sqrt 5) / Real.sqrt 2 ∨
      house β = (1 + Real.sqrt 13) / 2 := by
  intro hβ_bounds
  rcases Classification.cosine_or_galois_extremal_pair
      n hβ_int hβ_real hβ_bounds with hcosine | hopposite
  · exact Or.inr (Or.inr (Or.inl hcosine))
  · obtain ⟨ι, g, hpos, hneg, hmin, hmax⟩ := hopposite
    have hg_ne : g β ≠ β := by
      intro hg
      have hmap := congrArg ι hg
      have hre := congrArg Complex.re hmap
      linarith
    by_cases horbit : ∀ a : K ≃ₐ[ℚ] K, a β = β ∨ a β = g β
    · exact Classification.conclusion_of_two_element_galois_orbit
        n hβ_int hβ_real hβ_bounds g hg_ne horbit
    push Not at horbit
    obtain ⟨a, ha_ne, hag_ne⟩ := horbit
    by_cases horbit3 : ∀ b : K ≃ₐ[ℚ] K,
        b β = β ∨ b β = g β ∨ b β = a β
    · exact (CubicOrbit.no_exact_three_element_galois_orbit
        n hβ_int hβ_real hβ_bounds ι g a hpos hneg hmin hmax
        hg_ne ha_ne hag_ne horbit3).elim
    push Not at horbit3
    obtain ⟨b, hb_ne, hbg_ne, hba_ne⟩ := horbit3
    by_cases horbit4 : ∀ c : K ≃ₐ[ℚ] K,
        c β = β ∨ c β = g β ∨ c β = a β ∨ c β = b β
    · exact QuarticOrbit.conclusion_of_exact_four_element_galois_orbit
        n hβ_int hβ_real hβ_bounds ι g a b hpos hneg hmin hmax
        hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne horbit4
    push Not at horbit4
    obtain ⟨c, hc_ne, hcg_ne, hca_ne, hcb_ne⟩ := horbit4
    have hMtrace :=
      LogMoment.normalized_second_moment_lt_39_div_10_of_three_images
        n hβ_int hβ_real hβ_bounds.2 ι g a hg_ne ha_ne hag_ne
    have hM :
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < (39 : ℝ) / 10 := by
      rw [Cassels.absolute_moment_eq_normalized_second_moment_of_real
        n hβ_real ι]
      exact hMtrace
    exact
      ConductorLargeOrbit.conclusion_of_small_odd_squarefree_step
        (@SmallOddSquarefreeComplete.small_odd_squarefree_step)
        n hβ_int hβ_real hβ_bounds ι hM g a b c
          hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne
          hc_ne hcg_ne hca_ne hcb_ne

end Submission
