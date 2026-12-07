import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_basin_antiquadratic_cover.QuadraticChart
import Submission.Seed.Mandelbar.SecondIterate

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.characteristic_basin_antiquadratic_cover

/-- Only the simple connectivity and the unbranched first four steps of the cycle
are needed to obtain the complete analytic double-cover model. -/
theorem cover_of_fourth_bijOn {c : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hsc : IsSimplyConnected U) (hne : U ≠ univ) (hc : c ∈ U)
    (hfour : BijOn ((Tantibar c)^[4]) U ((Tantibar c) ⁻¹' U)) :
    ∃ a b : OpenPartialHomeomorph ℂ ℂ,
      c ∈ U ∧ a.source = U ∧ a.target = ball (0 : ℂ) 1 ∧
      AnalyticOnNhd ℂ (fun w => a w) a.source ∧
      AnalyticOnNhd ℂ (fun w => a.symm w) a.target ∧
      b.source = U ∧ b.target = ball (0 : ℂ) 1 ∧
      AnalyticOnNhd ℂ (fun w => b w) b.source ∧
      AnalyticOnNhd ℂ (fun w => b.symm w) b.target ∧ b c = 0 ∧
      MapsTo ((Tantibar c)^[5]) U U ∧
      (∀ w ∈ U, b ((Tantibar c)^[5] w) = (conj (a w)) ^ 2) := by
  obtain ⟨q, b, hqs, hqt, hqa, hqi, hbs, hbt, hba, hbi, hb0, he⟩ :=
    quadratic_preimage_chart hU hsc hne hc
  have hfd : Differentiable ℂ ((Tantibar c)^[4]) := by
    rw [show 4 = 2 * 2 from rfl, Submission.Seed.Mandelbar.iterate_two_mul]
    exact (Polynomial.differentiable _).iterate 2
  have hqd : DifferentiableOn ℂ (fun w => q w) ((Tantibar c) ⁻¹' U) :=
    hqs ▸ hqa.differentiableOn
  have hqI : InjOn (fun w => q w) ((Tantibar c) ⁻¹' U) := hqs ▸ q.injOn
  have hqM : MapsTo (fun w => q w) ((Tantibar c) ⁻¹' U) (ball (0 : ℂ) 1) :=
    hqs ▸ hqt ▸ q.mapsTo
  have hqS : SurjOn (fun w => q w) ((Tantibar c) ⁻¹' U) (ball (0 : ℂ) 1) :=
    hqs ▸ hqt ▸ q.surjOn
  let A : ℂ → ℂ := fun w => q ((Tantibar c)^[4] w)
  have hAd : DifferentiableOn ℂ A U := hqd.comp hfd.differentiableOn hfour.mapsTo
  have hAi : InjOn A U := hqI.comp hfour.injOn hfour.mapsTo
  have hAm : MapsTo A U (ball (0 : ℂ) 1) := hqM.comp hfour.mapsTo
  have hAs : SurjOn A U (ball (0 : ℂ) 1) := hqS.comp hfour.surjOn
  obtain ⟨a, has, hat, haeq, haa, hai⟩ := analytic_chart_of_injOn hU hAd hAi
  refine ⟨a, b, hc, has, hat.trans (hAs.image_eq_of_mapsTo hAm), haa, hai,
    hbs, hbt, hba, hbi, hb0, ?_, ?_⟩
  · intro w hw
    change (Tantibar c)^[4 + 1] w ∈ U
    rw [Function.iterate_succ_apply']
    exact hfour.mapsTo hw
  · intro w hw
    change b ((Tantibar c)^[4 + 1] w) = (conj (a w)) ^ 2
    rw [Function.iterate_succ_apply', he, haeq]

end Submission.Obl.characteristic_basin_antiquadratic_cover
