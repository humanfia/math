import Submission.P2M.Context_6ead44efe5294621ab7fa38b8f0d553a
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Order
                                                         
                                      

open Filter Topology

theorem _root_.P2M_Sol_219a0893b81244ba88422532563a34ff.solution (f : ℂ → ℂ) (a c : ℂ) (n : ℕ)
    (hf : AnalyticAt ℂ f a) (hfa : f a ≠ 0) (hn : n ≠ 0)
    (hc : c ^ n = f a) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a = c ∧
      ∀ᶠ z in 𝓝 a, g z ^ n = f z := by
  let g : ℂ → ℂ := fun z => c * (f z / f a) ^ ((n : ℂ)⁻¹)
  have hratio : AnalyticAt ℂ (fun z => f z / f a) a :=
    hf.div analyticAt_const hfa
  have hslit : f a / f a ∈ Complex.slitPlane := by
    simp [div_self hfa]
  have hg : AnalyticAt ℂ g a :=
    analyticAt_const.mul (hratio.cpow analyticAt_const hslit)
  refine ⟨g, hg, by simp [g, div_self hfa], Filter.Eventually.of_forall ?_⟩
  intro z
  dsimp [g]
  rw [mul_pow, hc, Complex.cpow_nat_inv_pow _ hn]
  exact mul_div_cancel₀ (f z) hfa

