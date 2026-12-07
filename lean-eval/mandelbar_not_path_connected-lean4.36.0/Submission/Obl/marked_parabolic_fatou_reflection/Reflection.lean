import Submission.Port.RealIrreducible
import Submission.Obl.normalized_fatou_coordinates_five.Main

open Complex Filter Topology Set
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.marked_parabolic_fatou_reflection

/-- Conjugating the source and target preserves complex analyticity. -/
theorem analyticAt_reflected {h : ℂ → ℂ} {w : ℂ}
    (hh : AnalyticAt ℂ h (conj w)) :
    AnalyticAt ℂ (fun v => conj (h (conj v))) w := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have ht := Complex.continuous_conj.tendsto w
  filter_upwards [ht.eventually
    (Complex.analyticAt_iff_eventually_differentiableAt.mp hh)] with v hv
  exact differentiableAt_conj_conj_iff.mpr hv

/-- The marked critical sequence determines any analytic germ at its limit. -/
theorem eventuallyEq_of_marked {c z : ℂ} {f g : ℂ → ℂ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (he : ∀ᶠ n : ℕ in atTop, f ((Tantibar c)^[5 * n] c) =
      g ((Tantibar c)^[5 * n] c)) : f =ᶠ[𝓝 z] g := by
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  have ht' : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝[≠] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨ht, Eventually.of_forall fun n =>
      normalized_fatou_coordinates_five.iterate_c_ne hi hz (5 * n)⟩
  exact ht'.frequently he.frequently

/-- Marking forces the antiholomorphic germ `conj ∘ h` to be an involution. -/
theorem marked_reflection_involution {c z : ℂ} {h : ℂ → ℂ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hh : AnalyticAt ℂ h z) (hhz : h z = conj z)
    (hm : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      h ((Tantibar c)^[5 * n] c) = conj ((Tantibar c)^[5 * n] c)) :
    ∀ᶠ w in 𝓝 z, conj (h (conj (h w))) = w := by
  have hha : AnalyticAt ℂ (fun v => conj (h (conj v))) (h z) := by
    apply analyticAt_reflected
    simpa only [hhz, conj_conj] using hh
  apply eventuallyEq_of_marked hi hz ht (hha.comp hh) analyticAt_id
  obtain ⟨N, hN⟩ := hm
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [Function.comp_apply, hN n hn, conj_conj, id_eq]

/-- The marked reflection also commutes with the odd return as a germ. -/
theorem marked_reflection_commutes {c z : ℂ} {h : ℂ → ℂ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hh : AnalyticAt ℂ h z) (_hhz : h z = conj z)
    (hm : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      h ((Tantibar c)^[5 * n] c) = conj ((Tantibar c)^[5 * n] c)) :
    ∀ᶠ w in 𝓝 z, conj (h ((Tantibar c)^[5] w)) =
      (Tantibar c)^[5] (conj (h w)) := by
  obtain ⟨Q, hQ⟩ := normalized_fatou_coordinates_five.exists_Q c
  have hQz : Q.eval z = conj z := by
    have he := congrArg conj ((hQ z).symm.trans hz)
    simpa only [conj_conj] using he
  have hleft : AnalyticAt ℂ (fun w => conj (h ((Tantibar c)^[5] w))) z := by
    have hha : AnalyticAt ℂ (fun v => conj (h (conj v))) (Q.eval z) := by
      apply analyticAt_reflected
      simpa only [hQz, conj_conj] using hh
    simpa only [Function.comp_def, hQ] using
      hha.comp (f := fun w : ℂ => Q.eval w) (Q.differentiable.analyticAt z)
  have hright : AnalyticAt ℂ (fun w => (Tantibar c)^[5] (conj (h w))) z := by
    have hQa := analyticAt_reflected (Q.differentiable.analyticAt (conj (h z)))
    simpa only [Function.comp_def, hQ] using hQa.comp hh
  apply eventuallyEq_of_marked hi hz ht hleft hright
  obtain ⟨N, hN⟩ := hm
  filter_upwards [eventually_ge_atTop N] with n hn
  have hstep : (Tantibar c)^[5] ((Tantibar c)^[5 * n] c) =
      (Tantibar c)^[5 * (n + 1)] c := by
    rw [← Function.iterate_add_apply, show 5 + 5 * n = 5 * (n + 1) by omega]
  rw [hN n hn, conj_conj, hstep, hN (n + 1) (by omega), conj_conj]

end Submission.Obl.marked_parabolic_fatou_reflection
