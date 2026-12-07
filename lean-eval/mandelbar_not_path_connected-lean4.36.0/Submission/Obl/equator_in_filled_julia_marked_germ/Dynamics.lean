import Submission.Port.RealIrreducible
import Submission.Seed.Mandelbar.SecondIterate
import Mathlib

open Filter Function
open LeanEval.ComplexAnalysis
open scoped Topology ComplexConjugate

namespace Submission.Obl.equator_in_filled_julia_marked_germ

lemma iterate_conj (c w : ℂ) (n : ℕ) :
    (Tantibar (conj c))^[n] (conj w) = conj ((Tantibar c)^[n] w) := by
  have h : Semiconj (conj : ℂ → ℂ) (Tantibar c) (Tantibar (conj c)) :=
    fun v => (Submission.Seed.Mandelbar.tantibar_conj c v).symm
  exact (h.iterate_right n w).symm

lemma analyticAt_even_iterate (c w : ℂ) (n : ℕ) :
    AnalyticAt ℂ ((Tantibar c)^[2 * n]) w := by
  rw [Submission.Seed.Mandelbar.iterate_two_mul]
  exact ((Submission.Seed.Mandelbar.secondIterate c).differentiable.iterate n).analyticAt w

lemma critical_five_subsequence_injective (c : ℂ)
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0)) :
    Injective (fun n : ℕ => (Tantibar c)^[5 * n] c) := by
  have hc (n : ℕ) : (Tantibar c)^[5 * n] c = (Tantibar c)^[5 * n + 1] 0 := by
    rw [iterate_succ_apply]
    simp [Tantibar]
  intro m n he
  change (Tantibar c)^[5 * m] c = (Tantibar c)^[5 * n] c at he
  rw [hc m, hc n] at he
  have := hi he
  omega

lemma critical_five_subsequence_ne (c z : ℂ)
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z) (n : ℕ) :
    (Tantibar c)^[5 * n] c ≠ z := by
  intro he
  have hn : (Tantibar c)^[5 * (n + 1)] c = (Tantibar c)^[5 * n] c := by
    rw [show 5 * (n + 1) = 5 + 5 * n by omega, iterate_add_apply, he, hz]
  have := critical_five_subsequence_injective c hi hn
  omega

lemma ten_iterate_fixed (c z : ℂ) (hz : (Tantibar c)^[5] z = z) :
    (Tantibar c)^[10] z = z := by
  rw [show 10 = 5 + 5 from rfl, iterate_add_apply, hz, hz]

lemma ten_iterate_critical_five (c : ℂ) (n : ℕ) :
    (Tantibar c)^[10] ((Tantibar c)^[5 * n] c) =
      (Tantibar c)^[5 * (n + 2)] c := by
  rw [← iterate_add_apply]
  congr 1
  omega

/-- An analytic interpolation of conjugation along the critical orbit already
intertwines the holomorphic return maps near the limiting parabolic point. -/
theorem conjugates_of_marked_tail (c z : ℂ) (h : ℂ → ℂ)
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (ha : AnalyticAt ℂ h z)
    (hm : ∀ᶠ n : ℕ in atTop,
      h ((Tantibar c)^[5 * n] c) = conj ((Tantibar c)^[5 * n] c)) :
    ∀ᶠ w : ℂ in 𝓝 z,
      h ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (h w) := by
  have ha' : AnalyticAt ℂ h ((Tantibar c)^[10] z) := by
    simpa only [ten_iterate_fixed c z hz] using ha
  have hl := ha'.comp (analyticAt_even_iterate c z 5)
  have hr := (analyticAt_even_iterate (conj c) (h z) 5).comp ha
  apply (hl.frequently_eq_iff_eventually_eq hr).mp
  have ht' : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall ?_⟩
    intro n
    exact critical_five_subsequence_ne c z hi hz n
  apply ht'.frequently
  apply Eventually.frequently
  rcases eventually_atTop.mp hm with ⟨N, hN⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  change h ((Tantibar c)^[10] ((Tantibar c)^[5 * n] c)) =
    (Tantibar (conj c))^[10] (h ((Tantibar c)^[5 * n] c))
  rw [ten_iterate_critical_five, hN n hn, iterate_conj, ten_iterate_critical_five,
    hN (n + 2) (by omega)]

end Submission.Obl.equator_in_filled_julia_marked_germ
