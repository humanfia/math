import Mathlib

/-!
# Smoothness of parametric interval integrals

If `(x, s) ↦ f x s` is `C^∞` then so is `x ↦ ∫ s in a..b, f x s` (differentiation under the
integral sign, by induction on the order). The parameter space and the target live in the same
universe, so that the derivative `H →L[ℝ] F` stays in it along the induction.
-/

open Filter Topology Set MeasureTheory Metric
open scoped ContDiff

universe u

namespace Submission.Obl.hs304_smooth_identity_chart

private lemma contDiff_intervalIntegral_aux {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ProperSpace H] (a b : ℝ) (n : ℕ) :
    ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : H → ℝ → F),
      ContDiff ℝ ∞ (Function.uncurry f) → ContDiff ℝ n (fun x => ∫ s in a..b, f x s) := by
  induction n with
  | zero =>
    intro F _ _ _ f hf
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf.continuous a b
  | succ n ih =>
    intro F _ _ _ f hf
    set f' : H → ℝ → (H →L[ℝ] F) := fun x s => fderiv ℝ (fun y => f y s) x with hf'def
    have hf' : ContDiff ℝ ∞ (Function.uncurry f') := by
      have h1 : ContDiff ℝ ∞ (Function.uncurry fun (p : H × ℝ) (y : H) => f y p.2) :=
        hf.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
      exact h1.fderiv (g := fun p : H × ℝ => p.1) (n := ∞) contDiff_fst (le_of_eq (by norm_cast))
    have hdiff : ∀ x s, HasFDerivAt (fun y => f y s) (f' x s) x := fun x s =>
      ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x).hasFDerivAt
    have hderiv : ∀ x₀, HasFDerivAt (fun x => ∫ s in a..b, f x s) (∫ s in a..b, f' x₀ s) x₀ := by
      intro x₀
      obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ 1).prod isCompact_uIcc).exists_bound_of_continuousOn
        hf'.continuous.continuousOn
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (bound := fun _ => M) (closedBall_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun x =>
          (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · exact (hf.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      · exact (hf'.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · refine Eventually.of_forall fun t ht x hx => hM (x, t) ⟨hx, ?_⟩
        exact uIoc_subset_uIcc ht
      · exact intervalIntegrable_const
      · exact Eventually.of_forall fun t _ x _ => hdiff x t
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hderiv x).differentiableAt, by simp, ?_⟩
    have : fderiv ℝ (fun x => ∫ s in a..b, f x s) = fun x => ∫ s in a..b, f' x s :=
      funext fun x => (hderiv x).fderiv
    rw [this]
    exact ih (H →L[ℝ] F) f' hf'

/-- Smooth parametric interval integrals are smooth. -/
theorem contDiff_intervalIntegral {H F : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ProperSpace H] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : H → ℝ → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (a b : ℝ) :
    ContDiff ℝ ∞ (fun x => ∫ s in a..b, f x s) :=
  contDiff_infty.mpr fun n => contDiff_intervalIntegral_aux a b n F f hf

end Submission.Obl.hs304_smooth_identity_chart
