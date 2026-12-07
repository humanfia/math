import Submission.Lib.MonopoleProjection
import Submission.Obl.Weinstein__parametricIrreducibleTransversality.AnalyticFredholm
import Submission.Obl.Weinstein__parametricIrreducibleTransversality.RegularFiber

/-! # A common regular perturbation and the regular couplings over it -/

noncomputable section
namespace Submission.Obl.Weinstein__parametricIrreducibleTransversality

open Set Function MeasureTheory
open Submission.Lib.MonopoleProjection

theorem select_regular_parameter {ι : Type*} [Countable ι] (A : ι → Chart) (δ : ℝ) (hδ : 0 < δ) :
    ∃ p : Parameters, ‖p‖ < δ ∧
      (∀ n x, x ∈ (A n).source → (A n).parameter x = p →
        Surjective (fderiv ℝ (A n).parameter x)) ∧
      ∀ᵐ r : ℝ, ∀ n x, x ∈ (A n).source → (A n).parameter x = p → (A n).coupling x = r →
        Surjective (fderiv ℝ (fun y => ((A n).parameter y, (A n).coupling y)) x) := by
  classical
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let bad (n : ι) := (A n).parameter '' {x ∈ (A n).source | ¬ Surjective (fderiv ℝ (A n).parameter x)}
  have hsard (n) : IsMeagre (bad n) := by
    apply analytic_fredholm_critical_values
    intro x hx
    exact ⟨(A n).analytic_parameter x hx.1, (A n).fredholm x hx.1, hx.2⟩
  have hdense : Dense (⋃ n, bad n)ᶜ := dense_of_mem_residual (isMeagre_iUnion hsard)
  obtain ⟨p, hpball, hp⟩ := hdense.inter_open_nonempty (Metric.ball 0 δ)
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self hδ⟩
  have hreg (n) (x) (hx : x ∈ (A n).source) (hpx : (A n).parameter x = p) :
      Surjective (fderiv ℝ (A n).parameter x) := by
    by_contra h
    exact hp (mem_iUnion.mpr ⟨n, x, ⟨hx, h⟩, hpx⟩)
  refine ⟨p, by simpa only [Metric.mem_ball, dist_zero_right] using hpball, hreg, ?_⟩
  let crit (n : ι) := {x ∈ (A n).source | (A n).parameter x = p ∧
    ¬ Surjective (fderiv ℝ (fun y => ((A n).parameter y, (A n).coupling y)) x)}
  have hc (n) : ((A n).coupling '' crit n).Countable := by
    apply countable_couplings_on_fiber (π := (A n).parameter) (p := p)
    intro x hx
    exact ⟨hx.2.1, (A n).analytic_parameter x hx.1, (A n).analytic_coupling x hx.1,
      (A n).fredholm x hx.1, hreg n x hx.1 hx.2.1, hx.2.2⟩
  have havoid : ∀ᵐ r : ℝ, r ∉ ⋃ n, (A n).coupling '' crit n :=
    compl_mem_ae_iff.mpr ((countable_iUnion hc).measure_zero volume)
  filter_upwards [havoid] with r hr
  intro n x hx hpx hrx
  by_contra h
  exact hr (mem_iUnion.mpr ⟨n, x, ⟨hx, hpx, h⟩, hrx⟩)

end Submission.Obl.Weinstein__parametricIrreducibleTransversality
