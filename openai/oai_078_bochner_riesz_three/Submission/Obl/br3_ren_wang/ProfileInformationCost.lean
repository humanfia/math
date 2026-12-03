-- From this LOT tree, o005/x0093, origin/x0093 at eeb2f24b.
-- x0114 extends the information bound to negative k, preserving the former API.
import Submission.Obl.br3_ren_wang.ProfileChainCost
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Product

namespace Submission.Obl.br3_ren_wang.ProfileFunctional

open Finset MeasureTheory
open scoped BigOperators
open Submission.Lib.BR3HalfProfile (envelope)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (mutual_ge_sum_windows')

/-- Actual conditional information window estimates, on any current
probability law, give a cut-cost bound on the original line information.
The partition error is paid once and the window errors are summed
explicitly. The point and window labels may depend on the configuration. -/
theorem information_cut_cost_general
    {Ω S U V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace U] [MeasurableSpace V]
    [Fintype S] [Fintype U] [Fintype V]
    [MeasurableSingletonClass S] [MeasurableSingletonClass U] [MeasurableSingletonClass V]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Λ : Ω → S} (hΛ : Measurable Λ)
    (pt : ℕ → Ω → U) (hpt : ∀ i, Measurable (pt i))
    (g : ℕ → Ω → V) (hg : ∀ i, Measurable (g i)) (J : ℕ)
    (parent : ℕ → U → U)
    (hparent : ∀ i < J, ∀ ω, pt i ω = parent i (pt (i + 1) ω))
    (window : ℕ → S × U → V)
    (hwindow : ∀ i < J, ∀ ω, g i ω = window i (Λ ω, pt i ω))
    (h : ℝ → ℝ) (x D E : ℕ → ℝ) {k εP εI : ℝ}
    (hkhalf : k ≤ 1 / 2) (hεP : 0 ≤ εP)
    (hx : ∀ i j : ℕ, i ≤ j → j ≤ J → x i ≤ x j)
    (hD : ∀ i j : ℕ, i ≤ j → j < J → D i ≤ D j)
    (hupper : ∀ i : ℕ, i < J → h (x (i + 1)) - h (x i) ≤
      (D i + εP) * (x (i + 1) - x i))
    (hinfo : ∀ i : ℕ, i < J →
      (x (i + 1) - x i) * envelope k (D i) -
          εI * (x (i + 1) - x i) - E i ≤
        information μ (g i) (pt (i + 1)) (pt i)) :
    ∃ u v : ℕ, u ≤ v ∧ v ≤ J ∧
      windowCost h k (x 0) (x J) (x u) (x v) -
          (εP + εI) * (x J - x 0) - (∑ i ∈ range J, E i) ≤
        mutualInformation μ Λ (pt J) := by
  obtain ⟨u, v, huv, hvJ, hcost⟩ := cut_cost_of_monotone_partition_general h x D J hkhalf hεP hx hD hupper
  have htotal : (∑ i ∈ range J, (x (i + 1) - x i)) = x J - x 0 := by
    rw [← Nat.Ico_zero_eq_range J]
    exact sum_Ico_sub (fun i => x i) (Nat.zero_le J)
  have hsum := sum_le_sum (s := range J) (fun i hi => hinfo i (mem_range.mp hi))
  have htotal' := htotal
  rw [sum_sub_distrib] at htotal'
  have hsum' : (∑ i ∈ range J, (x (i + 1) - x i) * envelope k (D i)) -
      εI * (x J - x 0) - (∑ i ∈ range J, E i) ≤
        ∑ i ∈ range J, information μ (g i) (pt (i + 1)) (pt i) := by
    simpa only [sum_sub_distrib, ← mul_sum, htotal'] using hsum
  have hchain := mutual_ge_sum_windows' μ hΛ pt hpt g hg J parent hparent window hwindow
  refine ⟨u, v, huv, hvJ, ?_⟩
  nlinarith only [hcost, hsum', hchain]

/-- Compatibility form at a nonnegative envelope parameter. -/
theorem information_cut_cost
    {Ω S U V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace U] [MeasurableSpace V]
    [Fintype S] [Fintype U] [Fintype V]
    [MeasurableSingletonClass S] [MeasurableSingletonClass U] [MeasurableSingletonClass V]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Λ : Ω → S} (hΛ : Measurable Λ)
    (pt : ℕ → Ω → U) (hpt : ∀ i, Measurable (pt i))
    (g : ℕ → Ω → V) (hg : ∀ i, Measurable (g i)) (J : ℕ)
    (parent : ℕ → U → U)
    (hparent : ∀ i < J, ∀ ω, pt i ω = parent i (pt (i + 1) ω))
    (window : ℕ → S × U → V)
    (hwindow : ∀ i < J, ∀ ω, g i ω = window i (Λ ω, pt i ω))
    (h : ℝ → ℝ) (x D E : ℕ → ℝ) {k εP εI : ℝ}
    (hk : 0 ≤ k) (hkhalf : k ≤ 1 / 2) (hεP : 0 ≤ εP)
    (hx : ∀ i j : ℕ, i ≤ j → j ≤ J → x i ≤ x j)
    (hD : ∀ i j : ℕ, i ≤ j → j < J → D i ≤ D j)
    (hupper : ∀ i : ℕ, i < J → h (x (i + 1)) - h (x i) ≤
      (D i + εP) * (x (i + 1) - x i))
    (hinfo : ∀ i : ℕ, i < J →
      (x (i + 1) - x i) * envelope k (D i) -
          εI * (x (i + 1) - x i) - E i ≤
        information μ (g i) (pt (i + 1)) (pt i)) :
    ∃ u v : ℕ, u ≤ v ∧ v ≤ J ∧
      windowCost h k (x 0) (x J) (x u) (x v) -
          (εP + εI) * (x J - x 0) - (∑ i ∈ range J, E i) ≤
        mutualInformation μ Λ (pt J) := by
  exact information_cut_cost_general μ hΛ pt hpt g hg J parent hparent window hwindow
    h x D E hkhalf hεP hx hD hupper hinfo

end Submission.Obl.br3_ren_wang.ProfileFunctional
