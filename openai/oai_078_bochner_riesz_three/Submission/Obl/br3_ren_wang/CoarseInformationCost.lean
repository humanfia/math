import Submission.Obl.br3_ren_wang.ProfileInformationCost
import Submission.Lib.BR3PacketFinite.InformationRepayment
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Chain

namespace Submission.Obl.br3_ren_wang.ProfileFunctional

open Finset MeasureTheory
open Submission.Lib.BR3HalfProfile (envelope)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (information_eq_mutual_sub)

/-- Actual inner-window information can be charged to one COARSE line
observation. The exact price is the conditional entropy needed to recover
that inner line label from the coarse line and its spatial parent. All
information terms use the SAME current probability law. -/
theorem coarse_information_cut_cost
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
    (h : ℝ → ℝ) (x D E A : ℕ → ℝ) {k εP εI : ℝ}
    (hkhalf : k ≤ 1 / 2) (hεP : 0 ≤ εP)
    (hx : ∀ i j : ℕ, i ≤ j → j ≤ J → x i ≤ x j)
    (hD : ∀ i j : ℕ, i ≤ j → j < J → D i ≤ D j)
    (hupper : ∀ i < J, h (x (i + 1)) - h (x i) ≤
      (D i + εP) * (x (i + 1) - x i))
    (hambiguity : ∀ i < J, conditional μ (g i) (fun ω => (Λ ω, pt i ω)) ≤ A i)
    (hinfo : ∀ i < J,
      (x (i + 1) - x i) * envelope k (D i) -
        εI * (x (i + 1) - x i) - E i ≤
          information μ (g i) (pt (i + 1)) (pt i)) :
    ∃ u v : ℕ, u ≤ v ∧ v ≤ J ∧
      windowCost h k (x 0) (x J) (x u) (x v) -
        (εP + εI) * (x J - x 0) - (∑ i ∈ range J, (E i + A i)) ≤
          mutualInformation μ Λ (pt J) - mutualInformation μ Λ (pt 0) := by
  obtain ⟨u, v, huv, hvJ, hcost⟩ :=
    cut_cost_of_monotone_partition_general h x D J hkhalf hεP hx hD hupper
  have hcoarse (i : ℕ) (hi : i < J) :
      (x (i + 1) - x i) * envelope k (D i) -
        εI * (x (i + 1) - x i) - (E i + A i) ≤
          information μ Λ (pt (i + 1)) (pt i) := by
    have hc := information_comparison μ (hpt (i + 1)) (hg i) hΛ (hpt i)
    rw [information_symm μ (hpt (i + 1)) (hg i) (hpt i),
      information_symm μ (hpt (i + 1)) hΛ (hpt i)] at hc
    linarith only [hinfo i hi, hambiguity i hi, hc]
  have hsumI : (∑ i ∈ range J, information μ Λ (pt (i + 1)) (pt i)) =
      mutualInformation μ Λ (pt J) - mutualInformation μ Λ (pt 0) := by
    calc
      _ = ∑ i ∈ range J, (mutualInformation μ Λ (pt (i + 1)) - mutualInformation μ Λ (pt i)) := by
        apply sum_congr rfl
        intro i hi
        exact information_eq_mutual_sub μ hΛ (hpt (i + 1)) (hpt i)
          (parent i) (hparent i (mem_range.mp hi))
      _ = _ := sum_range_sub (fun i => mutualInformation μ Λ (pt i)) J
  have htotal : (∑ i ∈ range J, (x (i + 1) - x i)) = x J - x 0 := by
    rw [← Nat.Ico_zero_eq_range J]
    exact sum_Ico_sub (fun i => x i) (Nat.zero_le J)
  have htotal' := htotal
  rw [sum_sub_distrib] at htotal'
  have hsum := sum_le_sum (s := range J) (fun i hi => hcoarse i (mem_range.mp hi))
  rw [hsumI] at hsum
  have hsum' : (∑ i ∈ range J, (x (i + 1) - x i) * envelope k (D i)) -
      εI * (x J - x 0) - (∑ i ∈ range J, (E i + A i)) ≤
        mutualInformation μ Λ (pt J) - mutualInformation μ Λ (pt 0) := by
    simpa only [sum_sub_distrib, ← mul_sum, htotal'] using hsum
  refine ⟨u, v, huv, hvJ, ?_⟩
  linarith only [hcost, hsum']

end Submission.Obl.br3_ren_wang.ProfileFunctional
