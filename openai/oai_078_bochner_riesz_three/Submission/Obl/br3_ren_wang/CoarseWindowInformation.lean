import Submission.Obl.br3_ren_wang.CoarseWindowAmbiguity
import Submission.Obl.br3_ren_wang.CoarseInformationCost

namespace Submission.Obl.br3_ren_wang.CoarseWindow

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

/-- Every contained ordinary window can be charged to its actual outer
line label on the SAME current law, paying only `log 121`. -/
theorem inner_information_le_outer {N a b c d : ℕ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (P : Finset Plane) (T : Plane → Finset Plane) [Nonempty (IΩ P T)]
    (μ : Measure (IΩ P T)) [IsProbabilityMeasure μ] :
    information μ (gLab N c d P T) (cLab N d P T) (cLab N c P T) ≤
      information μ (gLab N a b P T) (cLab N d P T) (cLab N c P T) + Real.log 121 := by
  have hc := information_comparison μ
    (Measurable.of_discrete : Measurable (cLab N d P T))
    (Measurable.of_discrete : Measurable (gLab N c d P T))
    (Measurable.of_discrete : Measurable (gLab N a b P T))
    (Measurable.of_discrete : Measurable (cLab N c P T))
  rw [information_symm μ (Measurable.of_discrete : Measurable (cLab N d P T))
      (Measurable.of_discrete : Measurable (gLab N c d P T)) Measurable.of_discrete,
    information_symm μ (Measurable.of_discrete : Measurable (cLab N d P T))
      (Measurable.of_discrete : Measurable (gLab N a b P T)) Measurable.of_discrete] at hc
  linarith only [hc, conditional_inner_window_le (N := N) hac hcd hdb P T μ]

/-- Actual inner-window lower bounds telescope into conditional
information for the ONE outer ordinary window, under any original-atom
probability law. Spatial and line marginals are never replaced. -/
theorem coarse_chain_information_ge {N : ℕ} {P : Finset Plane}
    {T : Plane → Finset Plane} [Nonempty (IΩ P T)]
    (μ : Measure (IΩ P T)) [IsProbabilityMeasure μ]
    (J : ℕ) (lev : ℕ → ℕ)
    (hmono : ∀ i j : ℕ, i ≤ j → j ≤ J → lev i ≤ lev j)
    (W : ℕ → ℝ)
    (hW : ∀ i < J, W i ≤ information μ (gLab N (lev i) (lev (i + 1)) P T)
      (cLab N (lev (i + 1)) P T) (cLab N (lev i) P T)) :
    (∑ i ∈ range J, W i) - (J : ℝ) * Real.log 121 ≤
      information μ (gLab N (lev 0) (lev J) P T)
        (cLab N (lev J) P T) (cLab N (lev 0) P T) := by
  let Λ := gLab N (lev 0) (lev J) P T
  have hsum := sum_le_sum (s := range J) (fun i hi => by
    have hi' := mem_range.mp hi
    exact (hW i hi').trans (inner_information_le_outer (N := N)
      (hmono 0 i (Nat.zero_le _) (by omega))
      (hmono i (i + 1) (by omega) (by omega))
      (hmono (i + 1) J (by omega) le_rfl) P T μ))
  have htel : (∑ i ∈ range J,
      information μ Λ (cLab N (lev (i + 1)) P T) (cLab N (lev i) P T)) =
      mutualInformation μ Λ (cLab N (lev J) P T) -
        mutualInformation μ Λ (cLab N (lev 0) P T) := by
    calc
      _ = ∑ i ∈ range J, (mutualInformation μ Λ (cLab N (lev (i + 1)) P T) -
          mutualInformation μ Λ (cLab N (lev i) P T)) := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        exact information_eq_mutual_sub μ Measurable.of_discrete Measurable.of_discrete
          Measurable.of_discrete (cLab N (lev i) P T)
          (cLab_nested (hmono i (i + 1) (by omega) (by omega)))
      _ = _ := sum_range_sub (fun i => mutualInformation μ Λ (cLab N (lev i) P T)) J
  have houter := information_eq_mutual_sub μ
    (Measurable.of_discrete : Measurable Λ) Measurable.of_discrete Measurable.of_discrete
    (cLab N (lev 0) P T) (cLab_nested (hmono 0 J (Nat.zero_le _) le_rfl))
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  change (∑ i ∈ range J, W i) ≤
    (∑ i ∈ range J, information μ Λ (cLab N (lev (i + 1)) P T) (cLab N (lev i) P T)) +
      (J : ℝ) * Real.log 121 at hsum
  rw [htel, ← houter] at hsum
  exact sub_le_iff_le_add.mpr hsum

end Submission.Obl.br3_ren_wang.CoarseWindow
