-- Adapted from this LOT tree, obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- session x0227, branch x0227, commit 813bd77, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Synthesis.lean.
-- Only the namespace and the module paths were changed (and, where noted, the class bounds).
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet
import Submission.Obl.br3_restricted_root_packet_bounds.GramRows

/-!
Uniform synthesis estimates for the finite model. The analytic Gram bound and
the packing estimate are imported from accepted obligation o043. In particular,
the windows may be chosen independently at every site.
-/

namespace Submission.Obl.br3_packet_preliminary_rate

open Finset MeasureTheory
open scoped BigOperators ContDiff ComplexConjugate

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Summing the accepted packing estimate over the fixed separation colors
gives a Gram row bound for a colored family. -/
theorem colored_gram_row_bound {ι κ H : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V X : ι → Plane) (col : ι → κ) (g : ι → H) {ρ K D : ℝ}
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hsep : ∀ i j, i ≠ j → col i = col j →
      ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖)
    (m : ℕ)
    (hgram : ∀ i j, ‖inner ℂ (g i) (g j)‖ ≤
      if ‖V i - V j‖ ≤ K * ρ then
        D / (1 + ‖X i - X j‖ / ρ) ^ (m + 3) else 0) :
    ∀ i, ∑ j, ‖inner ℂ (g i) (g j)‖ ≤
      Fintype.card κ * (D * (800 * (8 * K + 2) ^ 2)) := by
  classical
  intro i
  let f : ι → ℝ := fun j => if ‖V i - V j‖ ≤ K * ρ then
    D / (1 + ‖X i - X j‖ / ρ) ^ (m + 3) else 0
  have hcolor (k : κ) : ∑ j ∈ univ.filter (fun j => col j = k), f j ≤
      D * (800 * (8 * K + 2) ^ 2) := by
    let s : Finset ι := univ.filter (fun j => col j = k ∧ ‖V i - V j‖ ≤ K * ρ)
    have hs (j : ι) (hj : j ∈ s) :
        col j = k ∧ ‖V j - V i‖ ≤ K * ρ := by
      simpa only [s, mem_filter, mem_univ, true_and, norm_sub_rev] using hj
    have hpack := br3_restricted_root_packet_bounds.sum_phase_space_decay_le
      s V X hρ hK
      (fun j hj l hl hjl => hsep j l hjl ((hs j hj).1.trans (hs l hl).1.symm))
      (V i) (X i) (fun j hj => (hs j hj).2) m
    calc
      _ = D * ∑ j ∈ s, 1 / (1 + ‖X j - X i‖ / ρ) ^ (m + 3) := by
        simp only [f, s, sum_filter, mul_sum]
        apply sum_congr rfl
        intro j _
        by_cases hc : col j = k <;>
          by_cases hn : ‖V i - V j‖ ≤ K * ρ <;>
          simp [hc, hn, norm_sub_rev, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpack hD
  calc
    _ ≤ ∑ j, f j := sum_le_sum fun j _ => hgram i j
    _ = ∑ k, ∑ j ∈ univ.filter (fun j => col j = k), f j := by
      symm
      exact sum_fiberwise_of_maps_to (fun j _ => mem_univ (col j)) f
    _ ≤ ∑ _k : κ, D * (800 * (8 * K + 2) ^ 2) := sum_le_sum fun k _ => hcolor k
    _ = _ := by simp

/-- Colored synthesis Bessel with the same uniform Gram row constant. -/
theorem colored_synthesis_bessel {ι κ H : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V X : ι → Plane) (col : ι → κ) (g : ι → H) {ρ K D : ℝ}
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hsep : ∀ i j, i ≠ j → col i = col j →
      ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖)
    (m : ℕ)
    (hgram : ∀ i j, ‖inner ℂ (g i) (g j)‖ ≤
      if ‖V i - V j‖ ≤ K * ρ then
        D / (1 + ‖X i - X j‖ / ρ) ^ (m + 3) else 0)
    (co : EuclideanSpace ℂ ι) :
    ‖∑ i, co i • g i‖ ^ 2 ≤
      (Fintype.card κ * (D * (800 * (8 * K + 2) ^ 2))) * ∑ i, ‖co i‖ ^ 2 :=
  Submission.Lib.BR3Packet.packet_synthesis_bessel g (by positivity)
    (colored_gram_row_bound V X col g hρ hK hD hsep m hgram) co

end Submission.Obl.br3_packet_preliminary_rate
