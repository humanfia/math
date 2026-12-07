-- Adapted from this LOT tree, obligation o139, session x0595, commit 4035ac9a
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/WholeSourceEntropy.lean
-- Uses accepted BR3SigmaCandidates instead of the original owned generic bridge.

import Submission.Lib.BR3SampleSelection
import Submission.Lib.BR3PacketFinite.CoarseLabels
import Submission.Lib.BR3SigmaCandidates

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

/-- A literal finite support set bounds an observation's entropy. The
count is derived from positive samples via the accepted support API. -/
theorem entropy_le_log_finset_of_support
    {Ω A : Type*} [Fintype Ω] [Fintype A]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (x : Ω → A) (F : Finset A) (hF : ∀ ω, 0 < p ω → x ω ∈ F) :
    entropy (tableMeasure p) x ≤ Real.log (F.card : ℝ) := by
  have hsumpos : 0 < ∑ ω, p ω := by rw [hsum]; norm_num
  obtain ⟨ω₀, -, hω₀⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => hp ω)).mp hsumpos
  have hcard : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x ω₀, hF ω₀ hω₀⟩)
  have hcount (u : Unit) :
      (((Finset.univ.filter fun ω => 0 < p ω ∧ () = u).image x).card : ℝ) ≤ F.card := by
    have hsub : (Finset.univ.filter (fun ω => 0 < p ω ∧ () = u)).image x ⊆ F := by
      intro a ha
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp ha
      exact hF ω (Finset.mem_filter.mp hω).2.1
    exact_mod_cast Finset.card_le_card hsub
  have hh := Submission.Lib.BR3SampleSelection.conditional_le_log_support
    p hp hsum x (fun _ => ()) hcard hcount
  haveI := tableMeasure_probability p hp hsum
  have he := entropy_comp_injective (tableMeasure p) (Measurable.of_discrete : Measurable x)
    (fun a : A => (a, ())) (fun _ _ h => congrArg Prod.fst h)
  dsimp only [Function.comp_def] at he
  unfold conditional at hh
  dsimp only at hh
  rw [he, entropy_const (tableMeasure p) (), sub_zero] at hh
  exact hh

/-- The mean source entropy of the actual local candidate extensions is
bounded by the literal whole-class populations. Zero-current classes
need no support or entropy premise. -/
theorem mean_candidate_entropy_le_whole
    {Ω J : Type*} [Fintype Ω] [Fintype J] {T : J → Type*} [∀ j, Fintype (T j)]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [∀ j, MeasurableSpace (T j)] [∀ j, MeasurableSingletonClass (T j)]
    (π : J → ℝ) (pc : ∀ j, Ω × T j → ℝ)
    (hπ : ∀ j, 0 ≤ π j) (hpc : ∀ j z, 0 ≤ pc j z) (hpcsum : ∀ j, ∑ z, pc j z = 1)
    (whole : ∀ j, Finset (T j))
    (hwhole : ∀ j, 0 < π j → ∀ z, 0 < pc j z → z.2 ∈ whole j) :
    (∑ j, π j * entropy (tableMeasure (pc j)) Prod.snd) ≤
      ∑ j, π j * Real.log ((whole j).card : ℝ) := by
  apply Finset.sum_le_sum
  intro j _
  rcases (hπ j).eq_or_lt with hj | hj
  · simp only [← hj, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left
      (entropy_le_log_finset_of_support (pc j) (hpc j) (hpcsum j) Prod.snd
        (whole j) (hwhole j hj)) hj.le

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
