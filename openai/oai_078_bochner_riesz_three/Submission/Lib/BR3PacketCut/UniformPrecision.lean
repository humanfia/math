/-
Adapted from: here:o044

Finite packet-cut helpers developed by x0156 and x0225.
Source: Submission/Obl/br3_endpoint_packet_moment_of_positive_transport/UniformPrecision.lean,
o044 branch x0225 at 46e5a24 (with the inherited x0156 helpers).
-/

import Mathlib

/-!
The finite uniformity consequence of the sequence quantifier in packet
growth. The predicate can quantify over the whole fixed data class, so the
precision threshold is chosen before its individual inputs or windows.
-/

namespace Submission.Lib.BR3PacketCut

open Filter

/-- If every positive precision sequence tending to zero eventually has a
property, that property holds at every sufficiently small positive precision. -/
theorem exists_uniform_precision_of_sequences
    (Good : ℝ → Prop)
    (hseq : ∀ e : ℕ → ℝ, (∀ n, 0 < e n) → Tendsto e atTop (nhds 0) →
      ∀ᶠ n in atTop, Good (e n)) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℝ, 0 < e → e < e0 → Good e := by
  by_contra! hbad
  have hchoose : ∀ n : ℕ, ∃ e : ℝ,
      0 < e ∧ e < 1 / ((n : ℝ) + 1) ∧ ¬Good e := by
    intro n
    exact hbad (1 / ((n : ℝ) + 1)) (by positivity)
  choose e hepos hesmall henot using hchoose
  have helim : Tendsto e atTop (nhds 0) :=
    squeeze_zero (fun n => (hepos n).le) (fun n => (hesmall n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (hseq e hepos helim).exists
  exact henot n hn

end Submission.Lib.BR3PacketCut
