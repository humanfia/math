/-
Adapted from: here:o016

Explicit assigned-cap tables and retained numerical class scores.
-/

import Submission.Lib.BR3PacketClasses.AssignedTable

namespace Submission.Lib.BR3PacketClasses

open Finset
open scoped BigOperators Classical

/-- The exact uniform assigned-cap table has the retained earlier score,
with only the logarithmic WHOLE/retained population loss. No lower bound
on an individual assigned cap's retention fraction is assumed. -/
theorem assignedTable_retained_score {I K L : Type*} [Fintype I] [Fintype L]
    [DecidableEq I] [DecidableEq K]
    (whole ret : Finset I) (E : I → K) (κ : L → K)
    (hinj : Function.Injective κ) (hcov : ∀ i ∈ whole, ∃ l, κ l=E i)
    (hret : ret ⊆ whole) (hne : ret.Nonempty)
    (m : I → ℝ) (wt : L → ℝ) {ell g xi m0 : ℝ}
    (hm0 : 0 < m0) (hm : ∀ i ∈ ret, m0 ≤ m i)
    (hcap : ∀ l, (ret.filter (fun i => E i=κ l)).Nonempty →
      g*ell-xi*ell ≤ Real.log ((whole.filter (fun i => E i=κ l)).card : ℝ)+ell*wt l) :
    Real.log (whole.card : ℝ)+(3/2 : ℝ)*Real.log m0+g*ell/2-
        (3/2 : ℝ)*Real.log ((whole.card : ℝ)/ret.card) ≤
      Submission.Lib.BR3PacketScore.packetScoreNat (assignedTable ret E κ) m wt ell+xi*ell/2 := by
  classical
  let nf := fun l => ((whole.filter (fun i => E i=κ l)).card : ℝ)
  let rf := fun l => ((ret.filter (fun i => E i=κ l)).card : ℝ)
  have hcovret : ∀ i ∈ ret, ∃ l, κ l=E i := fun i hi => hcov i (hret hi)
  have hn : ∀ l ∈ univ, 0 ≤ nf l := fun l _ => Nat.cast_nonneg _
  have hr : ∀ l ∈ univ, 0 ≤ rf l := fun l _ => Nat.cast_nonneg _
  have hsub : ∀ l ∈ univ, rf l ≤ nf l := by
    intro l _
    exact Nat.cast_le.mpr (card_le_card (show ret.filter (fun i => E i=κ l) ⊆
      whole.filter (fun i => E i=κ l) from
      fun i hi => mem_filter.mpr ⟨hret (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩))
  have hNF : (∑ l, nf l)=(whole.card : ℝ) :=
    sum_assigned_fiber_card hinj hcov (hne.mono hret)
  have hRF : (∑ l, rf l)=(ret.card : ℝ) := sum_assigned_fiber_card hinj hcovret hne
  have hN : 0 < (ret.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hscalar := Submission.Lib.BR3PacketFinite.retained_packet_score_ge univ nf rf
    (fun l => ell*wt l) hn hr hsub (by rw [hRF];exact hN) (m:=m0)
    (fun l _ hl => hcap l (card_pos.mp (Nat.cast_pos.mp hl)))
  rw [hNF,hRF] at hscalar
  have hscore := assignedTable_score hinj hcovret hne m wt ell
  have hlog (i : I) (hi : i ∈ ret) : Real.log m0 ≤ Real.log (m i) :=
    Real.log_le_log hm0 (hm i hi)
  have hmass : Real.log m0 ≤ ∑ i ∈ ret, (1/(ret.card : ℝ))*Real.log (m i) := by
    have hs := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hlog i hi)
      (show 0 ≤ 1/(ret.card : ℝ) by positivity))
    have hc : (∑ i ∈ ret, (1/(ret.card : ℝ))*Real.log m0)=Real.log m0 := by
      rw [sum_const,nsmul_eq_mul]
      field_simp
    rwa [hc] at hs
  change _ ≤ Real.log ret.card+(3/2 : ℝ)*Real.log m0+
    (1/2 : ℝ)*∑ l, (rf l/ret.card)*(Real.log (rf l)+ell*wt l) at hscalar
  change Submission.Lib.BR3PacketScore.packetScoreNat (assignedTable ret E κ) m wt ell =
    Real.log ret.card+(3/2 : ℝ)*(∑ i ∈ ret, (1/(ret.card : ℝ))*Real.log (m i))+
      (1/2 : ℝ)*∑ l, (rf l/ret.card)*(Real.log (rf l)+ell*wt l) at hscore
  nlinarith only [hscalar,hscore,hmass]

end Submission.Lib.BR3PacketClasses
