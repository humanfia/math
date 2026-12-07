/-
Adapted from: here:o016

Mixed assigned-cap earlier laws on actual physical source rows.
-/

import Submission.Lib.BR3PacketClasses.MixedRetainedScore

namespace Submission.Lib.BR3PacketClasses

open Finset
open scoped BigOperators Classical
open Submission.Lib.BR3PacketScore

/-- A canonical coefficient-to-physical mass comparison changes the
score of this SAME table by at most the fixed normalization cost. -/
theorem assigned_mass_score_le {O D : Type*} [Fintype O] [Fintype D]
    (p : O → D → ℝ) (hp : ∀ o d, 0 ≤ p o d) (hprob : ∑ o, ∑ d, p o d=1)
    (a m : O → ℝ) (wt : D → ℝ) (ell : ℝ) {C : ℝ} (hC : 0 < C)
    (hmass : ∀ o d, 0 < p o d → 0 < a o ∧ a o ≤ C^2*m o) :
    packetScoreNat p a wt ell ≤ packetScoreNat p m wt ell+3*Real.log C := by
  have hpoint (o : O) (d : D) : p o d*Real.log (a o) ≤
      p o d*Real.log (m o)+p o d*(2*Real.log C) := by
    by_cases hpos : 0 < p o d
    · have hma := hmass o d hpos
      have hm : 0 < m o := by
        by_contra hn
        have hh : C^2*m o ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg C) (not_lt.mp hn)
        linarith
      have hlog := Real.log_le_log hma.1 hma.2
      rw [Real.log_mul (pow_pos hC 2).ne' hm.ne',Real.log_pow] at hlog
      norm_num only [Nat.cast_ofNat] at hlog
      have hh := mul_le_mul_of_nonneg_left hlog (hp o d)
      nlinarith only [hh]
    · have hz : p o d=0 := le_antisymm (not_lt.mp hpos) (hp o d)
      rw [hz,zero_mul,zero_mul,zero_mul,add_zero]
  have hmean := sum_le_sum (fun o (_ : o ∈ univ) =>
    sum_le_sum (fun d (_ : d ∈ univ) => hpoint o d))
  simp only [sum_add_distrib,← Finset.sum_mul,hprob,one_mul] at hmean
  simp only [Finset.sum_mul] at hmean
  rw [packetScoreNat_eq_frozen p hp,packetScoreNat_eq_frozen p hp]
  linarith only [hmean]

namespace NumericalClasses

variable {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
  {e E F B W xi : ℝ} {pop : Finset I} {a : I → ℝ}
  {menu : MassIndex F xi → Finset K} {cap : MassIndex F xi → K → Finset I}
  {wt : MassIndex F xi → K → ℝ}

/-- The actual mixed assigned-cap law has its earlier score for physical
canonical masses too, preserving its row marginals and geometric credit. -/
theorem AssignedEarlierLaw.physical_score {J : Type*} [Fintype J]
    {C : NumericalClasses e E F B W xi pop a menu cap wt} {pi : J → ℝ}
    {parent : J → MassIndex F xi × MaximumIndex B W xi} {ret : J → Finset I}
    (T : AssignedEarlierLaw C pi parent ret) (hpi : ∀ j, 0 ≤ pi j)
    (mass : I → ℝ) {Cnorm : ℝ} (hCnorm : 0 < Cnorm)
    (hmass : ∀ i l, 0 < T.law i l → a i ≤ Cnorm^2*mass i) :
    (∑ j, Real.negMulLog (pi j))+(∑ j, pi j*C.retainedAssignedValue (parent j) (ret j)) ≤
      packetScoreNat T.law mass (fun l => wt (parent l.1).1 (T.caps l.1 l.2)) (Real.log (1/e))+
        Real.log (Fintype.card J)+xi*Real.log (1/e)/2+3*Real.log Cnorm := by
  have hs := assigned_mass_score_le T.law (T.law_nonneg hpi) T.probability a mass
    (fun l => wt (parent l.1).1 (T.caps l.1 l.2)) (Real.log (1/e)) hCnorm
    (fun i l hil => ⟨(T.support i l hil).2.2.2.2,hmass i l hil⟩)
  dsimp only [AssignedEarlierLaw.law] at hs ⊢
  linarith only [T.score,hs]

end NumericalClasses
end Submission.Lib.BR3PacketClasses
