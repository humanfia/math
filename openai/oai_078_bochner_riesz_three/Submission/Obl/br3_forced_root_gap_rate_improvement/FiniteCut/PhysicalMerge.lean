-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/PhysicalMerge.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.WinningScores
import Submission.Lib.BR3PacketScore.ScoreLogSum

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators
open Submission.Lib.BR3PacketScore

/-- Forget auxiliary copies before making a physical observation family.
The new mass is a single physical mass, and the only score cost is the
logarithm of the explicit fiber bound. Aperture labels are unchanged. -/
theorem packetScoreNat_le_physical_merge
    {O D Z : Type*} [Fintype O] [Fintype D] [Fintype Z] [DecidableEq Z]
    (ζ : O → Z) (p : O → D → ℝ) (m : O → ℝ) (m' : Z → ℝ)
    (wt : D → ℝ) (ℓ M : ℝ)
    (hp : ∀ o d, 0 ≤ p o d) (hprob : (∑ o, ∑ d, p o d) = 1)
    (hm : ∀ o, 0 ≤ m o) (hm' : ∀ z, 0 ≤ m' z)
    (hpos : ∀ o d, 0 < p o d → 0 < m o)
    (hdom : ∀ o, m o ≤ m' (ζ o)) (hℓ : 0 ≤ ℓ) (hM : 0 < M)
    (hfiber : ∀ z, ((Finset.univ.filter (fun o => ζ o = z)).card : ℝ) ≤ M) :
    packetScoreNat p m wt ℓ ≤
      packetScoreNat (coarsenTable ζ p) m' wt ℓ + (3 / 2 : ℝ) * Real.log M := by
  classical
  have hq : ∀ z d, 0 ≤ coarsenTable ζ p z d :=
    fun z d => Finset.sum_nonneg fun o _ => hp o d
  have hqprob : (∑ z, ∑ d, coarsenTable ζ p z d) = 1 := by
    have h := sum_table_mul_comp ζ p (fun _ _ => (1 : ℝ))
    simpa only [mul_one, hprob] using h.symm
  have hmass (z : Z) : coarsenMass ζ m z ≤ M * m' z := by
    calc
      _ ≤ ∑ _o ∈ Finset.univ.filter (fun o => ζ o = z), m' z := by
        apply Finset.sum_le_sum
        intro o ho
        simpa only [(Finset.mem_filter.mp ho).2] using hdom o
      _ = ((Finset.univ.filter (fun o => ζ o = z)).card : ℝ) * m' z := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hfiber z) (hm' z)
  have hmasspos : ∀ z d, 0 < coarsenTable ζ p z d → 0 < coarsenMass ζ m z := by
    intro z d hzd
    obtain ⟨o, ho, hpo⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun o _ => hp o d)).mp hzd
    exact (hpos o d hpo).trans_le
      (Finset.single_le_sum (fun o _ => hm o) ho)
  have hcomparison := packetScoreNat_le_of_mass_and_weight
    (coarsenTable ζ p) (coarsenMass ζ m) m' wt wt ℓ M 0 hq hqprob hℓ hM
    (fun z d hz => ⟨hmasspos z d hz, hmass z⟩) (fun _ _ _ => le_add_of_nonneg_right le_rfl)
  have hcoarsen := packetScoreNat_le_coarsen ζ p m wt ℓ hp hprob hm hpos
  simpa only [mul_zero, add_zero] using hcoarsen.trans hcomparison

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
