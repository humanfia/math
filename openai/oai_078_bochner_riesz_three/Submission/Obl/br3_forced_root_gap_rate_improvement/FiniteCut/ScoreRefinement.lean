-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/ScoreRefinement.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/ScoreRefinement.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

/-
Adapted from this LOT tree, o084, session x0308, branch x0308 at 449941407bfa856d87b27f81b0263c1cc300be81.
Source: Submission/Obl/br3_gevrey_unit_population_moment/Packet/ScoreRefinement.lean
Earlier source attributions are retained. The common PacketSystem framework
is the existing owned one, and only namespace/module paths are changed.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Systems
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.PhaseEnvelope
import Submission.Lib.BR3Transport

/-! The exact cost of a deterministic finite aperture tag. The information
inequality is the accepted `tableInformation_refineTable_le`; this module
connects it to the literal packet-score normalization. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators

noncomputable def tablePacketScore {I D : Type*} [Fintype I] [Fintype D]
    (p : I → D → ℝ) (mass : I → ℝ) (wt : D → ℝ) (ell : ℝ) : ℝ :=
  (∑ i, Real.negMulLog (∑ j, p i j)) +
    (1 / 2 : ℝ) * (∑ i, ∑ j, p i j * Real.log ((∑ l, p l j) / p i j)) +
    (3 / 2 : ℝ) * (∑ i, ∑ j, p i j * Real.log (mass i)) +
    (ell / 2) * (∑ i, ∑ j, p i j * wt j)

theorem tablePacketScore_eq_information {I D : Type*} [Fintype I] [Fintype D]
    (p : I → D → ℝ) (mass : I → ℝ) (wt : D → ℝ) (ell : ℝ)
    (hp : ∀ i j, 0 ≤ p i j) :
    tablePacketScore p mass wt ell =
      (3 / 2 : ℝ) * Submission.Lib.BR3Transport.massEntropy (fun i => ∑ j, p i j) -
      (1 / 2 : ℝ) * Submission.Lib.BR3Transport.tableInformation p +
      (3 / 2 : ℝ) * (∑ i, ∑ j, p i j * Real.log (mass i)) +
      (ell / 2) * (∑ i, ∑ j, p i j * wt j) := by
  have hcond : (∑ i, ∑ j, p i j * Real.log ((∑ l, p l j) / p i j)) +
      Submission.Lib.BR3Transport.tableInformation p =
      Submission.Lib.BR3Transport.massEntropy (fun i => ∑ j, p i j) := by
    rw [Submission.Lib.BR3Transport.tableInformation_eq_sum p hp,
      ← Finset.sum_add_distrib]
    calc
      _ = ∑ i, ∑ j, -(p i j * Real.log (∑ k, p i k)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hz : p i j = 0
        · simp [hz]
        · have hij : 0 < p i j := lt_of_le_of_ne (hp i j) (Ne.symm hz)
          have hr : 0 < ∑ k, p i k := hij.trans_le
            (Finset.single_le_sum (fun k _ => hp i k) (Finset.mem_univ j))
          have hc : 0 < ∑ l, p l j := hij.trans_le
            (Finset.single_le_sum (fun l _ => hp l j) (Finset.mem_univ i))
          rw [Real.log_div hc.ne' hz, Real.log_div hz (mul_ne_zero hr.ne' hc.ne'),
            Real.log_mul hr.ne' hc.ne']
          ring
      _ = _ := by
        simp only [Finset.sum_neg_distrib, ← Finset.sum_mul,
          Submission.Lib.BR3Transport.massEntropy, Real.negMulLog, neg_mul]
  unfold tablePacketScore Submission.Lib.BR3Transport.massEntropy at *
  linarith

/-- A deterministic refinement of aperture labels loses at most half the
tag entropy. No positivity of observation masses is required at unused rows. -/
theorem tablePacketScore_le_refineTable {I D K : Type*}
    [Fintype I] [Fintype D] [Fintype K] [DecidableEq K]
    (p : I → D → ℝ) (tag : I → D → K) (mass : I → ℝ) (wt : D → ℝ) (ell : ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hsum : (∑ i, ∑ j, p i j) = 1) :
    tablePacketScore p mass wt ell ≤
      tablePacketScore (Submission.Lib.BR3Transport.refineTable p tag) mass
        (fun jk => wt jk.1) ell + (1 / 2 : ℝ) * Real.log (Fintype.card K) := by
  classical
  have hp' := Submission.Lib.BR3Transport.refineTable_nonneg p tag hp
  have hinfo := Submission.Lib.BR3Transport.tableInformation_refineTable_le p tag hp
  rw [hsum, one_mul] at hinfo
  rw [tablePacketScore_eq_information p mass wt ell hp,
    tablePacketScore_eq_information _ mass _ ell hp']
  have hrow : (fun i => ∑ jk, Submission.Lib.BR3Transport.refineTable p tag i jk) =
      fun i => ∑ j, p i j := by
    funext i
    exact Submission.Lib.BR3Transport.sum_refineTable_row p tag i
  have hmass : (∑ i, ∑ jk, Submission.Lib.BR3Transport.refineTable p tag i jk *
      Real.log (mass i)) = ∑ i, ∑ j, p i j * Real.log (mass i) := by
    simp_rw [← Finset.sum_mul, Submission.Lib.BR3Transport.sum_refineTable_row]
  have hwt : (∑ i, ∑ jk, Submission.Lib.BR3Transport.refineTable p tag i jk * wt jk.1) =
      ∑ i, ∑ j, p i j * wt j := by
    simp [Submission.Lib.BR3Transport.refineTable, Fintype.sum_prod_type,
      ite_mul]
  rw [hrow, hmass, hwt]
  linarith

/-- Relabeling the finite aperture alphabet preserves the literal score. -/
theorem tablePacketScore_reindex {I D E : Type*} [Fintype I] [Fintype D] [Fintype E]
    (e : D ≃ E) (p : I → D → ℝ) (mass : I → ℝ) (wt : D → ℝ) (ell : ℝ) :
    tablePacketScore (fun i j => p i (e.symm j)) mass (fun j => wt (e.symm j)) ell =
      tablePacketScore p mass wt ell := by
  have hs (f : D → ℝ) : (∑ j : E, f (e.symm j)) = ∑ j : D, f j := e.symm.sum_comp f
  have hsum (f : I → D → ℝ) : (∑ i, ∑ j : E, f i (e.symm j)) = ∑ i, ∑ j : D, f i j :=
    Finset.sum_congr rfl (fun i _ => hs (f i))
  unfold tablePacketScore
  simp only [hs]
  rw [hsum (fun i j => p i j * Real.log ((∑ l, p l j) / p i j)),
    hsum (fun i j => p i j * Real.log (mass i)), hsum (fun i j => p i j * wt j)]

theorem rootScoreNat_as_tablePacketScore {n k : ℕ} (p : Fin n → Fin k → ℝ)
    (co : Fin n → ℂ) (γ ell : ℝ) (b a : Fin k → ℝ) :
    rootScoreNat p co γ ell b a = tablePacketScore p (fun i => ‖co i‖ ^ 2)
      (fun j => apWeight γ (b j) (a j)) ell := rfl

theorem PacketSystem.scoreNat_as_tablePacketScore (S : PacketSystem) {k : ℕ}
    (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture) (γ : ℝ) :
    (PacketSystem.scoreNat S) γ p D = tablePacketScore p (PacketSystem.mass S)
      (fun j => apWeight γ (D j).b (D j).a) (PacketSystem.ℓ S) := rfl

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
