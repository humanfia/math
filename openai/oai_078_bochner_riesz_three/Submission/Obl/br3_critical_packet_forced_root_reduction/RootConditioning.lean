/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/RootConditioning.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/RootConditioning.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.RootTest
import Submission.Lib.BR3PacketScore.LabelSplit

/-!
Finite conditioning of actual coefficient-root tables, with score loss charged
through the accepted packet-score tag calculus. The exact score identity holds
also for zero table entries, without a separate positivity convention for logs.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

theorem rootScoreNat_eq_packetScoreNat {n k : ℕ}
    (q : Fin n → Fin k → ℝ) (co : Fin n → ℂ) (γ ell : ℝ) (b a : Fin k → ℝ) :
    rootScoreNat q co γ ell b a =
      Submission.Lib.BR3PacketScore.packetScoreNat q (fun i => ‖co i‖ ^ 2)
        (fun j => apWeight γ (b j) (a j)) ell := by
  let m := fun i => ‖co i‖ ^ 2
  have ho : Submission.Lib.BR3PacketScore.obsLogSum q m =
      (∑ i, Real.negMulLog (∑ j, q i j)) +
      ∑ i, ∑ j, q i j * Real.log (m i) := by
    simp only [Submission.Lib.BR3PacketScore.obsLogSum,
      Submission.Lib.BR3PacketScore.rowMass, Real.negMulLog, mul_sub,
      Finset.sum_sub_distrib, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
    ring
  have hc : Submission.Lib.BR3PacketScore.condLogSum q m =
      (∑ i, ∑ j, q i j * Real.log (m i)) +
      ∑ i, ∑ j, q i j * Real.log ((∑ l, q l j) / q i j) := by
    have ht (i : Fin n) (j : Fin k) :
        q i j * (Real.log (m i) - Real.log (q i j / ∑ l, q l j)) =
        q i j * Real.log (m i) + q i j * Real.log ((∑ l, q l j) / q i j) := by
      have hl : Real.log ((∑ l, q l j) / q i j) =
          -Real.log (q i j / ∑ l, q l j) := by
        rw [← inv_div, Real.log_inv]
      rw [hl]
      ring
    simp only [Submission.Lib.BR3PacketScore.condLogSum,
      Submission.Lib.BR3PacketScore.colMass, ht, Finset.sum_add_distrib]
  rw [Submission.Lib.BR3PacketScore.packetScoreNat, ho, hc]
  unfold rootScoreNat
  dsimp only [m]
  ring

namespace CoefficientRootTest

noncomputable abbrev condition {S : PacketSystem} (T : CoefficientRootTest S)
    {I : Type*} [Fintype I] [DecidableEq I]
    (tag : Fin S.n → Fin T.labels → I) (v : I) : CoefficientRootTest S :=
  { T with law := Submission.Lib.BR3PacketScore.tagTable T.law tag v }

theorem condition_tag_of_pos {S : PacketSystem} {T : CoefficientRootTest S}
    {I : Type*} [Fintype I] [DecidableEq I]
    (tag : Fin S.n → Fin T.labels → I) (v : I)
    {i : Fin S.n} {j : Fin T.labels} (hij : 0 < (T.condition tag v).law i j) :
    tag i j = v := by
  by_contra h
  simpa [condition, Submission.Lib.BR3PacketScore.tagTable, h] using hij

theorem condition_valid {S : PacketSystem} {T : CoefficientRootTest S}
    (hT : T.Valid) {I : Type*} [Fintype I] [DecidableEq I]
    (tag : Fin S.n → Fin T.labels → I) (v : I)
    (hv : 0 < Submission.Lib.BR3PacketScore.tagMass T.law tag v) :
    (T.condition tag v).Valid := by
  classical
  refine ⟨?_, ?_, hT.2.2.1, ?_⟩
  · intro i j
    dsimp only [condition, Submission.Lib.BR3PacketScore.tagTable]
    split_ifs
    · exact div_nonneg (hT.1 i j) hv.le
    · exact le_rfl
  · change (∑ i, ∑ j, if tag i j = v then T.law i j /
      Submission.Lib.BR3PacketScore.tagMass T.law tag v else 0) = 1
    have he (i : Fin S.n) (j : Fin T.labels) :
        (if tag i j = v then T.law i j /
          Submission.Lib.BR3PacketScore.tagMass T.law tag v else 0) =
        (if tag i j = v then T.law i j else 0) /
          Submission.Lib.BR3PacketScore.tagMass T.law tag v := by
      split_ifs <;> simp
    simp_rw [he, ← Finset.sum_div]
    change Submission.Lib.BR3PacketScore.tagMass T.law tag v /
      Submission.Lib.BR3PacketScore.tagMass T.law tag v = 1
    exact div_self hv.ne'
  · intro i j hij
    change 0 < (if tag i j = v then T.law i j /
      Submission.Lib.BR3PacketScore.tagMass T.law tag v else 0) at hij
    split_ifs at hij with ht
    · have hq := mul_pos hij hv
      rw [div_mul_cancel₀ _ hv.ne'] at hq
      exact hT.2.2.2 i j hq
    · exact False.elim (lt_irrefl _ hij)

theorem score_le_condition_average {S : PacketSystem} {T : CoefficientRootTest S}
    (hT : T.Valid) {I : Type*} [Fintype I] [DecidableEq I]
    (tag : Fin S.n → Fin T.labels → I) (γ : ℝ) (hell : 0 < S.ℓ) :
    T.score γ ≤ (3 / 2 : ℝ) * Real.log (Fintype.card I) / S.ℓ +
      ∑ v, Submission.Lib.BR3PacketScore.tagMass T.law tag v *
        (T.condition tag v).score γ := by
  have h := Submission.Lib.BR3PacketScore.packetScoreNat_le_tag_split
    (B := tag) hT.1 hT.2.1 (fun i => ‖S.co i‖ ^ 2)
    (fun j => apWeight γ (T.b j) (T.a j)) S.ℓ
  have he := Submission.Lib.BR3PacketScore.tagEntropy_le_log_card
    (B := tag) hT.1 hT.2.1
  simp only [← rootScoreNat_eq_packetScoreNat] at h
  have hnat : rootScoreNat T.law S.co γ S.ℓ T.b T.a ≤
      (3 / 2 : ℝ) * Real.log (Fintype.card I) +
      ∑ v, Submission.Lib.BR3PacketScore.tagMass T.law tag v *
        rootScoreNat (T.condition tag v).law S.co γ S.ℓ T.b T.a := by
    linarith
  unfold score
  simpa only [add_div, Finset.sum_div, mul_div_assoc] using
    div_le_div_of_nonneg_right hnat hell.le

end CoefficientRootTest

end Submission.Obl.br3_critical_packet_forced_root_reduction
