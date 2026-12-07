-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/ScoreReindex.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/ScoreReindex.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

import Submission.Lib.BR3PacketScore.FrozenScore

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators
open Submission.Lib.BR3PacketScore

theorem packetScoreNat_reindex
    {I J O A : Type*} [Fintype I] [Fintype J] [Fintype O] [Fintype A]
    (e : I ≃ O) (f : J ≃ A) (p : O → A → ℝ)
    (m : O → ℝ) (w : A → ℝ) (ℓ : ℝ) :
    packetScoreNat (fun i j => p (e i) (f j)) (fun i => m (e i))
      (fun j => w (f j)) ℓ = packetScoreNat p m w ℓ := by
  have hrow (o : O) : (∑ j, p o (f j)) = ∑ a, p o a := f.sum_comp _
  have hcol (a : A) : (∑ i, p (e i) a) = ∑ o, p o a :=
    e.sum_comp (fun o => p o a)
  have hdouble (g : O → A → ℝ) :
      (∑ i, ∑ j, g (e i) (f j)) = ∑ o, ∑ a, g o a := by
    calc
      _ = ∑ i, ∑ a, g (e i) a :=
        Finset.sum_congr rfl (fun i _ => f.sum_comp _)
      _ = _ := e.sum_comp (fun o => ∑ a, g o a)
  unfold packetScoreNat obsLogSum condLogSum rowMass colMass
  simp_rw [hrow, hcol]
  rw [e.sum_comp (fun o => (∑ a, p o a) *
      (Real.log (m o) - Real.log (∑ a, p o a))),
    hdouble (fun o a => p o a * (Real.log (m o) - Real.log (p o a / (∑ o', p o' a)))),
    hdouble (fun o a => p o a * w a)]

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
