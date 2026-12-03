-- Adapted from this LOT tree, obligation o150, session x0544, commit 43511db72865da7b7219e15c7661ebfd7c7abfcf
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/PreparedClasses.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GreedyPreparation
import Submission.Lib.BR3PacketPreparation.FiberSubdivision
import Submission.Lib.BR3PacketCut.OutgoingLaw

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators
open Submission.Lib.BR3PacketPreparation

/-- Two coefficient/cap tags and the two numerical fiber-size tags.
The coarse spatial cell is kept as a variable within every class. -/
abbrev PreparedTag (nm ng N : ℕ) :=
  (Fin nm × Fin ng) × (Fin (Nat.log 2 N + 1) × Fin (Nat.log 2 N + 1))

namespace GreedyCoefficientClasses

variable {n nm ng N : ℕ} {V X : Fin n → E2} {co : Fin n → ℂ}
  {ε ℓ γ H ξ : ℝ}
  (M : GreedyCoefficientClasses V X co Finset.univ ε ℓ γ H ξ nm ng)
  {P W : Type*} [DecidableEq P] [DecidableEq W]
  (coarse : Fin n → P) (fine : Fin n → W) (hn : n ≤ N)

noncomputable def preparedTag (i : Fin n) : PreparedTag nm ng N :=
  (M.tag i,
    ⟨⟨FiberSubdivision.sizeLevel 2 (M.whole (M.tag i)) coarse fine i,
      Nat.lt_succ_of_le ((FiberSubdivision.levels_le_log_card 2
        (M.whole (M.tag i)) coarse fine i).1.trans
          (Nat.log_mono_right ((by simpa only [Fintype.card_fin] using
            (M.whole (M.tag i)).card_le_univ : (M.whole (M.tag i)).card ≤ n).trans hn)))⟩,
     ⟨FiberSubdivision.countLevel 2 (M.whole (M.tag i)) coarse fine i,
      Nat.lt_succ_of_le ((FiberSubdivision.levels_le_log_card 2
        (M.whole (M.tag i)) coarse fine i).2.trans
          (Nat.log_mono_right ((by simpa only [Fintype.card_fin] using
            (M.whole (M.tag i)).card_le_univ : (M.whole (M.tag i)).card ≤ n).trans hn)))⟩⟩)

theorem preparedTag_fiber (j : PreparedTag nm ng N) :
    Finset.univ.filter (fun i => M.preparedTag coarse fine hn i = j) =
      FiberSubdivision.subclass 2 (M.whole j.1) coarse fine j.2.1.val j.2.2.val := by
  classical
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    FiberSubdivision.subclass, Finset.mem_filter, M.whole_eq_filter,
    Finset.mem_filter, Finset.mem_univ, true_and]
  change (M.tag i,
    (⟨FiberSubdivision.sizeLevel 2 (M.whole (M.tag i)) coarse fine i, _⟩,
     ⟨FiberSubdivision.countLevel 2 (M.whole (M.tag i)) coarse fine i, _⟩)) = j ↔ _
  rcases j with ⟨j, a, b⟩
  simp only [Prod.mk.injEq]
  by_cases ht : M.tag i = j
  · simp only [ht, true_and, Fin.ext_iff, M.whole_eq_filter]
  · simp only [ht, false_and]

noncomputable def encodedPreparedTag (i : Fin n) : Fin (Fintype.card (PreparedTag nm ng N)) :=
  (Fintype.equivFin (PreparedTag nm ng N)) (M.preparedTag coarse fine hn i)

theorem encodedPreparedTag_fiber (j : Fin (Fintype.card (PreparedTag nm ng N))) :
    Finset.univ.filter (fun i => M.encodedPreparedTag coarse fine hn i = j) =
      let t := (Fintype.equivFin (PreparedTag nm ng N)).symm j
      FiberSubdivision.subclass 2 (M.whole t.1) coarse fine t.2.1.val t.2.2.val := by
  rw [← M.preparedTag_fiber coarse fine hn]
  congr 1
  funext i
  exact propext (Equiv.apply_eq_iff_eq_symm_apply _)

theorem prepared_retained_subset (j : Fin (Fintype.card (PreparedTag nm ng N))) :
    Finset.univ.filter (fun i => M.encodedPreparedTag coarse fine hn i = j) ⊆
      M.whole ((Fintype.equivFin (PreparedTag nm ng N)).symm j).1 := by
  rw [M.encodedPreparedTag_fiber coarse fine hn]
  exact Finset.filter_subset _ _

end GreedyCoefficientClasses

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
