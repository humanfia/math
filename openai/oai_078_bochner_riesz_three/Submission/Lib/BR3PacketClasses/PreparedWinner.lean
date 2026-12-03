/-
Adapted from: here:o016

Finite coefficient/class preparation developed by session x0179.
Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/ClassPartition/PreparedWinner.lean.
Accepted greedy, fiber subdivision, winner, and precision lemmas are imported.
-/

import Submission.Lib.BR3PacketClasses.Prepared
import Submission.Lib.BR3PacketScore.Winner

namespace Submission.Lib.BR3PacketClasses.Prepared

open Finset
open scoped BigOperators Classical

/-- The winner is selected AFTER all alignment and velocity subdivisions.
The literal source-sum identity supplies its decomposition. Every selected
active class is nonempty and retains an actual nonzero pairing. -/
theorem exists_winner {I Q Mark P W O : Type*}
    [DecidableEq I] [DecidableEq Q] [DecidableEq Mark] [DecidableEq P] [DecidableEq W]
    [Fintype Q] [Fintype Mark] [Nonempty Q] [Nonempty Mark]
    (pop : Finset I) (parent : I → Q) (mark : Q → I → Mark)
    (coarse : Q → Mark → I → P) (fine : Q → Mark → I → W)
    (active : O → Prop) (x err : O → ℂ) (amplitude : O → I → ℂ) {q : ℝ}
    (hq : q ≤ 1/2)
    (hdec : ∀ o, active o → x o=(∑ i ∈ pop, amplitude o i)+err o)
    (herr : ∀ o, active o → ‖err o‖ ≤ q*‖x o‖)
    (hx : ∀ o, active o → x o ≠ 0) :
    ∃ win : O → Index pop Q Mark, ∀ o, active o →
      (family pop parent mark coarse fine (win o)).Nonempty ∧
      (∑ i ∈ family pop parent mark coarse fine (win o), amplitude o i) ≠ 0 ∧
      ‖x o‖^2 ≤ 4*(Fintype.card (Index pop Q Mark) : ℝ)^2*
        ‖∑ i ∈ family pop parent mark coarse fine (win o), amplitude o i‖^2 := by
  classical
  let reindex : Fin (Fintype.card (Index pop Q Mark)) ≃ Index pop Q Mark :=
    (Fintype.equivFin _).symm
  let y := fun o j => ∑ i ∈ family pop parent mark coarse fine (reindex j), amplitude o i
  have hS : 0 < Fintype.card (Index pop Q Mark) := Fintype.card_pos
  have hsum (o : O) : (∑ j, y o j)=∑ i ∈ pop, amplitude o i :=
    (reindex.sum_comp _).trans (sum_family pop parent mark coarse fine (amplitude o))
  have hex (o : O) : ∃ j : Index pop Q Mark, active o →
      (family pop parent mark coarse fine j).Nonempty ∧
      (∑ i ∈ family pop parent mark coarse fine j, amplitude o i) ≠ 0 ∧
      ‖x o‖^2 ≤ 4*(Fintype.card (Index pop Q Mark) : ℝ)^2*
        ‖∑ i ∈ family pop parent mark coarse fine j, amplitude o i‖^2 := by
    by_cases ha : active o
    · obtain ⟨j,hj⟩ := Submission.Lib.BR3PacketScore.winner_norm_sq_le_four hS
        (x o) (err o) (y o) hq (by rw [hsum];exact hdec o ha) (herr o ha)
      have hy : y o j ≠ 0 := by
        intro hz
        have hpos := sq_pos_of_pos (norm_pos_iff.mpr (hx o ha))
        rw [hz,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hj
        exact (not_lt_of_ge hj) hpos
      have hne : (family pop parent mark coarse fine (reindex j)).Nonempty := by
        by_contra hn
        have hempty := Finset.not_nonempty_iff_eq_empty.mp hn
        exact hy (by simp only [y,hempty,sum_empty])
      exact ⟨reindex j,fun _ => ⟨hne,hy,hj⟩⟩
    · exact ⟨Classical.arbitrary _,fun hh => (ha hh).elim⟩
  choose win hwin using hex
  exact ⟨win,hwin⟩

end Submission.Lib.BR3PacketClasses.Prepared
