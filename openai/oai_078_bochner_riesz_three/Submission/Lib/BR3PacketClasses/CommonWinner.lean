/-
Adapted from: here:o016

Common-alphabet source winners developed by session x0179.
Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/ClassPartition/CommonWinner.lean.
-/

import Submission.Lib.BR3PacketClasses.PreparedWinner
import Submission.Lib.BR3PacketClasses.Padding

namespace Submission.Lib.BR3PacketClasses.Prepared

open Finset
open scoped BigOperators Classical

/-- Winning classes use the SAME alphabet across every localizer, while
their actual source populations and coarse/fine tables may differ. -/
theorem exists_common_winner {I Q Mark P W O : Type*}
    [DecidableEq I] [DecidableEq Q] [DecidableEq Mark] [DecidableEq P] [DecidableEq W]
    [Fintype Q] [Fintype Mark] [Nonempty Q] [Nonempty Mark]
    {N : ℕ} (pop : Finset I) (hpop : pop.card ≤ N)
    (parent : I → Q) (mark : Q → I → Mark) (coarse : Q → Mark → I → P)
    (fine : Q → Mark → I → W) (active : O → Prop)
    (x err : O → ℂ) (amplitude : O → I → ℂ) {q : ℝ} (hq : q ≤ 1/2)
    (hdec : ∀ o, active o → x o=(∑ i ∈ pop, amplitude o i)+err o)
    (herr : ∀ o, active o → ‖err o‖ ≤ q*‖x o‖) (hx : ∀ o, active o → x o ≠ 0) :
    ∃ win : O → CommonIndex N Q Mark, ∀ o, active o →
      (commonFamily pop hpop parent mark coarse fine (win o)).Nonempty ∧
      (∑ i ∈ commonFamily pop hpop parent mark coarse fine (win o), amplitude o i) ≠ 0 ∧
      ‖x o‖^2 ≤ 4*(Fintype.card (CommonIndex N Q Mark) : ℝ)^2*
        ‖∑ i ∈ commonFamily pop hpop parent mark coarse fine (win o), amplitude o i‖^2 := by
  obtain ⟨win,hwin⟩ := exists_winner pop parent mark coarse fine active x err amplitude hq hdec herr hx
  have hcard := Fintype.card_le_of_injective _ (padIndex_injective (Q:=Q) (Mark:=Mark) hpop)
  have hcardR : (Fintype.card (Index pop Q Mark) : ℝ) ≤
      (Fintype.card (CommonIndex N Q Mark) : ℝ) := by exact_mod_cast hcard
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (Fintype.card (Index pop Q Mark))) hcardR 2
  refine ⟨fun o => padIndex hpop (win o),?_⟩
  intro o ho
  obtain ⟨hne,hy,hm⟩ := hwin o ho
  rw [commonFamily_pad]
  refine ⟨hne,hy,hm.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (sq_nonneg _)

end Submission.Lib.BR3PacketClasses.Prepared
