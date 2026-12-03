/-
Adapted from: here:o016

Finite coefficient/class preparation developed by session x0179.
Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/ClassPartition/MenuPrecision.lean.
Accepted greedy, fiber subdivision, winner, and precision lemmas are imported.
-/

import Submission.Lib.BR3PacketClasses.Prepared
import Submission.Lib.BR3PacketAssembly.TagPrecision
import Submission.Lib.BR3Transport

namespace Submission.Lib.BR3PacketClasses.Prepared

open scoped BigOperators

/-- The COMPLETE final source menu has negligible logarithmic cost, with
one threshold before every population, grid, mark, and current law. -/
theorem exists_menu_precision {Q Mark : Type*} [Fintype Q] [Fintype Mark]
    [Nonempty Q] [Nonempty Mark] {C B delta : ℝ}
    (hC : 1 ≤ C) (hB : 0 ≤ B) (hdelta : 0 < delta) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℝ, 0 < e → e < min e0 1 →
      ∀ {I : Type*} (pop : Finset I), (pop.card : ℝ) ≤ C*e^(-B) →
      Real.log (Fintype.card (Index pop Q Mark) : ℝ) ≤ delta*Real.log (1/e) := by
  have hhalf : 0 < delta/2 := half_pos hdelta
  obtain ⟨eNum,heNum,hnum⟩ := Submission.Lib.BR3PacketAssembly.exists_numerical_tag_precision
    (by decide : 1 < (2 : ℕ)) 2 hC hB hhalf
  obtain ⟨eFixed,heFixed,hfixed⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C:=Real.log ((Fintype.card Q*Fintype.card Mark : ℕ) : ℝ)) hhalf
  refine ⟨min eNum eFixed,lt_min heNum heFixed,?_⟩
  intro e he hesmall I pop hpop
  have he1 : e < 1 := hesmall.trans_le (min_le_right _ _)
  have heNum : e < min eNum 1 := lt_min
    (hesmall.trans_le ((min_le_left _ _).trans (min_le_left _ _))) he1
  have heFixed : e < min eFixed 1 := lt_min
    (hesmall.trans_le ((min_le_left _ _).trans (min_le_right _ _))) he1
  have hell : 0 < Real.log (1/e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hN := hnum e he heNum pop.card hpop
  have hF := (div_lt_iff₀ hell).mp (hfixed e he heFixed)
  have hcard : Fintype.card (Index pop Q Mark)=
      (Fintype.card Q*Fintype.card Mark)*(Nat.log 2 pop.card+1)^2 := by
    simp only [Index,Fintype.card_prod,Fintype.card_fin]
    ring
  have hparent : ((Fintype.card Q*Fintype.card Mark : ℕ) : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos).ne'
  have htag : (((Nat.log 2 pop.card+1)^2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hcard,Nat.cast_mul,Real.log_mul hparent htag]
  linarith

end Submission.Lib.BR3PacketClasses.Prepared
