/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/ReclockClass.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/ReclockClass.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Reclock

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

namespace ClassBounds

/-- Bounds in the rescaled depth units, for a fixed rescaling factor. -/
noncomputable abbrev reclock (B : ClassBounds) (d : ℝ) : ClassBounds :=
  { B with Hlo := B.Hlo / d, Hhi := B.Hhi / d, tlo := B.tlo / d }

theorem valid_reclock {B : ClassBounds} (hB : B.Valid) {d : ℝ} (hd : 0 < d) :
    ((ClassBounds.reclock B) d).Valid := by
  rcases hB with ⟨ha₀, htlo, htloHlo, hHloHhi, hR, hJ, hA⟩
  exact ⟨ha₀, div_pos htlo hd,
    div_le_div_of_nonneg_right htloHlo hd.le,
    div_le_div_of_nonneg_right hHloHhi hd.le, hR, hJ, hA⟩

/-- One fixed class containing every duration-one normalization of a class.
The original durations may vary throughout the original compact interval. -/
noncomputable abbrev unitDuration (B : ClassBounds) : ClassBounds :=
  { B with Hlo := 1, Hhi := B.Hhi / B.tlo, tlo := 1 }

theorem valid_unitDuration {B : ClassBounds} (hB : B.Valid) :
    (ClassBounds.unitDuration B).Valid := by
  rcases hB with ⟨ha₀, htlo, htloHlo, hHloHhi, hR, hJ, hA⟩
  refine ⟨ha₀, zero_lt_one, le_rfl, ?_, hR, hJ, hA⟩
  rw [le_div_iff₀ htlo]
  simpa only [one_mul] using htloHlo.trans hHloHhi

end ClassBounds

namespace PacketSystem

theorem inClass_reclock {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {d : ℝ} (hd : 0 < d) :
    ((PacketSystem.reclock S) d).InClass ((ClassBounds.reclock B) d) := by
  rcases hS with ⟨he, he1, hlam, hlo, hhi, htlo, htHP, hphase,
    hcol, hsep, hwin, hscol, hssep, hswin⟩
  refine ⟨Real.rpow_pos_of_pos he _, Real.rpow_lt_one he.le he1 hd,
    hlam, ?_, ?_, ?_, ?_, hphase, hcol, hsep, hwin, hscol, ?_, hswin⟩
  · rw [HP_reclock S he]
    exact div_le_div_of_nonneg_right hlo hd.le
  · rw [HP_reclock S he]
    exact div_le_div_of_nonneg_right hhi hd.le
  · exact div_le_div_of_nonneg_right htlo hd.le
  · rw [HP_reclock S he]
    exact div_le_div_of_nonneg_right htHP hd.le
  · simpa only [ρt_reclock S he hd.ne', σt_reclock S he hd.ne',
      box_reclock S he hd.ne', refPos_reclock S he hd.ne'] using hssep

/-- Normalize the duration while keeping one class fixed over all systems.
No analytic or separation bound depends on the particular duration. -/
theorem inClass_unitDuration {S : PacketSystem} {B : ClassBounds}
    (hB : B.Valid) (hS : S.InClass B) :
    ((PacketSystem.reclock S) S.t).InClass (ClassBounds.unitDuration B) := by
  have ht := t_pos_of_inClass hB hS
  have hrec := inClass_reclock hS ht
  have hhi : S.HP / S.t ≤ B.Hhi / B.tlo := by
    exact div_le_div₀ (hB.2.1.le.trans (hB.2.2.1.trans hB.2.2.2.1))
      hS.2.2.2.2.1 hB.2.1 hS.2.2.2.2.2.1
  rcases hrec with ⟨he, he1, hlam, hlo, hHhi, htlo, htHP, hphase,
    hcol, hsep, hwin, hscol, hssep, hswin⟩
  refine ⟨he, he1, hlam, ?_, ?_, ?_, htHP, hphase,
    hcol, hsep, hwin, hscol, hssep, hswin⟩
  · rw [HP_reclock S hS.1]
    exact (le_div_iff₀ ht).mpr (by simpa only [one_mul] using hS.2.2.2.2.2.2.1)
  · rw [HP_reclock S hS.1]
    exact hhi
  · change 1 ≤ S.t / S.t
    rw [div_self ht.ne']

end PacketSystem

namespace ScoreTest

/-- Normalize the same finite score test to duration one. -/
noncomputable abbrev unitDuration (T : ScoreTest) : ScoreTest where
  system := (PacketSystem.reclock T.system) T.system.t
  rootBound := T.rootBound / T.system.t
  labels := T.labels
  law := T.law
  aperture := fun j => (Aperture.reclock (T.aperture j)) T.system.t

theorem valid_unitDuration {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hB : B.Valid) (hT : T.Valid B γ) : (ScoreTest.unitDuration T).Valid (ClassBounds.unitDuration B) γ := by
  have ht := PacketSystem.t_pos_of_inClass hB hT.1
  exact ⟨PacketSystem.inClass_unitDuration hB hT.1,
    PacketSystem.rootBoundedS_reclock T.system hT.1.1 ht hT.2.1,
    (PacketSystem.endpointLaw_reclock_iff T.system hT.1.1 ht T.law T.aperture).mpr hT.2.2⟩

theorem duration_unitDuration {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hB : B.Valid) (hT : T.Valid B γ) : (ScoreTest.unitDuration T).system.t = 1 := by
  exact div_self (PacketSystem.t_pos_of_inClass hB hT.1).ne'

theorem score_unitDuration {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hB : B.Valid) (hT : T.Valid B γ) : (ScoreTest.unitDuration T).score γ = T.score γ := by
  exact PacketSystem.scoreNat_reclock T.system hT.1.1
    (PacketSystem.t_pos_of_inClass hB hT.1) γ T.law T.aperture

theorem comparison_unitDuration {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hB : B.Valid) (hT : T.Valid B γ) (β : ℝ) :
    ((ScoreTest.unitDuration T).rootBound + β * (ScoreTest.unitDuration T).system.t) *
        (ScoreTest.unitDuration T).system.ℓ =
      (T.rootBound + β * T.system.t) * T.system.ℓ := by
  rw [duration_unitDuration hB hT]
  change (T.rootBound / T.system.t + β * 1) *
    ((PacketSystem.reclock T.system) T.system.t).ℓ = _
  rw [PacketSystem.ℓ_reclock T.system hT.1.1]
  have ht := PacketSystem.t_pos_of_inClass hB hT.1
  field_simp
  <;> ring

end ScoreTest

end Submission.Obl.br3_critical_packet_forced_root_reduction
