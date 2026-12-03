import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.CountCapacity
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.RetainedCurrent
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentOutgoingCredit
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentGoodEvent

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)
  {γ ξ Hbar Cb u Cn : ℝ} {nm ng : ℕ} {jout : Fin 16}
  {shift : GeometricIndex S r bstar → Fin 16}
  {off : GeometricIndex S r bstar → Fin 4 → ℝ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (G : ∀ j, (M j).AssignedGeometry)
  (hHbar : ∀ j, (F.localSystem j).HP / 2 ≤ Hbar) (hξ : 0 < ξ)
  (coding : F.SourceCoding Cn Cb u jout shift off)
  (predict : ℝ × (Fin 4 → ℤ) → ℂ) (h : ℝ)
  (bound : ∀ j, (F.localSystem j).n ≤ F.preparedPopulationBound)
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x}

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Select the actual high-count current classes using the native fine-bin
capacity. The original full sample is conditioned and its winners are kept. -/
theorem exists_prepared_high_count {β ν K kout δ : ℝ}
    (hG : PacketGrowth γ β) (hB : B.Valid) (hS : S.InClass B)
    (hν : 0 < ν) (hh : 0 < h) (hCn : 0 < Cn) (hn : ∀ p, ‖predict p‖ = 1)
    (ht : S.t - r = 2 * h)
    (hsmall : S.ε < Chain.nominalBufferPrecision hG B hB ν hν)
    (hroot : S.RootBoundedS γ K) (hkout : 0 ≤ kout) (hδ : 0 < δ)
    (hcap : Real.log (256 * Cn + 7) / S.ℓ ≤ h)
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse Cn shift off) (F.physicalSourceFine Cb u jout predict) bound)) :
    let count := fun j : F.CodedPreparedIndex nm ng Hbar ξ =>
      ((F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).2.2.val : ℝ) *
        (Real.log 2 / S.ℓ)
    let good := fun j => kout ≤ count j
    let event := fun ω => good (F.jointWinnerTag x W.win ω)
    kout + δ ≤ ∑ j, W.currentProb j * count j →
    ∃ hE : 0 < x.eventMass event,
      let W' := W.condition good hE
      δ / (2 * h) ≤ x.eventMass event ∧
      ((x.condition event hE).toTest K).deficit γ β ≤
        ((x.toTest K).deficit γ β + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) /
          x.eventMass event ∧
      (∀ j, 0 < W'.currentProb j → 0 < W.currentProb j ∧ kout ≤ count j) := by
  classical
  dsimp only
  intro hmean
  let count := fun j : F.CodedPreparedIndex nm ng Hbar ξ =>
    ((F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).2.2.val : ℝ) *
      (Real.log 2 / S.ℓ)
  let good := fun j => kout ≤ count j
  let event := fun ω => good (F.jointWinnerTag x W.win ω)
  have hell := PacketSystem.logPrecision_pos hS
  have hp : ∀ j, 0 ≤ W.currentProb j := W.currentProb_nonneg
  have hcapacity (j : F.CodedPreparedIndex nm ng Hbar ξ) (hj : 0 < W.currentProb j) :
      count j ≤ 2 * h := by
    obtain ⟨i, hi⟩ := W.retained_nonempty j hj
    have HC := Chain.prepared_count_capacity F M G hHbar hξ coding predict h bound hS hn hCn
      W j (by change 0 ≤ S.t - r; linarith only [ht, hh]) i hi
    have hε : (F.localSystem j.1).ε = S.ε := rfl
    change _ ≤ (S.t - r) / 2 * S.ℓ + Real.log (256 * Cn + 7) at HC
    rw [ht] at HC
    have HC' := (div_le_div_of_nonneg_right HC hell.le)
    change ((F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).2.2.val : ℝ) *
      (Real.log 2 / S.ℓ) ≤ 2 * h
    have heq' : ((2 * h) / 2 * S.ℓ + Real.log (256 * Cn + 7)) / S.ℓ =
      h + Real.log (256 * Cn + 7) / S.ℓ := by field_simp
    rw [heq', mul_div_assoc] at HC'
    exact HC'.trans (by linarith only [hcap])
  have H := Chain.high_event_mass W.currentProb hp (Chain.currentProb_total W) count
    (by positivity : 0 < 2 * h) hcapacity hkout hmean
  have heq : x.eventMass event = ∑ j, if good j then W.currentProb j else 0 := by
    have HH := Submission.Lib.BR3PacketFinite.Information.fiber_sum_mul x.probability
      (F.jointWinnerTag x W.win) (fun j => if good j then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero] at HH
    exact HH.symm
  have hmass : δ / (2 * h) ≤ x.eventMass event := by rw [heq]; exact H
  have hE : 0 < x.eventMass event := (div_pos hδ (by positivity)).trans_le hmass
  refine ⟨hE, hmass, ?_, ?_⟩
  · exact (Classical.choose_spec (ExtendedLaw.condition_deficit_le hG hB hν)).2
      S hS hsmall K hroot k D Ω x event hE
  · intro j hj
    have HH := x.positive_tag_condition (F.jointWinnerTag x W.win) good hE j hj
    exact ⟨HH.2, HH.1⟩

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
