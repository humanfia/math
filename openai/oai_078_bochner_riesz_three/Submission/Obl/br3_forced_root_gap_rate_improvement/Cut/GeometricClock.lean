import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricEarlier
import Submission.Obl.br3_forced_root_gap_rate_improvement.PhysicalBuffer

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped Classical

/-- Every geometric label comes from an actual original physical site. -/
theorem geometricLabel_exists_site (S : PacketSystem) (r bstar : ℝ)
    (j : GeometricIndex S r bstar) : ∃ O : Fin S.m,
      geometricLabel S r bstar j =
        nominalGridLocalizerLabel S.ε r (S.ε ^ bstar) (S.c O) (S.W O) (S.Y O) := by
  have hj := ((geometricLocalizers S r bstar).equivFin.symm j).property
  change geometricLabel S r bstar j ∈ Finset.univ.image
    (fun O => nominalGridLocalizerLabel S.ε r (S.ε ^ bstar) (S.c O) (S.W O) (S.Y O)) at hj
  obtain ⟨O, _, hO⟩ := Finset.mem_image.mp hj
  exact ⟨O, hO.symm⟩

/-- The dyadic time carried by the outgoing buffered key. The actual
contained nominal anchor can differ from this time near the endpoints. -/
noncomputable def geometricClock (S : PacketSystem) (r bstar : ℝ)
    (j : GeometricIndex S r bstar) : ℝ :=
  TimeBoxes.center (TimeBoxes.exponent S.ε r) (geometricLabel S r bstar j).1

/-- A canonical earlier observation at the contained anchor still has
the original dyadic coarse clock. -/
theorem geometricAnchor_earlierCenter {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {r bstar : ℝ} (hr : 0 ≤ r) (j : GeometricIndex S r bstar) :
    PacketSystem.earlierCenter S r (geometricAnchor S r bstar j) = geometricClock S r bstar j := by
  obtain ⟨O, hO⟩ := geometricLabel_exists_site S r bstar j
  have ht := congrArg (fun L : LocalizerGridLabel => L.1) hO
  change TimeBoxes.center (TimeBoxes.exponent S.ε r)
      (TimeBoxes.box (TimeBoxes.exponent S.ε r)
        (nominalGridAnchor S.ε r (geometricLabel S r bstar j).1)) =
    TimeBoxes.center (TimeBoxes.exponent S.ε r) (geometricLabel S r bstar j).1
  rw [ht]
  exact congrArg (TimeBoxes.center (TimeBoxes.exponent S.ε r))
    (nominalGridLocalizer_anchor_box hS.1 hS.2.1.le hr
      (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O).1)

/-- The reference-time change is at most half a nominal interval. -/
theorem geometricClock_sub_anchor_le {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {r bstar : ℝ} (hr : 0 ≤ r) (j : GeometricIndex S r bstar) :
    |geometricClock S r bstar j - geometricAnchor S r bstar j| ≤ S.ε ^ r / 2 := by
  obtain ⟨O, hO⟩ := geometricLabel_exists_site S r bstar j
  have ht := congrArg (fun L : LocalizerGridLabel => L.1) hO
  have hshift := nominalGridLocalizer_anchor_shift hS.1 hS.2.1.le hr
    (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O).1
  change |TimeBoxes.center (TimeBoxes.exponent S.ε r) (geometricLabel S r bstar j).1 -
    nominalGridAnchor S.ε r (geometricLabel S r bstar j).1| ≤ _
  rw [ht, abs_sub_comm]
  have hg : 0 ≤ gridTimeScale (TimeBoxes.exponent S.ε r) := by
    dsimp only [gridTimeScale]
    positivity
  exact hshift.trans (by linarith only [hg])

theorem geometricClock_mem {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) (r bstar : ℝ) (j : GeometricIndex S r bstar) :
    geometricClock S r bstar j ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨O, hO⟩ := geometricLabel_exists_site S r bstar j
  change TimeBoxes.center (TimeBoxes.exponent S.ε r) (geometricLabel S r bstar j).1 ∈ _
  rw [congrArg (fun L : LocalizerGridLabel => L.1) hO]
  exact TimeBoxes.center_mem _ (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O).1

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
