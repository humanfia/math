import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedCurrent
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.AssignedGeometry

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical

namespace FiniteCut

abbrev AssignedDepthMark (Hbar ξ : ℝ) :=
  (Fin (⌊Hbar / ξ⌋₊ + 1) × Fin (⌊Hbar / ξ⌋₊ + 1)) × Bool

end FiniteCut

namespace Cut.GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)
  {γ ξ Hbar : ℝ} {nm ng : ℕ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (G : ∀ j, (M j).AssignedGeometry)
  (hHbar : ∀ j, (F.localSystem j).HP / 2 ≤ Hbar) (hξ : 0 < ξ)
  {P Wb : Type*} [DecidableEq P] [DecidableEq Wb]
  (coarse : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → P)
  (predict : GeometricIndex S r bstar → P → ℂ) (h : ℝ)

noncomputable def assignedMarks (j : GeometricIndex S r bstar)
    (i : Fin (F.localSystem j).n) : FiniteCut.AssignedDepthMark Hbar ξ :=
  (G j).mark (hHbar j) hξ (coarse j) (predict j) h i

noncomputable def preparedAssignedB
    (j : GeometricIndex S r bstar × Fin (Fintype.card
      (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
        (FiniteCut.AssignedDepthMark Hbar ξ)))) : ℝ :=
  (((F.preparedDecode (A := FiniteCut.AssignedDepthMark Hbar ξ) j).1.2).1.1.val : ℝ) * ξ

noncomputable def preparedAssignedA
    (j : GeometricIndex S r bstar × Fin (Fintype.card
      (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
        (FiniteCut.AssignedDepthMark Hbar ξ)))) : ℝ :=
  (((F.preparedDecode (A := FiniteCut.AssignedDepthMark Hbar ξ) j).1.2).1.2.val : ℝ) * ξ

noncomputable def preparedAssignedFar
    (j : GeometricIndex S r bstar × Fin (Fintype.card
      (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
        (FiniteCut.AssignedDepthMark Hbar ξ)))) : Bool :=
  (F.preparedDecode (A := FiniteCut.AssignedDepthMark Hbar ξ) j).1.2.2

variable (fine : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Wb)
  (bound : ∀ j, (F.localSystem j).n ≤ F.preparedPopulationBound)
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x}

set_option backward.isDefEq.respectTransparency false in
/-- The pre-winner geometric mark makes BOTH assigned depths and the
misalignment flag constant on each actual retained numerical class. -/
theorem prepared_assigned_depths
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.assignedMarks M G hHbar hξ coarse predict h) coarse fine bound))
    (j : GeometricIndex S r bstar × Fin (Fintype.card
      (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
        (FiniteCut.AssignedDepthMark Hbar ξ))))
    (i : Fin (F.localSystem j.1).n) (hi : i ∈ W.retained j) :
    ((G j.1).aperture ((G j.1).assignment i)).b = F.preparedAssignedB j ∧
    ((G j.1).aperture ((G j.1).assignment i)).a = F.preparedAssignedA j ∧
    (F.preparedAssignedFar j = true ↔ S.ε ^ h ≤
      |((G j.1).normal i / predict j.1 (coarse j.1 i)).im|) := by
  have hm := F.prepared_retained_mark M
    (F.assignedMarks M G hHbar hξ coarse predict h) coarse fine bound W j i hi
  have hd := (G j.1).mark_depths (hHbar j.1) hξ (coarse j.1) (predict j.1) h i
  have hf := (G j.1).mark_far (hHbar j.1) hξ (coarse j.1) (predict j.1) h i
  change (G j.1).mark (hHbar j.1) hξ (coarse j.1) (predict j.1) h i = _ at hm
  refine ⟨hd.1.trans ?_, hd.2.trans ?_, ?_⟩
  · exact congrArg (fun m : FiniteCut.AssignedDepthMark Hbar ξ => (m.1.1.val : ℝ) * ξ) hm
  · exact congrArg (fun m : FiniteCut.AssignedDepthMark Hbar ξ => (m.1.2.val : ℝ) * ξ) hm
  · have he := congrArg (fun m : FiniteCut.AssignedDepthMark Hbar ξ => m.2) hm
    change _ = F.preparedAssignedFar j at he
    exact he ▸ hf

end Cut.GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement
