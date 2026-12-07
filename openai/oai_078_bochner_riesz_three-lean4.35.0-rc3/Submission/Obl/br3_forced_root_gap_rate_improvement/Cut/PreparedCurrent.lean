import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedCount
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentRelative
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.PreparedSlices

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)
  {γ ξ : ℝ} {nm ng : ℕ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  {A P W : Type*} [Fintype A] [DecidableEq A] [DecidableEq P] [DecidableEq W]
  (mark : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → A)
  (coarse : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → P)
  (fine : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → W)
  (bound : ∀ j, (F.localSystem j).n ≤ F.preparedPopulationBound)

/-- The geometric mark and both numerical fiber tags are fixed over
all coarse cells before choosing the current coefficient winner. -/
noncomputable def preparedPartition (j : GeometricIndex S r bstar)
    (i : Fin (F.localSystem j).n) :
    Fin (Fintype.card (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound A)) :=
  (M j).encodedPreparedSliceTag (mark j) (coarse j) (fine j) (bound j) i

noncomputable def preparedDecode
    (j : GeometricIndex S r bstar ×
      Fin (Fintype.card (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound A))) :
    FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound A :=
  (Fintype.equivFin (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound A)).symm j.2

variable {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x}

/-- The selected source population is literally the prescribed numerical
subclass of the geometrically marked ORIGINAL whole cap class. -/
theorem prepared_retained_eq
    (Wc : F.CurrentWinnerData x R (F.preparedPartition M mark coarse fine bound))
    (j : GeometricIndex S r bstar ×
      Fin (Fintype.card (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound A))) :
    Wc.retained j =
      let t := F.preparedDecode (A := A) j
      Submission.Lib.BR3PacketPreparation.FiberSubdivision.subclass 2
        ((M j.1).markedWhole (mark j.1) t.1) (coarse j.1) (fine j.1) t.2.1.val t.2.2.val :=
  (M j.1).encodedPreparedSliceTag_fiber (mark j.1) (coarse j.1) (fine j.1) (bound j.1) j.2

theorem prepared_retained_subset
    (Wc : F.CurrentWinnerData x R (F.preparedPartition M mark coarse fine bound))
    (j : GeometricIndex S r bstar ×
      Fin (Fintype.card (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound A))) :
    Wc.retained j ⊆ (M j.1).whole (F.preparedDecode (A := A) j).1.1 :=
  (M j.1).preparedSlice_retained_subset (mark j.1) (coarse j.1) (fine j.1) (bound j.1) j.2

theorem prepared_retained_mark
    (Wc : F.CurrentWinnerData x R (F.preparedPartition M mark coarse fine bound))
    (j : GeometricIndex S r bstar ×
      Fin (Fintype.card (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound A)))
    (i : Fin (F.localSystem j.1).n) (hi : i ∈ Wc.retained j) :
    mark j.1 i = (F.preparedDecode (A := A) j).1.2 := by
  rw [F.prepared_retained_eq M mark coarse fine bound Wc] at hi
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2

/-- Actual nominal aperture refinement and all current component laws
are constructed on the original full sample, for this complete fixed
preparation. No later event needs to choose new physical winners. -/
theorem exists_prepared_current
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (hS : S.InClass B) (hr : 0 ≤ r) (hb : 0 ≤ bstar) (hrt : r ≤ S.t)
    (x : ExtendedLaw S D Ω)
    (hq : 0 < Fintype.card (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound A))
    (hbase : ∀ ω, 0 < x.probability ω → bstar ≤ (D (x.label ω)).b)
    (hfloor : ∀ ω, 0 < x.probability ω →
      S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (x.site ω)) :
    ∃ R : F.CurrentRefinement x,
      Nonempty (F.CurrentWinnerData x R (F.preparedPartition M mark coarse fine bound)) := by
  obtain ⟨R⟩ := F.exists_current_refinement hS hr hb hrt x hbase hfloor
  exact ⟨R, F.exists_current_winners x R hq (F.preparedPartition M mark coarse fine bound) hfloor⟩

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
