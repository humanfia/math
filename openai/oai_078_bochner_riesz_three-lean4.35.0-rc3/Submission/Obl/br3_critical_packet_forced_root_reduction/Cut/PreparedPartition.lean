import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedCount
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedClassSites
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.CurrentEvents

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cut

open scoped BigOperators

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r 0 floorPower C Q E Kenergy H)

abbrev PreparedAlphabet (nm ng : ℕ) :=
  FiniteCut.PreparedTag nm ng F.preparedPopulationBound

noncomputable abbrev preparedTagCount (nm ng : ℕ) : ℕ := Fintype.card (F.PreparedAlphabet nm ng)

noncomputable def preparedDecode {nm ng : ℕ} (a : Fin (F.preparedTagCount nm ng)) :
    F.PreparedAlphabet nm ng := (Fintype.equivFin (F.PreparedAlphabet nm ng)).symm a

noncomputable def preparedMassCap {nm ng : ℕ}
    (j : GeometricIndex S r 0 × Fin (F.preparedTagCount nm ng)) : Fin nm × Fin ng :=
  (F.preparedDecode j.2).1

noncomputable def preparedSizeLevel {nm ng : ℕ}
    (j : GeometricIndex S r 0 × Fin (F.preparedTagCount nm ng)) : ℕ :=
  (F.preparedDecode j.2).2.1.val

noncomputable def preparedCountLevel {nm ng : ℕ}
    (j : GeometricIndex S r 0 × Fin (F.preparedTagCount nm ng)) :
    Fin (Nat.log 2 F.preparedPopulationBound + 1) := (F.preparedDecode j.2).2.2

variable {γ ξ : ℝ} {nm ng : ℕ}
  (M : ∀ j : GeometricIndex S r 0,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)

/-- The prechosen four numerical tags, with all spatial coarse cells
left inside each class. Fine cells use the absolute velocity offset. -/
noncomputable def preparedPartition (hS : S.InClass B) (hC : 0 < C) (hQ : 0 ≤ Q)
    (R' : ℝ) (shift : GeometricIndex S r 0 → Fin 16)
    (off : GeometricIndex S r 0 → Fin 4 → ℝ) :
    ∀ j : GeometricIndex S r 0, Fin (F.localSystem j).n → Fin (F.preparedTagCount nm ng) :=
  fun j => (M j).encodedPreparedTag
    (PacketSystem.atomCell (F.localSystem j) (F.preparedWidth R' j) (shift j) (off j))
    (PacketSystem.cellBin (F.localSystem j) LinearIsometry.id
      (fun q => geometricVelocity S r 0 j q)) (F.le_preparedPopulationBound hS hC hQ j)

theorem preparedPartition_fiber (hS : S.InClass B) (hC : 0 < C) (hQ : 0 ≤ Q)
    (R' : ℝ) (shift : GeometricIndex S r 0 → Fin 16)
    (off : GeometricIndex S r 0 → Fin 4 → ℝ)
    (j : GeometricIndex S r 0 × Fin (F.preparedTagCount nm ng)) :
    Finset.univ.filter (fun i => F.preparedPartition M hS hC hQ R' shift off j.1 i = j.2) =
      F.preparedSubclass R' shift off j.1 ((M j.1).whole (F.preparedMassCap j))
        (F.preparedSizeLevel j) (F.preparedCountLevel j).val :=
  (M j.1).encodedPreparedTag_fiber _ _ (F.le_preparedPopulationBound hS hC hQ j.1) j.2

theorem preparedPartition_subset (hS : S.InClass B) (hC : 0 < C) (hQ : 0 ≤ Q)
    (R' : ℝ) (shift : GeometricIndex S r 0 → Fin 16)
    (off : GeometricIndex S r 0 → Fin 4 → ℝ)
    (j : GeometricIndex S r 0 × Fin (F.preparedTagCount nm ng)) :
    Finset.univ.filter (fun i => F.preparedPartition M hS hC hQ R' shift off j.1 i = j.2) ⊆
      (M j.1).whole (F.preparedMassCap j) := by
  rw [F.preparedPartition_fiber M hS hC hQ R' shift off]
  exact Finset.filter_subset _ _

/-- A common count tag on the CURRENT support is precisely the common
`b` identity needed by the actual isotropic continuation and repayment. -/
theorem retained_prepared_common_level
    (hS : S.InClass B) (hC : 0 < C) (hQ : 0 ≤ Q)
    (R' : ℝ) (shift : GeometricIndex S r 0 → Fin 16)
    (off : GeometricIndex S r 0 → Fin 4 → ℝ)
    {n : ℕ} {D : Fin n → Aperture} {Ω : Type*} [Fintype Ω]
    {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x}
    (w : F.CurrentWinnerData x R (F.preparedPartition M hS hC hQ R' shift off))
    (b : Fin (Nat.log 2 F.preparedPopulationBound + 1))
    (hb : ∀ ω, 0 < x.probability ω →
      F.preparedCountLevel (nm := nm) (ng := ng) (F.jointWinnerTag x w.win ω) = b) :
    ∀ j, 0 < w.currentProb j → w.retained j =
      F.preparedSubclass R' shift off j.1 ((M j.1).whole (F.preparedMassCap j))
        (F.preparedSizeLevel j) b.val := by
  intro j hj
  have hlevel := x.tag_property_of_support (F.jointWinnerTag x w.win)
    (fun j => F.preparedCountLevel j = b) hb j hj
  change Finset.univ.filter (fun i =>
    F.preparedPartition M hS hC hQ R' shift off j.1 i = j.2) = _
  rw [F.preparedPartition_fiber M hS hC hQ R' shift off, hlevel]

end GeometricCutFamily

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
