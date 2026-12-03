-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/CurrentCertificates.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentWinners
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.ClassRootSystems
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.IsotropicClasses
import Submission.Obl.br3_forced_root_gap_rate_improvement.Saturation

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Homogenization

theorem winningSystem_eq_restrictRoots (S : PacketSystem) {q : ℕ}
    (tag : Fin S.n → Fin q) (j : Fin q) :
    winningSystem S tag j = PacketSystem.restrictRoots S
      (Finset.univ.filter (fun i => tag i = j)) := by
  unfold winningSystem RootCut.restrictScale PacketSystem.restrictRoots
  congr 1
  funext i
  split_ifs <;> simp

theorem winningSystem_co (S : PacketSystem) {q : ℕ}
    (tag : Fin S.n → Fin q) (j : Fin q) (i : Fin S.n) :
    (winningSystem S tag j).co i = if i ∈ Finset.univ.filter (fun i => tag i = j)
      then S.co i else 0 := by
  simp only [winningSystem, RootCut.restrictScale, Complex.ofReal_one, one_mul]

theorem winningSystem_mass (S : PacketSystem) {q : ℕ}
    (tag : Fin S.n → Fin q) (j : Fin q) (O : Fin S.m) :
    (winningSystem S tag j).mass O = (PacketSystem.restrictRoots S
      (Finset.univ.filter (fun i => tag i = j))).mass O := by
  change ({S with co := fun i => if i ∈ Finset.univ.filter (fun i => tag i = j)
      then (1 : ℂ) * S.co i else 0} : PacketSystem).mass O = _
  apply congrArg (fun co : Fin S.n → ℂ => ({S with co := co} : PacketSystem).mass O)
  funext i
  split_ifs <;> simp

namespace GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}

noncomputable def retained (W : F.CurrentWinnerData x R prep)
    (j : GeometricIndex S r bstar × Fin q) : Finset (Fin (F.localSystem j.1).n) :=
  Finset.univ.filter (fun i => prep j.1 i = j.2)

noncomputable def certificate (W : F.CurrentWinnerData x R prep)
    {γ ξ : ℝ} {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
    (j : GeometricIndex S r bstar × Fin q) : ℝ :=
  (Real.log (W.retained j).card + (3 / 2 : ℝ) * Real.log ((M j.1).mass (tag j).1) +
    (1 / 2 : ℝ) * (((tag j).2.val : ℝ) * ξ + 2 * ξ) * S.ℓ +
      (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4)) / S.ℓ

/-- The literal selected local ScoreTest with its constructed coefficient
root certificate, including the norm option. -/
noncomputable def localTest (W : F.CurrentWinnerData x R prep)
    {γ ξ : ℝ} {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
    (j : GeometricIndex S r bstar × Fin q) : ScoreTest where
  system := winningSystem (F.localSystem j.1) (prep j.1) j.2
  rootBound := W.certificate M tag j
  labels := R.labels j.1
  law := FiniteObservations.table (W.laws j)
    (fun ω => geometricSite S r bstar j.1 (x.site ω)) (R.label j.1)
  aperture := R.aperture j.1

theorem localTest_valid (W : F.CurrentWinnerData x R prep)
    {γ ξ : ℝ} {nm ng : ℕ} (hB' : B'.Valid)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hξ : 0 < ξ)
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
    (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j))
    (j : GeometricIndex S r bstar × Fin q)
    (hj : 0 < fiberMass x.probability (F.jointWinnerTag x W.win) j) :
    (W.localTest M tag j).Valid B' γ := by
  obtain ⟨law, hprob, hsite, hlabel⟩ := W.endpoint j hj
  have htot : 0 < ∑ ω, law.probability ω := by rw [law.total]; norm_num
  obtain ⟨ω, -, hω⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun ω _ => law.nonneg ω)).mp htot
  refine ⟨winningSystem_inClass (F.valid j.1) (prep j.1) j.2, ?_, ?_⟩
  · have hmass : 0 < (PacketSystem.restrictRoots (F.localSystem j.1) (W.retained j)).mass
        (law.site ω) := by
      have hp := (law.support ω hω).2.2
      rw [winningSystem_mass (F.localSystem j.1) (prep j.1) j.2 (law.site ω)] at hp
      exact hp
    have hroot := (M j.1).rootBoundedS_restrictRoots hB' (F.valid j.1) hγ hγ1 hξ
      (tag j) (W.retained j) (hsub j) (law.site ω) hmass
    change (winningSystem (F.localSystem j.1) (prep j.1) j.2).RootBoundedS γ _
    rw [winningSystem_eq_restrictRoots]
    exact hroot
  · have hs := law.physical_endpointLaw
    dsimp only [ExtendedLaw.physicalTable] at hs
    rw [hprob, hsite, hlabel] at hs
    exact hs

/-- Every current positive class is an actual nonempty retained subset,
as follows from its positive physical output, rather than a chosen dummy. -/
theorem retained_nonempty (W : F.CurrentWinnerData x R prep)
    (j : GeometricIndex S r bstar × Fin q)
    (hj : 0 < fiberMass x.probability (F.jointWinnerTag x W.win) j) :
    (W.retained j).Nonempty := by
  classical
  obtain ⟨law, -, -, -⟩ := W.endpoint j hj
  have htot : 0 < ∑ ω, law.probability ω := by rw [law.total]; norm_num
  obtain ⟨ω, -, hω⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun ω _ => law.nonneg ω)).mp htot
  have he := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.energy_pos_of_mass_pos
    (law.support ω hω).2.2
  obtain ⟨i, -, hi⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun i _ => sq_nonneg
      ‖(winningSystem (F.localSystem j.1) (prep j.1) j.2).co i‖)).mp he
  refine ⟨i, ?_⟩
  by_contra hn
  rw [winningSystem_co (F.localSystem j.1) (prep j.1) j.2 i] at hi
  split_ifs at hi with hmem
  · exact hn hmem
  · simpa using hi

/-- The root population and pointwise coefficient mass needed by cap
exclusion hold for the actual selected masked synthesis. -/
theorem retained_root_geometry (W : F.CurrentWinnerData x R prep)
    {γ ξ : ℝ} {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
    (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j))
    (j : GeometricIndex S r bstar × Fin q) :
    (((Finset.univ.filter (fun i =>
      (winningSystem (F.localSystem j.1) (prep j.1) j.2).co i ≠ 0)).card : ℝ) ≤
        (W.retained j).card) ∧
    (∀ i, (winningSystem (F.localSystem j.1) (prep j.1) j.2).co i ≠ 0 →
      ‖(winningSystem (F.localSystem j.1) (prep j.1) j.2).co i‖ ^ 2 ≤
        (M j.1).mass (tag j).1) := by
  classical
  have hmem (i) (hi : (winningSystem (F.localSystem j.1) (prep j.1) j.2).co i ≠ 0) :
      i ∈ W.retained j := by
    by_contra hn
    apply hi
    rw [winningSystem_co (F.localSystem j.1) (prep j.1) j.2 i]
    split_ifs with hmem
    · exact (hn hmem).elim
    · rfl
  refine ⟨?_, ?_⟩
  · exact_mod_cast Finset.card_le_card (show
      Finset.univ.filter (fun i =>
        (winningSystem (F.localSystem j.1) (prep j.1) j.2).co i ≠ 0) ⊆ W.retained j from
      fun i hi => hmem i (Finset.mem_filter.mp hi).2)
  · intro i hi
    have hm := (M j.1).whole_mass_bounds (tag j) i (hsub j (hmem i hi))
    rw [winningSystem_co (F.localSystem j.1) (prep j.1) j.2 i]
    split_ifs with hip
    · exact hm.2
    · exact (hip (hmem i hi)).elim

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
