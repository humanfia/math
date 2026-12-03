-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/GeometricFamily.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricSplit

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open MeasureTheory
open scoped BigOperators

abbrev GeometricIndex (S : PacketSystem) (r bstar : ℝ) :=
  Fin (geometricLocalizers S r bstar).card

noncomputable def geometricAnchor (S : PacketSystem) (r bstar : ℝ)
    (j : GeometricIndex S r bstar) : ℝ :=
  nominalGridAnchor S.ε r (geometricLabel S r bstar j).1

noncomputable def geometricVelocity (S : PacketSystem) (r bstar : ℝ)
    (j : GeometricIndex S r bstar) : E2 :=
  gridLocalizerVelocity (S.ε ^ bstar) (geometricLabel S r bstar j)

noncomputable def geometricPosition (S : PacketSystem) (r bstar : ℝ)
    (j : GeometricIndex S r bstar) : E2 :=
  nominalGridLocalizerPosition S.ε r (S.ε ^ bstar) (geometricLabel S r bstar j)

noncomputable def cutFrequency (S : PacketSystem) (r bstar : ℝ) : ℝ :=
  S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)

noncomputable def geometricInputNorm (S : PacketSystem) (B : ClassBounds) (r bstar : ℝ)
    (j : GeometricIndex S r bstar) : ℝ :=
  (eLpNorm (PacketSystem.cutInput S B bstar (geometricVelocity S r bstar j)) 2 volume).toReal

noncomputable def localizedGeometricSystem (S : PacketSystem) (r bstar : ℝ)
    (j : GeometricIndex S r bstar) (R : NominalRootData)
    (color : Fin (PacketSystem.fiberSystem S (geometricTag S r bstar) j).m → ℕ) : PacketSystem :=
  PacketSystem.nominalLocalize (PacketSystem.fiberSystem S (geometricTag S r bstar) j)
    r bstar (geometricAnchor S r bstar j) (geometricVelocity S r bstar j)
    (geometricPosition S r bstar j) id R color

/-- Actual simultaneous cuts at every occupied geometric localizer.
All roots, windows and colors precede every later probability law. -/
structure GeometricCutFamily (S : PacketSystem) (B B' : ClassBounds)
    (r bstar floorPower C Q E Kenergy : ℝ) (H : ℕ → ℝ) where
  roots : GeometricIndex S r bstar → NominalRootData
  color : ∀ j : GeometricIndex S r bstar,
    Fin (PacketSystem.fiberSystem S (geometricTag S r bstar) j).m → ℕ
  valid : ∀ j, (localizedGeometricSystem S r bstar j (roots j) (color j)).InClass B'
  count : ∀ j, ((roots j).n : ℝ) ≤ C * cutFrequency S r bstar ^ Q
  energy : ∀ j, (∑ i, ‖(roots j).co i‖ ^ 2) ≤ C * geometricInputNorm S B r bstar j ^ 2
  floor : ∀ j i, cutFrequency S r bstar ^ (-E) * geometricInputNorm S B r bstar j ^ 2 ≤
    ‖(roots j).co i‖ ^ 2
  input_energy : ∀ j, geometricInputNorm S B r bstar j ^ 2 ≤ Kenergy * ∑ i, ‖S.co i‖ ^ 2
  canonical : ∀ j i,
    PacketWindow 100 (fun k => (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10)
      (fun v => star ((roots j).η i v) / (C : ℂ)) ∧
    (roots j).co i = (C : ℂ) * packetTest S.lam S.Φ (geometricAnchor S r bstar j)
      (S.ε ^ bstar * cutFrequency S r bstar ^ (-(1 : ℝ) / 2))
      (localVelocity (S.ε ^ bstar) (geometricVelocity S r bstar j) ((roots j).V i))
      (geometricPosition S r bstar j + (S.ε ^ r * S.ε ^ bstar) • (roots j).X i)
      (fun v => star ((roots j).η i v) / (C : ℂ)) S.input
  tails : ∀ j, HasNominalRootTails (PacketSystem.fiberSystem S (geometricTag S r bstar) j)
    r bstar (geometricAnchor S r bstar j) (geometricVelocity S r bstar j)
    (geometricPosition S r bstar j) (roots j) (cutFrequency S r bstar ^ (-(1 : ℝ) / 2))
    (geometricInputNorm S B r bstar j) H
  amplitude : ∀ (j : GeometricIndex S r bstar)
    (O : Fin (PacketSystem.fiberSystem S (geometricTag S r bstar) j).m),
    S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤
      (PacketSystem.fiberSystem S (geometricTag S r bstar) j).mass O →
    ‖(PacketSystem.fiberSystem S (geometricTag S r bstar) j).pairing O
        (PacketSystem.fiberSystem S (geometricTag S r bstar) j).input‖ ≤
      2 * ‖(localizedGeometricSystem S r bstar j (roots j) (color j)).pairing O
        (localizedGeometricSystem S r bstar j (roots j) (color j)).input‖
  transfer : ∀ (j : GeometricIndex S r bstar) (γ : ℝ) (k : ℕ)
    (p : Fin (PacketSystem.fiberSystem S (geometricTag S r bstar) j).m → Fin k → ℝ)
    (D : Fin k → Aperture),
    (PacketSystem.fiberSystem S (geometricTag S r bstar) j).EndpointLaw p D →
    (∀ O a, 0 < p O a → bstar ≤ (D a).b) →
    (∀ O a, 0 < p O a → S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤
      (PacketSystem.fiberSystem S (geometricTag S r bstar) j).mass O) →
    ∃ (L : ℕ) (q : Fin (PacketSystem.fiberSystem S (geometricTag S r bstar) j).m → Fin L → ℝ)
      (A : Fin L → Aperture),
      (∀ O, (∑ a, q O a) = ∑ a, p O a) ∧
      (localizedGeometricSystem S r bstar j (roots j) (color j)).EndpointLaw q A ∧
      (PacketSystem.fiberSystem S (geometricTag S r bstar) j).scoreNat γ p D ≤
        (localizedGeometricSystem S r bstar j (roots j) (color j)).scoreNat γ q A +
          bstar * S.ℓ + 3 * Real.log 2 + (1 / 2 : ℝ) * Real.log 16

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

noncomputable abbrev localSystem (j : GeometricIndex S r bstar) : PacketSystem :=
  localizedGeometricSystem S r bstar j (F.roots j) (F.color j)

theorem localSystem_duration (j : GeometricIndex S r bstar) :
    (F.localSystem j).t = S.t - r := rfl

theorem localSystem_precision (j : GeometricIndex S r bstar) : (F.localSystem j).ε = S.ε := rfl

theorem localSystem_HP (hS : S.InClass B) (j : GeometricIndex S r bstar) :
    (F.localSystem j).HP = S.HP - r - 2 * bstar :=
  PacketSystem.nominalLocalize_HP (PacketSystem.fiberSystem S (geometricTag S r bstar) j)
    r bstar (geometricAnchor S r bstar j) (geometricVelocity S r bstar j)
    (geometricPosition S r bstar j) id (F.roots j) (F.color j) hS.1 hS.2.1
    (by change 0 < S.lam; linarith [hS.2.2.1])

theorem mass_comparison (j : GeometricIndex S r bstar)
    (O : Fin (PacketSystem.fiberSystem S (geometricTag S r bstar) j).m)
    (hfloor : S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤
      (PacketSystem.fiberSystem S (geometricTag S r bstar) j).mass O) :
    (PacketSystem.fiberSystem S (geometricTag S r bstar) j).mass O ≤
      4 * (F.localSystem j).mass O := by
  have h := F.amplitude j O hfloor
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  change ‖(PacketSystem.fiberSystem S (geometricTag S r bstar) j).pairing O
      (PacketSystem.fiberSystem S (geometricTag S r bstar) j).input‖ ^ 2 ≤
    4 * ‖(localizedGeometricSystem S r bstar j (F.roots j) (F.color j)).pairing O
      (localizedGeometricSystem S r bstar j (F.roots j) (F.color j)).input‖ ^ 2
  nlinarith only [hsq]

include F in
theorem inputNorm_sq_pos (hC : 0 < C) (j : GeometricIndex S r bstar)
    (O : Fin (PacketSystem.fiberSystem S (geometricTag S r bstar) j).m)
    (hfloor : S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤
      (PacketSystem.fiberSystem S (geometricTag S r bstar) j).mass O)
    (hpos : 0 < (PacketSystem.fiberSystem S (geometricTag S r bstar) j).mass O) :
    0 < geometricInputNorm S B r bstar j ^ 2 := by
  have hmass : 0 < (F.localSystem j).mass O := by
    have hh := F.mass_comparison j O hfloor
    linarith
  have he := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.energy_pos_of_mass_pos
    (S := F.localSystem j) hmass
  change 0 < ∑ i, ‖(F.roots j).co i‖ ^ 2 at he
  exact pos_of_mul_pos_right (he.trans_le (F.energy j)) hC.le

include F in
theorem inputNorm_sq_pos_of_physical_floor (hC : 0 < C) (he : 0 < S.ε)
    (henergy : 0 < ∑ i, ‖S.co i‖ ^ 2)
    (hfloor : ∀ O, S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O)
    (j : GeometricIndex S r bstar) : 0 < geometricInputNorm S B r bstar j ^ 2 := by
  classical
  have hj := ((geometricLocalizers S r bstar).equivFin.symm j).property
  change geometricLabel S r bstar j ∈ Finset.univ.image
    (fun O : Fin S.m => nominalGridLocalizerLabel S.ε r (S.ε ^ bstar)
      (S.c O) (S.W O) (S.Y O)) at hj
  obtain ⟨O, _, hO⟩ := Finset.mem_image.mp hj
  have htag : geometricTag S r bstar O = j :=
    geometricLabel_injective S r bstar ((geometricLabel_tag S r bstar O).trans hO)
  obtain ⟨i, hi⟩ := (mem_range_fiberObservation_iff (geometricTag S r bstar) j O).mpr htag
  have hfloori : S.ε ^ floorPower * (∑ a, ‖S.co a‖ ^ 2) ≤
      (PacketSystem.fiberSystem S (geometricTag S r bstar) j).mass i := by
    change S.ε ^ floorPower * (∑ a, ‖S.co a‖ ^ 2) ≤
      S.mass (fiberObservation (geometricTag S r bstar) j i)
    rw [hi]
    exact hfloor O
  exact F.inputNorm_sq_pos hC j i hfloori
    ((mul_pos (Real.rpow_pos_of_pos he _) henergy).trans_le hfloori)

end GeometricCutFamily

/-- The simultaneous geometric family is CONSTRUCTED from fixed analytic
bounds, a duration floor and the original output floor. No local physical
cut or class/energy/clock guard is assumed as an input. -/
theorem uniform_geometric_cut_families (B : ClassBounds) (hB : B.Valid)
    (τ : ℝ) (hτ : 0 < τ) (hτH : τ ≤ B.Hhi)
    (floorPower ξ P : ℝ) (hξ : 0 < ξ) (hP : 0 < P)
    (hpower : floorPower / 2 + ξ + 1 ≤ τ * P) :
    ∃ (B' : ClassBounds) (C Q E Kenergy ε₀ : ℝ) (H : ℕ → ℝ),
      B'.Valid ∧ 0 < C ∧ 0 ≤ Q ∧ 0 ≤ E ∧ 0 ≤ Kenergy ∧
      (∀ k, 0 ≤ H k) ∧ 0 < ε₀ ∧
      ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ r bstar : ℝ, 0 ≤ r → 0 ≤ bstar →
      2 * bstar ≤ S.HP - S.t → τ ≤ S.t - r →
      Nonempty (GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H) := by
  classical
  obtain ⟨A₀, D, C, Q, E, Kenergy, ε₀, J, H, hA₀, hD, hC, hQ, hE, hKenergy,
    hJ, hH, hε₀, hinput, hB', hcuts⟩ :=
    uniform_nominal_central_systems B hB τ hτ hτH floorPower ξ P hξ hP hpower
  let B' := ClassBounds.nominalCutBounds B A₀ D τ J
  refine ⟨B', C, Q, E, Kenergy, min ε₀ 1, H, hB', hC, hQ, hE, hKenergy,
    hH, lt_min hε₀ (by norm_num), ?_⟩
  intro S hS heps r bstar hr hb hbHP ht
  have hfamily (j : GeometricIndex S r bstar) := by
    have hg := geometric_fiber_geometry hS r bstar hr hb j
    exact hcuts (PacketSystem.fiberSystem S (geometricTag S r bstar) j) hg.1 heps
      r bstar (geometricAnchor S r bstar j) (geometricVelocity S r bstar j)
      (geometricPosition S r bstar j) hr hb hg.2.1 hbHP ht hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2
  choose roots colors hvalid hcount henergy hfloor hcanonical htails hamplitude htransfer using hfamily
  exact ⟨{
    roots := roots
    color := fun j O => (colors j O).val
    valid := hvalid
    count := hcount
    energy := henergy
    floor := hfloor
    input_energy := fun j => hinput S hS bstar (geometricVelocity S r bstar j)
    canonical := hcanonical
    tails := htails
    amplitude := hamplitude
    transfer := htransfer }⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
