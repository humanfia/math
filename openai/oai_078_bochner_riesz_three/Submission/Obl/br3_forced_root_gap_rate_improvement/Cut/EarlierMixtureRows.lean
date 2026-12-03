-- Adapted from this LOT tree, obligation o150, session x0544, commit 43511db72865da7b7219e15c7661ebfd7c7abfcf
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/EarlierMixtureRows.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.EarlierMixture

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

private theorem endpointLaw_system_congr {T U : PacketSystem} (h : T = U) {k : ℕ}
    (p : Fin T.m → Fin k → ℝ) (q : Fin U.m → Fin k → ℝ) (hp : HEq p q)
    (D : Fin k → Aperture) : T.EndpointLaw p D ↔ U.EndpointLaw q D := by
  cases h
  cases hp
  rfl

private theorem scoreNat_system_congr {T U : PacketSystem} (h : T = U) {k : ℕ}
    (p : Fin T.m → Fin k → ℝ) (q : Fin U.m → Fin k → ℝ) (hp : HEq p q)
    (D : Fin k → Aperture) (γ : ℝ) : T.scoreNat γ p D = U.scoreNat γ q D := by
  cases h
  cases hp
  rfl

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

/-- The actual geometric mixture, retaining its exact physical row
law. This metadata carries the outgoing conditional credit of a cut. -/
theorem exists_earlier_geometric_mixture_full_rows
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) (γ : ℝ)
    (k : GeometricIndex S r bstar → ℕ) (μ : GeometricIndex S r bstar → ℝ)
    (p : ∀ j, Fin (F.roots j).n → Fin (k j) → ℝ)
    (ap : ∀ j, Fin (k j) → Aperture)
    (hμ : ∀ j, 0 ≤ μ j) (hμsum : (∑ j, μ j) = 1)
    (hp : ∀ j i a, 0 ≤ p j i a)
    (hlaw : ∀ j, μ j ≠ 0 → (F.earlierCellSystem color j).EndpointLaw (p j) (ap j)) :
    ∃ (N : ℕ) (q : Fin (Fintype.card F.EarlierIndex) → Fin N → ℝ)
      (D : Fin N → Aperture),
      (F.earlierSystem color).EndpointLaw q D ∧
      (∀ O, (∑ a, q O a) = μ (F.earlierRoot O).1 *
        ∑ a, p (F.earlierRoot O).1 (F.earlierRoot O).2 a) ∧
      (∀ O a, 0 < q O a → ∃ (j : GeometricIndex S r bstar)
        (i : Fin (F.roots j).n) (b : Fin (k j)),
        F.earlierRoot O = ⟨j, i⟩ ∧ μ j ≠ 0 ∧ 0 < p j i b ∧ D a = ap j b) ∧
      (F.earlierSystem color).scoreNat γ q D =
        (∑ j, Real.negMulLog (μ j)) +
          ∑ j, μ j * (F.earlierCellSystem color j).scoreNat γ (p j) (ap j) := by
  classical
  let A := (j : GeometricIndex S r bstar) × Fin (k j)
  let f := (Fintype.equivFin A).symm
  let q := fun O a => FiniteCut.mixtureTable μ (fun j => FiniteCut.sigmaTable j (p j))
    (F.earlierRoot O) (f a)
  let D := fun a => ap (f a).1 (f a).2
  let T := FiniteCut.PacketSystem.withFiniteObservations S r
    (fun o : F.EarlierIndex => (F.earlierCellSystem color o.1).c o.2)
    (fun o => (F.earlierCellSystem color o.1).W o.2)
    (fun o => (F.earlierCellSystem color o.1).Y o.2)
    (fun o => (F.earlierCellSystem color o.1).ψ o.2)
    (fun o => color ((Fintype.equivFin F.EarlierIndex) o))
  have hsys : T = F.earlierSystem color := by
    dsimp only [T]
    simp only [FiniteCut.PacketSystem.withFiniteObservations, earlierSystem,
      earlierSite, Sigma.eta, Equiv.apply_symm_apply]
  have hh := FiniteCut.PacketSystem.physical_sigma_mixture S
    (I := GeometricIndex S r bstar) (O := fun j => Fin (F.roots j).n)
    (A := fun j => Fin (k j)) r γ μ p
    (fun j i => (F.earlierCellSystem color j).c i)
    (fun j i => (F.earlierCellSystem color j).W i)
    (fun j i => (F.earlierCellSystem color j).Y i)
    (fun j i => (F.earlierCellSystem color j).ψ i)
    (fun o => color ((Fintype.equivFin F.EarlierIndex) o)) ap hμ hμsum hp
    (fun j hj => (hlaw j hj).2.1) (fun j hj i a ha => (hlaw j hj).2.2 i a ha)
  dsimp only at hh
  have hlawT : T.EndpointLaw q D := hh.1
  have hsT : T.scoreNat γ q D = (∑ j, Real.negMulLog (μ j)) +
      ∑ j, μ j * (F.earlierCellSystem color j).scoreNat γ (p j) (ap j) := by
    have hs := hh.2
    have hlocal (j : GeometricIndex S r bstar) :
        Submission.Lib.BR3PacketScore.packetScoreNat (p j)
          (fun i => ‖packetTest S.lam S.Φ ((F.earlierCellSystem color j).c i)
            (PacketSystem.atDuration S r).ρt ((F.earlierCellSystem color j).W i)
            ((F.earlierCellSystem color j).Y i) ((F.earlierCellSystem color j).ψ i) S.input‖ ^ 2)
          (fun a => apWeight γ (ap j a).b (ap j a).a) S.ℓ =
        (F.earlierCellSystem color j).scoreNat γ (p j) (ap j) :=
      Submission.Lib.BR3PacketScore.packetScoreNat_eq_frozen (p j) (hp j) _ _ _
    simp_rw [hlocal] at hs
    exact hs
  refine ⟨Fintype.card A, q, D, ?_, ?_, ?_, ?_⟩
  · exact (endpointLaw_system_congr hsys q q HEq.rfl D).mp hlawT
  · intro O
    change (∑ a, (fun a => FiniteCut.mixtureTable μ
      (fun j => FiniteCut.sigmaTable j (p j)) (F.earlierRoot O) a) (f a)) = _
    rw [f.sum_comp]
    simp only [FiniteCut.mixtureTable, Finset.sum_comm, ← Finset.mul_sum]
    rcases F.earlierRoot O with ⟨j, i⟩
    rw [Finset.sum_eq_single j]
    · rw [FiniteCut.sigmaTable_sum_row]
    · intro l _ hlj
      have hz : (∑ a : A, FiniteCut.sigmaTable
          (O := fun j => Fin (F.roots j).n) (A := fun j => Fin (k j))
          l (p l) (⟨j, i⟩ : F.EarlierIndex) a) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        simp only [FiniteCut.sigmaTable, Ne.symm hlj, dite_false]
      rw [hz, mul_zero]
    · simp
  · intro O a ha
    obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun j _ => mul_nonneg (hμ j)
        (FiniteCut.sigmaTable_nonneg (O := fun j => Fin (F.roots j).n)
          (A := fun j => Fin (k j)) j (p j) (hp j) _ _))).mp ha
    have hμj : μ j ≠ 0 := (mul_ne_zero_iff.mp hj.ne').1
    have hσ : 0 < FiniteCut.sigmaTable j (p j) (F.earlierRoot O) (f a) :=
      pos_of_mul_pos_right hj (hμ j)
    obtain ⟨i, b, ho, hb, hab⟩ := FiniteCut.sigmaTable_positive
      (O := fun j => Fin (F.roots j).n) (A := fun j => Fin (k j)) j (p j) _ _ hσ
    refine ⟨j, i, b, ho, hμj, hab, ?_⟩
    change ap (f a).1 (f a).2 = ap j b
    rw [hb]
  · exact (scoreNat_system_congr hsys q q HEq.rfl D γ).symm.trans hsT

/-- The actual geometric mixture, retaining its exact physical row
law. This metadata carries the outgoing conditional credit of a cut. -/
theorem exists_earlier_geometric_mixture_rows
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) (γ : ℝ)
    (k : GeometricIndex S r bstar → ℕ) (μ : GeometricIndex S r bstar → ℝ)
    (p : ∀ j, Fin (F.roots j).n → Fin (k j) → ℝ)
    (ap : ∀ j, Fin (k j) → Aperture)
    (hμ : ∀ j, 0 ≤ μ j) (hμsum : (∑ j, μ j) = 1)
    (hp : ∀ j i a, 0 ≤ p j i a)
    (hlaw : ∀ j, μ j ≠ 0 → (F.earlierCellSystem color j).EndpointLaw (p j) (ap j)) :
    ∃ (N : ℕ) (q : Fin (Fintype.card F.EarlierIndex) → Fin N → ℝ)
      (D : Fin N → Aperture),
      (F.earlierSystem color).EndpointLaw q D ∧
      (∀ O, (∑ a, q O a) = μ (F.earlierRoot O).1 *
        ∑ a, p (F.earlierRoot O).1 (F.earlierRoot O).2 a) ∧
      (∀ O a, 0 < q O a → ∃ (j : GeometricIndex S r bstar)
        (i : Fin (F.roots j).n) (b : Fin (k j)),
        μ j ≠ 0 ∧ 0 < p j i b ∧ D a = ap j b) ∧
      (F.earlierSystem color).scoreNat γ q D =
        (∑ j, Real.negMulLog (μ j)) +
          ∑ j, μ j * (F.earlierCellSystem color j).scoreNat γ (p j) (ap j) := by
  obtain ⟨N, q, D, hD, hrow, hprov, hscore⟩ :=
    F.exists_earlier_geometric_mixture_full_rows color γ k μ p ap hμ hμsum hp hlaw
  refine ⟨N, q, D, hD, hrow, ?_, hscore⟩
  intro O a ha
  obtain ⟨j, i, b, _, hj, hb, hA⟩ := hprov O a ha
  exact ⟨j, i, b, hj, hb, hA⟩

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
