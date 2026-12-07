-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/EarlierMixture.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.EarlierQueries
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.PhysicalMixture

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

/-- Join laws on distinct geometric parts of the actual earlier physical
family. The current geometric entropy is retained exactly. Auxiliary
classes in a cell must already have been merged on its physical rows. -/
theorem exists_earlier_geometric_mixture
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) (γ : ℝ)
    {Bₑ : ClassBounds} (hearlier : (F.earlierSystem color).InClass Bₑ)
    (k : GeometricIndex S r bstar → ℕ) (μ : GeometricIndex S r bstar → ℝ)
    (p : ∀ j, Fin (F.roots j).n → Fin (k j) → ℝ)
    (ap : ∀ j, Fin (k j) → Aperture)
    (hμ : ∀ j, 0 ≤ μ j) (hμsum : (∑ j, μ j) = 1)
    (hp : ∀ j i a, 0 ≤ p j i a)
    (hlaw : ∀ j, μ j ≠ 0 → (F.earlierCellSystem color j).EndpointLaw (p j) (ap j)) :
    ∃ T : PacketSystem, T.InClass Bₑ ∧
      Submission.Obl.br3_forced_root_gap_rate_improvement.PacketSystem.SameInput S T ∧
      T.t = r ∧ T.ε = S.ε ∧ T.HP = S.HP ∧
      ∃ (N : ℕ) (q : Fin T.m → Fin N → ℝ)
      (D : Fin N → Aperture),
      T.EndpointLaw q D ∧
      (∀ i a, 0 < q i a → ∃ (j : GeometricIndex S r bstar)
        (o : Fin (F.roots j).n) (b : Fin (k j)),
        μ j ≠ 0 ∧ 0 < p j o b ∧ D a = ap j b) ∧
      T.scoreNat γ q D =
        (∑ j, Real.negMulLog (μ j)) +
          ∑ j, μ j * (F.earlierCellSystem color j).scoreNat γ (p j) (ap j) := by
  classical
  let A := (j : GeometricIndex S r bstar) × Fin (k j)
  let f := (Fintype.equivFin A).symm
  let q := fun i a => FiniteCut.mixtureTable μ (fun j => FiniteCut.sigmaTable j (p j))
    (F.earlierRoot i) (f a)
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
    (fun j o => (F.earlierCellSystem color j).c o)
    (fun j o => (F.earlierCellSystem color j).W o)
    (fun j o => (F.earlierCellSystem color j).Y o)
    (fun j o => (F.earlierCellSystem color j).ψ o)
    (fun o => color ((Fintype.equivFin F.EarlierIndex) o)) ap hμ hμsum hp
    (fun j hj => (hlaw j hj).2.1) (fun j hj o a ha => (hlaw j hj).2.2 o a ha)
  dsimp only at hh
  have hlocal (j : GeometricIndex S r bstar) :
      Submission.Lib.BR3PacketScore.packetScoreNat (p j)
        (fun o => ‖packetTest S.lam S.Φ ((F.earlierCellSystem color j).c o)
          (PacketSystem.atDuration S r).ρt ((F.earlierCellSystem color j).W o)
          ((F.earlierCellSystem color j).Y o) ((F.earlierCellSystem color j).ψ o) S.input‖ ^ 2)
        (fun a => apWeight γ (ap j a).b (ap j a).a) S.ℓ =
      (F.earlierCellSystem color j).scoreNat γ (p j) (ap j) :=
    Submission.Lib.BR3PacketScore.packetScoreNat_eq_frozen (p j) (hp j) _ _ _
  refine ⟨T, hsys.symm ▸ hearlier, ?_, rfl, rfl, rfl,
    Fintype.card A, q, D, hh.1, ?_, ?_⟩
  · exact ⟨r, Fintype.card F.EarlierIndex, T.c, T.W, T.Y, T.ψ, T.scol, rfl⟩
  · intro (i : Fin (Fintype.card F.EarlierIndex)) a ha
    obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun j _ => mul_nonneg (hμ j)
        (FiniteCut.sigmaTable_nonneg (O := fun j => Fin (F.roots j).n)
          (A := fun j => Fin (k j)) j (p j) (hp j) _ _))).mp ha
    have hμj : μ j ≠ 0 := (mul_ne_zero_iff.mp hj.ne').1
    have hσ : 0 < FiniteCut.sigmaTable j (p j) (F.earlierRoot i) (f a) :=
      pos_of_mul_pos_right hj (hμ j)
    obtain ⟨o, b, ho, hb, hab⟩ := FiniteCut.sigmaTable_positive
      (O := fun j => Fin (F.roots j).n) (A := fun j => Fin (k j)) j (p j) _ _ hσ
    refine ⟨j, o, b, hμj, hab, ?_⟩
    change ap (f a).1 (f a).2 = ap j b
    rw [hb]
  · have hs := hh.2
    simp_rw [hlocal] at hs
    exact hs

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
