import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricClasses
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.AssignedGeometry

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical

noncomputable def preparedMassBinCount (B' : ClassBounds) (E ξ : ℝ) : ℕ :=
  ⌈(E * B'.Hhi + ξ) / ξ⌉₊ + 1

noncomputable def preparedCapBinCount (B' : ClassBounds) (Q ξ : ℝ) : ℕ :=
  ⌈((Q * B'.Hhi + ξ) + 2 * (B'.Hhi / 2)) / ξ⌉₊ + 1

/-- The literal canonical family, its whole coefficient classes and their
fixed assigned frames, all before buffering, numerical cuts or winners. -/
structure PreparedCutFamily (S : PacketSystem) (B B' : ClassBounds)
    (r bstar floorPower C Q E Kenergy γ ξ : ℝ) (H : ℕ → ℝ) where
  family : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H
  classes : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (family.localSystem j).V (family.localSystem j).X
      (family.localSystem j).co Finset.univ S.ε S.ℓ γ ((family.localSystem j).HP / 2) ξ
      (preparedMassBinCount B' E ξ) (preparedCapBinCount B' Q ξ)
  assigned : ∀ j, (classes j).AssignedGeometry

/-- Uniform construction of all pre-winner physical and assigned data.
The one precision precedes the real base depth as well as every source
population and sample law. -/
theorem uniform_prepared_cut_families (B : ClassBounds) (hB : B.Valid)
    (τ : ℝ) (hτ : 0 < τ) (hτH : τ ≤ B.Hhi)
    (floorPower ξ P γ : ℝ) (hξ : 0 < ξ) (hP : 0 < P)
    (hpower : floorPower / 2 + ξ + 1 ≤ τ * P) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∃ (B' : ClassBounds) (C Q E Kenergy ε₀ : ℝ) (H : ℕ → ℝ),
      B'.Valid ∧ 0 < C ∧ 0 ≤ Q ∧ 0 ≤ E ∧ 0 ≤ Kenergy ∧
      (∀ k, 0 ≤ H k) ∧ 0 < ε₀ ∧
      ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      0 < (∑ i, ‖S.co i‖ ^ 2) →
      (∀ O, S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) →
      ∀ r bstar : ℝ, 0 ≤ r → 0 ≤ bstar →
      2 * bstar ≤ S.HP - S.t → τ ≤ S.t - r →
      Nonempty (PreparedCutFamily S B B' r bstar floorPower C Q E Kenergy γ ξ H) := by
  obtain ⟨B', C, Q, E, Kenergy, ε₀, H, hB', hC, hQ, hE, hK, hH, hε₀, Hfamily⟩ :=
    uniform_geometric_class_families B hB τ hτ hτH floorPower ξ P hξ hP hpower
  refine ⟨B', C, Q, E, Kenergy, ε₀, H, hB', hC, hQ, hE, hK, hH, hε₀, ?_⟩
  intro S hS hε henergy hfloor r bstar hr hb hbHP ht
  obtain ⟨F, hmenu⟩ := Hfamily S hS hε henergy hfloor r bstar hr hb hbHP ht
  let M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ
        (preparedMassBinCount B' E ξ) (preparedCapBinCount B' Q ξ) :=
    fun j => Classical.choice (hmenu γ hγ hγ1 j)
  have hHlocal (j : GeometricIndex S r bstar) : 0 ≤ (F.localSystem j).HP / 2 := by
    have hτ' := hB'.2.1.le.trans hB'.2.2.1
    have hHP := (F.valid j).2.2.2.1
    linarith only [hτ', hHP]
  let G := fun j => Classical.choice ((M j).exists_assignedGeometry (hHlocal j) hξ)
  exact ⟨⟨F, M, G⟩⟩

/-- The exact finite set of possible base bins of this system. -/
abbrev PreparedBaseBin (S : PacketSystem) (η : ℝ) :=
  Fin (⌊((S.HP - S.t) / 2) / η⌋₊ + 1)

theorem preparedBaseBin_bounds {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {η : ℝ} (hη : 0 < η) (n : PreparedBaseBin S η) :
    0 ≤ (n.val : ℝ) * η ∧ 2 * ((n.val : ℝ) * η) ≤ S.HP - S.t := by
  have hu : 0 ≤ (S.HP - S.t) / 2 := by linarith [hS.2.2.2.2.2.2.1]
  have hle : (n.val : ℝ) ≤ ((S.HP - S.t) / 2) / η := by
    have hn : n.val ≤ ⌊((S.HP - S.t) / 2) / η⌋₊ := Nat.le_of_lt_succ n.isLt
    exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (div_nonneg hu hη.le))
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hη.le, by
    have hh := (le_div_iff₀ hη).mp hle
    linarith only [hh]⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
