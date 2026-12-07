import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedFamily
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricClock

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical

/-- All possible base-depth bins are constructed simultaneously, before
the actual width bin or any normal predictor is selected. -/
abbrev PreparedBaseFamilies (S : PacketSystem) (B B' : ClassBounds)
    (r floorPower C Q E Kenergy γ ξ η : ℝ) (H : ℕ → ℝ) :=
  ∀ n : PreparedBaseBin S η,
    PreparedCutFamily S B B' r ((n.val : ℝ) * η) floorPower C Q E Kenergy γ ξ H

theorem uniform_prepared_base_families (B : ClassBounds) (hB : B.Valid)
    (τ : ℝ) (hτ : 0 < τ) (hτH : τ ≤ B.Hhi)
    (floorPower ξ P γ η : ℝ) (hξ : 0 < ξ) (hP : 0 < P) (hη : 0 < η)
    (hpower : floorPower / 2 + ξ + 1 ≤ τ * P) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∃ (B' : ClassBounds) (C Q E Kenergy ε₀ : ℝ) (H : ℕ → ℝ),
      B'.Valid ∧ 0 < C ∧ 0 ≤ Q ∧ 0 ≤ E ∧ 0 ≤ Kenergy ∧
      (∀ k, 0 ≤ H k) ∧ 0 < ε₀ ∧
      ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      0 < (∑ i, ‖S.co i‖ ^ 2) →
      (∀ O, S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) →
      ∀ r : ℝ, 0 ≤ r → τ ≤ S.t - r →
      Nonempty (PreparedBaseFamilies S B B' r floorPower C Q E Kenergy γ ξ η H) := by
  obtain ⟨B', C, Q, E, Kenergy, ε₀, H, hB', hC, hQ, hE, hK, hH, hε₀, Hfamily⟩ :=
    uniform_prepared_cut_families B hB τ hτ hτH floorPower ξ P γ hξ hP hpower hγ hγ1
  refine ⟨B', C, Q, E, Kenergy, ε₀, H, hB', hC, hQ, hE, hK, hH, hε₀, ?_⟩
  intro S hS hε henergy hfloor r hr ht
  exact ⟨fun n => Classical.choice (Hfamily S hS hε henergy hfloor r
    ((n.val : ℝ) * η) hr (preparedBaseBin_bounds hS hη n).1
    (preparedBaseBin_bounds hS hη n).2 ht)⟩

namespace PreparedBaseFamilies

variable {S : PacketSystem} {B B' : ClassBounds}
  {r floorPower C Q E Kenergy γ ξ η : ℝ} {H : ℕ → ℝ}
  (L : PreparedBaseFamilies S B B' r floorPower C Q E Kenergy γ ξ η H)

abbrev SourceIndex := (n : PreparedBaseBin S η) × (L n).family.EarlierIndex

noncomputable def sourceTime (z : L.SourceIndex) : ℝ :=
  geometricClock S r ((z.1.val : ℝ) * η) z.2.1

noncomputable def nominalTime (z : L.SourceIndex) : ℝ :=
  geometricAnchor S r ((z.1.val : ℝ) * η) z.2.1

noncomputable def sourceVelocity (z : L.SourceIndex) : E2 :=
  FiniteCut.localVelocity (S.ε ^ ((z.1.val : ℝ) * η))
    (geometricVelocity S r ((z.1.val : ℝ) * η) z.2.1)
    (((L z.1).family.roots z.2.1).V z.2.2)

noncomputable def nominalPosition (z : L.SourceIndex) : E2 :=
  FiniteCut.localVelocity (S.ε ^ r * S.ε ^ ((z.1.val : ℝ) * η))
    (geometricPosition S r ((z.1.val : ℝ) * η) z.2.1)
    (((L z.1).family.roots z.2.1).X z.2.2)

/-- The canonical root is referred to its ORIGINAL dyadic coarse time,
so its key is the outgoing state's own buffered key. -/
noncomputable def sourcePosition (z : L.SourceIndex) : E2 :=
  L.nominalPosition z + (L.sourceTime z - L.nominalTime z) • L.sourceVelocity z

set_option backward.isDefEq.respectTransparency false in
/-- The menu's point is the physical earlier site's literal buffered
point, including the contained-anchor time shear. -/
theorem source_point_earlier (hS : S.InClass B) (hr : 0 ≤ r)
    (n : PreparedBaseBin S η)
    (color : Fin (Fintype.card (L n).family.EarlierIndex) → ℕ)
    (O : Fin (Fintype.card (L n).family.EarlierIndex)) :
    let z : L.SourceIndex := ⟨n, (L n).family.earlierRoot O⟩
    L.sourceTime z = PacketSystem.earlierCenter ((L n).family.earlierSystem color) r
        (((L n).family.earlierSystem color).c O) ∧
    L.sourceVelocity z = ((L n).family.earlierSystem color).W O ∧
    L.sourcePosition z = PacketSystem.earlierPosition ((L n).family.earlierSystem color) r
      (((L n).family.earlierSystem color).c O) (((L n).family.earlierSystem color).W O)
      (((L n).family.earlierSystem color).Y O) := by
  intro z
  have ht : L.sourceTime z = PacketSystem.earlierCenter ((L n).family.earlierSystem color) r
      (((L n).family.earlierSystem color).c O) := by
    exact (geometricAnchor_earlierCenter hS hr ((L n).family.earlierRoot O).1).symm
  refine ⟨ht, rfl, ?_⟩
  change L.nominalPosition z + (L.sourceTime z - L.nominalTime z) • L.sourceVelocity z = _
  rw [ht]
  rfl

/-- The simultaneous buffer's literal physical proximity predicate.
It is fixed on all canonical menu points before any width bin is chosen. -/
def Possible (Cb u h θ : ℝ) (O : Fin S.m) (z : L.SourceIndex) : Prop :=
  L.sourceTime z = PacketSystem.earlierCenter S r (S.c O) ∧
  ‖L.sourceVelocity z - S.W O‖ ≤ Cb * S.ε ^ u ∧
  ‖L.sourcePosition z + (S.c O - L.sourceTime z) • L.sourceVelocity z - S.Y O‖ ≤
    Cb * S.ε ^ (r + u + h - θ)

end PreparedBaseFamilies

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
