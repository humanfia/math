import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.CurrentEarlier
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.IsotropicEarlierRows

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cut

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

namespace GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}

/-- Exact row metadata for the actual CURRENT-law isotropic continuation.
The original synthesis is tested once on each canonical physical row. -/
theorem exists_current_isotropic_rows (W : F.CurrentWinnerData x R prep)
    (hS : S.InClass B) (hC : 0 < C)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {γ ξ : ℝ}
    (hrt : r ≤ S.HP) {nm ng : ℕ} (hq : 0 < q)
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
    (ret : ∀ j : GeometricIndex S r bstar × Fin q, Finset (Fin (F.localSystem j.1).n))
    (hret : ∀ j, ret j ⊆ (M j.1).whole (tag j))
    (hne : ∀ j, 0 < W.currentProb j → (ret j).Nonempty) :
    ∃ (N : ℕ) (p : Fin (Fintype.card F.EarlierIndex) → Fin N → ℝ)
      (ap : Fin N → Aperture),
      (F.earlierSystem color).EndpointLaw p ap ∧
      (∀ O, (∑ a, p O a) = ∑ a : Fin q,
        W.currentProb ((F.earlierRoot O).1, a) *
          (if (F.earlierRoot O).2 ∈ ret ((F.earlierRoot O).1, a) then
            1 / ((ret ((F.earlierRoot O).1, a)).card : ℝ) else 0)) ∧
      (∀ O a, 0 < p O a →
        (ap a).b = (S.HP - r) / 2 ∧ (ap a).a = (S.HP - r) / 2) ∧
      entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) +
        (∑ j, W.currentProb j * W.isotropicEarlierValue M tag ret j) ≤
          (F.earlierSystem color).scoreNat γ p ap +
            (3 / 2 : ℝ) * ξ * S.ℓ + 3 * Real.log C + (3 / 2 : ℝ) * Real.log q := by
  classical
  letI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let geo := fun ω => geometricTag S r bstar (x.site ω)
  let aux := fun j ω => W.win j (geometricSite S r bstar j (x.site ω))
  obtain ⟨A⟩ := exists_current_joint_marginals x.probability geo aux x.nonneg x.total
  obtain ⟨N, p, ap, hp, hrow, hshape, hs⟩ := F.exists_isotropic_class_earlier_rows
    hS hC color hrt M A.μ A.α (fun j a => tag (j, a)) (fun j a => ret (j, a))
    A.μ_nonneg A.μ_total A.α_nonneg (fun j _ => A.α_total j)
    (fun j a => hret (j, a)) (fun j hj a ha => hne (j, a) (A.positive_joint hj ha))
  refine ⟨N, p, ap, hp, ?_, hshape, ?_⟩
  · intro O
    rw [hrow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← mul_assoc, ← A.joint]
    split_ifs with h₁ h₂
    all_goals simp only [mul_zero]
    all_goals first | rfl | contradiction
  · have he := A.entropy x.nonneg x.total
    have hexp := A.expectation (W.isotropicEarlierValue M tag ret)
    simp only [Fintype.card_fin] at hs
    change (∑ j, Real.negMulLog (A.μ j)) +
        (∑ j, A.μ j * ((∑ a, Real.negMulLog (A.α j a)) +
          ∑ a, A.α j a * W.isotropicEarlierValue M tag ret (j, a))) ≤ _ at hs
    simp_rw [mul_add, Finset.sum_add_distrib] at hs
    rw [← add_assoc, hexp, ← he] at hs
    exact hs

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
