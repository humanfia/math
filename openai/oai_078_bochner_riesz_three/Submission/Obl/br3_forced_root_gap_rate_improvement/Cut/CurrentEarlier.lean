-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/CurrentEarlier.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentCertificates
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentMarginals
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.EarlierClassBounds

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}

noncomputable abbrev currentProb (W : F.CurrentWinnerData x R prep)
    (j : GeometricIndex S r bstar × Fin q) : ℝ :=
  fiberMass x.probability (F.jointWinnerTag x W.win) j

noncomputable def retainedEarlierValue (W : F.CurrentWinnerData x R prep)
    {γ ξ : ℝ} {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
    (ret : ∀ j : GeometricIndex S r bstar × Fin q, Finset (Fin (F.localSystem j.1).n))
    (j : GeometricIndex S r bstar × Fin q) : ℝ :=
  Real.log ((M j.1).whole (tag j)).card +
    (3 / 2 : ℝ) * Real.log ((M j.1).mass (tag j).1) +
    (1 / 2 : ℝ) * (((tag j).2.val : ℝ) * ξ) * S.ℓ -
    (3 / 2 : ℝ) * Real.log ((((M j.1).whole (tag j)).card : ℝ) / (ret j).card) + bstar * S.ℓ

/-- Earlier retained-class tests are constructed with the exact CURRENT
joint geometric/winner marginal. This also permits the whole greedy class
in place of a retained subset, while keeping the current winner law. -/
theorem exists_current_retained_earlier_test
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (W : F.CurrentWinnerData x R prep) (hS : S.InClass B) (hC : 0 < C)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {γ K ξ : ℝ}
    {Bₑ : ClassBounds} (hearlier : (F.earlierSystem color).InClass Bₑ)
    (hroot : S.RootBoundedS γ K) (hξ : 0 < ξ) (hr : 0 ≤ r) (hb : 0 ≤ bstar)
    (hH : 0 ≤ (S.HP - r - 2 * bstar) / 2) {nm ng : ℕ} (hq : 0 < q)
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
    (ret : ∀ j : GeometricIndex S r bstar × Fin q, Finset (Fin (F.localSystem j.1).n))
    (hret : ∀ j, ret j ⊆ (M j.1).whole (tag j))
    (hne : ∀ j, 0 < W.currentProb j → (ret j).Nonempty) :
    ∃ U : ScoreTest, U.Valid Bₑ γ ∧
      PacketSystem.SameInput S U.system ∧ U.system.t = r ∧ U.rootBound = K ∧
      entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) +
        (∑ j, W.currentProb j * W.retainedEarlierValue M tag ret j) ≤
          U.score γ + 2 * ξ * S.ℓ + 3 * Real.log C +
            (1 / 2 : ℝ) * Real.log 4 + (3 / 2 : ℝ) * Real.log q := by
  classical
  letI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let geo := fun ω => geometricTag S r bstar (x.site ω)
  let aux := fun j ω => W.win j (geometricSite S r bstar j (x.site ω))
  obtain ⟨A⟩ := exists_current_joint_marginals x.probability geo aux x.nonneg x.total
  obtain ⟨U, hU, hsame, ht, hK, hs⟩ := F.exists_retained_class_earlier_test
    hS hC color hearlier hroot hξ hr hb hH M A.μ A.α
    (fun j a => tag (j, a)) (fun j a => ret (j, a))
    A.μ_nonneg A.μ_total A.α_nonneg (fun j _ => A.α_total j)
    (fun j a => hret (j, a)) (fun j hj a ha => hne (j, a) (A.positive_joint hj ha))
  refine ⟨U, hU, hsame, ht, hK, ?_⟩
  have he := A.entropy x.nonneg x.total
  have hexp := A.expectation (W.retainedEarlierValue M tag ret)
  simp only [Fintype.card_fin] at hs
  change (∑ j, Real.negMulLog (A.μ j)) +
      (∑ j, A.μ j * (∑ a, Real.negMulLog (A.α j a))) +
      (∑ j, A.μ j * (∑ a, A.α j a * W.retainedEarlierValue M tag ret (j, a))) ≤
    U.score γ + 2 * ξ * S.ℓ + 3 * Real.log C +
      (1 / 2 : ℝ) * Real.log 4 + (3 / 2 : ℝ) * Real.log q at hs
  rw [hexp, ← he] at hs
  exact hs

noncomputable def isotropicEarlierValue (W : F.CurrentWinnerData x R prep)
    {γ ξ : ℝ} {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
    (ret : ∀ j : GeometricIndex S r bstar × Fin q, Finset (Fin (F.localSystem j.1).n))
    (j : GeometricIndex S r bstar × Fin q) : ℝ :=
  Real.log (ret j).card + (3 / 2 : ℝ) * Real.log ((M j.1).mass (tag j).1) +
    ((S.HP - r) / 2) * S.ℓ

/-- The exact isotropic earlier law retains the same actual current
joint marginal. It tests the original input and requires no assigned-fiber
entropy gain. -/
theorem exists_current_isotropic_earlier_test
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (W : F.CurrentWinnerData x R prep) (hS : S.InClass B) (hC : 0 < C)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {γ K ξ : ℝ}
    {Bₑ : ClassBounds} (hearlier : (F.earlierSystem color).InClass Bₑ)
    (hroot : S.RootBoundedS γ K) (hrt : r ≤ S.HP) {nm ng : ℕ} (hq : 0 < q)
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
    (ret : ∀ j : GeometricIndex S r bstar × Fin q, Finset (Fin (F.localSystem j.1).n))
    (hret : ∀ j, ret j ⊆ (M j.1).whole (tag j))
    (hne : ∀ j, 0 < W.currentProb j → (ret j).Nonempty) :
    ∃ U : ScoreTest, U.Valid Bₑ γ ∧
      PacketSystem.SameInput S U.system ∧ U.system.t = r ∧ U.rootBound = K ∧
      (∀ O a, 0 < U.law O a →
        (U.aperture a).b = (S.HP - r) / 2 ∧ (U.aperture a).a = (S.HP - r) / 2) ∧
      entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) +
        (∑ j, W.currentProb j * W.isotropicEarlierValue M tag ret j) ≤
          U.score γ + (3 / 2 : ℝ) * ξ * S.ℓ + 3 * Real.log C +
            (3 / 2 : ℝ) * Real.log q := by
  classical
  letI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let geo := fun ω => geometricTag S r bstar (x.site ω)
  let aux := fun j ω => W.win j (geometricSite S r bstar j (x.site ω))
  obtain ⟨A⟩ := exists_current_joint_marginals x.probability geo aux x.nonneg x.total
  obtain ⟨U, hU, hsame, ht, hK, hshape, hs⟩ := F.exists_isotropic_class_earlier_test
    hS hC color hearlier hroot hrt M A.μ A.α
    (fun j a => tag (j, a)) (fun j a => ret (j, a))
    A.μ_nonneg A.μ_total A.α_nonneg (fun j _ => A.α_total j)
    (fun j a => hret (j, a)) (fun j hj a ha => hne (j, a) (A.positive_joint hj ha))
  refine ⟨U, hU, hsame, ht, hK, hshape, ?_⟩
  have he := A.entropy x.nonneg x.total
  have hexp := A.expectation (W.isotropicEarlierValue M tag ret)
  simp only [Fintype.card_fin] at hs
  change (∑ j, Real.negMulLog (A.μ j)) +
      (∑ j, A.μ j * (∑ a, Real.negMulLog (A.α j a))) +
      (∑ j, A.μ j * (∑ a, A.α j a * W.isotropicEarlierValue M tag ret (j, a))) ≤
    U.score γ + (3 / 2 : ℝ) * ξ * S.ℓ + 3 * Real.log C +
      (3 / 2 : ℝ) * Real.log q at hs
  rw [hexp, ← he] at hs
  exact hs

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
