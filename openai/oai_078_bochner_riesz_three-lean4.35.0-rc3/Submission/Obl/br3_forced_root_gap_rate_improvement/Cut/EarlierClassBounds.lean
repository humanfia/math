-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/EarlierClassBounds.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.EarlierBounds

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

/-- Construct an earlier test from the actual geometric marginal and a
conditional auxiliary-class law. Geometric entropy is kept exactly; only
the auxiliary alphabet is charged when its copies of physical rows merge. -/
theorem exists_refined_earlier_test
    {I : Type*} [Fintype I] [Nonempty I]
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {γ K err : ℝ}
    {Bₑ : ClassBounds} (hearlier : (F.earlierSystem color).InClass Bₑ)
    (hroot : S.RootBoundedS γ K)
    (μ : GeometricIndex S r bstar → ℝ)
    (α L : GeometricIndex S r bstar → I → ℝ) (P : Aperture → Prop)
    (hμ : ∀ j, 0 ≤ μ j) (hμsum : (∑ j, μ j) = 1)
    (hα : ∀ j i, 0 ≤ α j i)
    (hαsum : ∀ j, μ j ≠ 0 → (∑ i, α j i) = 1)
    (hcell : ∀ j, μ j ≠ 0 → ∀ i, α j i ≠ 0 →
      ∃ (N : ℕ) (p : Fin (F.roots j).n → Fin N → ℝ) (D : Fin N → Aperture),
        (F.earlierCellSystem color j).EndpointLaw p D ∧
          (∀ O a, 0 < p O a → P (D a)) ∧
          L j i ≤ (F.earlierCellSystem color j).scoreNat γ p D + err) :
    ∃ U : ScoreTest, U.Valid Bₑ γ ∧
      PacketSystem.SameInput S U.system ∧ U.system.t = r ∧ U.rootBound = K ∧
      (∀ O a, 0 < U.law O a → P (U.aperture a)) ∧
      (∑ j, Real.negMulLog (μ j)) +
        (∑ j, μ j * (∑ i, Real.negMulLog (α j i))) +
        (∑ j, μ j * (∑ i, α j i * L j i)) ≤
          U.score γ + err + (3 / 2 : ℝ) * Real.log (Fintype.card I) := by
  let cost := (3 / 2 : ℝ) * Real.log (Fintype.card I)
  let V := fun j => (∑ i, Real.negMulLog (α j i)) +
    (∑ i, α j i * L j i) - err - cost
  have hquery (j : GeometricIndex S r bstar) (hj : μ j ≠ 0) :
      ∃ (N : ℕ) (p : Fin (F.roots j).n → Fin N → ℝ) (D : Fin N → Aperture),
        (F.earlierCellSystem color j).EndpointLaw p D ∧
          (∀ O a, 0 < p O a → P (D a)) ∧
          V j ≤ (F.earlierCellSystem color j).scoreNat γ p D := by
    have he : 0 ≤ (F.earlierCellSystem color j).ℓ :=
      (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hearlier).le
    obtain ⟨N, p, D, hp, hP, hs⟩ :=
      FiniteCut.PacketSystem.exists_merged_mixture_of_bounds
        (F.earlierCellSystem color j) γ (α j) (fun i => L j i - err) P
        (hα j) (hαsum j hj) he (fun i hi => by
          obtain ⟨N, p, D, hp, hP, hs⟩ := hcell j hj i hi
          exact ⟨N, p, D, hp, hP, by linarith⟩)
    have hid : (∑ i, α j i * (L j i - err)) = (∑ i, α j i * L j i) - err := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hαsum j hj, one_mul]
    rw [hid] at hs
    exact ⟨N, p, D, hp, hP, by dsimp [V, cost]; linarith⟩
  obtain ⟨U, hU, hsame, ht, hK, hP, hs⟩ :=
    F.exists_earlier_test_of_cell_bounds color hearlier hroot μ V P hμ hμsum hquery
  refine ⟨U, hU, hsame, ht, hK, hP, ?_⟩
  have hid : (∑ j, μ j * V j) =
      (∑ j, μ j * (∑ i, Real.negMulLog (α j i))) +
      (∑ j, μ j * (∑ i, α j i * L j i)) - err - cost := by
    simp_rw [V, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hμsum, one_mul]
  rw [hid] at hs
  dsimp [cost] at hs
  linarith

/-- Retained earlier queries for every current class, including the
whole-class query obtained by taking `ret = whole`. The coefficients are
the actual canonical coefficients of the original input. -/
theorem exists_retained_class_earlier_test
    {I : Type*} [Fintype I] [Nonempty I]
    (hS : S.InClass B) (hC : 0 < C)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {γ K ξ : ℝ}
    {Bₑ : ClassBounds} (hearlier : (F.earlierSystem color).InClass Bₑ)
    (hroot : S.RootBoundedS γ K) (hξ : 0 < ξ) (hr : 0 ≤ r) (hb : 0 ≤ bstar)
    (hH : 0 ≤ (S.HP - r - 2 * bstar) / 2) {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.roots j).V (F.roots j).X
        (F.roots j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (μ : GeometricIndex S r bstar → ℝ)
    (α : GeometricIndex S r bstar → I → ℝ)
    (tag : GeometricIndex S r bstar → I → Fin nm × Fin ng)
    (ret : ∀ j : GeometricIndex S r bstar, I → Finset (Fin (F.roots j).n))
    (hμ : ∀ j, 0 ≤ μ j) (hμsum : (∑ j, μ j) = 1)
    (hα : ∀ j i, 0 ≤ α j i)
    (hαsum : ∀ j, μ j ≠ 0 → (∑ i, α j i) = 1)
    (hret : ∀ j i, ret j i ⊆ (M j).whole (tag j i))
    (hne : ∀ j, μ j ≠ 0 → ∀ i, α j i ≠ 0 → (ret j i).Nonempty) :
    ∃ U : ScoreTest, U.Valid Bₑ γ ∧
      PacketSystem.SameInput S U.system ∧ U.system.t = r ∧ U.rootBound = K ∧
      (∑ j, Real.negMulLog (μ j)) +
        (∑ j, μ j * (∑ i, Real.negMulLog (α j i))) +
        (∑ j, μ j * (∑ i, α j i *
          (Real.log ((M j).whole (tag j i)).card +
            (3 / 2 : ℝ) * Real.log ((M j).mass (tag j i).1) +
            (1 / 2 : ℝ) * (((tag j i).2.val : ℝ) * ξ) * S.ℓ -
            (3 / 2 : ℝ) * Real.log
              ((((M j).whole (tag j i)).card : ℝ) / (ret j i).card) + bstar * S.ℓ))) ≤
          U.score γ + 2 * ξ * S.ℓ + 3 * Real.log C +
            (1 / 2 : ℝ) * Real.log 4 +
            (3 / 2 : ℝ) * Real.log (Fintype.card I) := by
  obtain ⟨U, hU, hsame, ht, hK, -, hs⟩ := F.exists_refined_earlier_test
    color hearlier hroot μ α
    (fun j i => Real.log ((M j).whole (tag j i)).card +
      (3 / 2 : ℝ) * Real.log ((M j).mass (tag j i).1) +
      (1 / 2 : ℝ) * (((tag j i).2.val : ℝ) * ξ) * S.ℓ -
      (3 / 2 : ℝ) * Real.log ((((M j).whole (tag j i)).card : ℝ) / (ret j i).card) +
      bstar * S.ℓ)
    (fun _ => True) (err := 2 * ξ * S.ℓ + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4)
    hμ hμsum hα hαsum (fun j hj i hi => by
      obtain ⟨N, p, D, -, hp, hs⟩ := F.exists_retained_earlier_cell hS hC color j
        hξ hr hb hH (M j) (tag j i) (ret j i) (hret j i) (hne j hj i hi)
      exact ⟨N, p, D, hp, fun _ _ _ => trivial, by linarith only [hs]⟩)
  refine ⟨U, hU, hsame, ht, hK, ?_⟩
  linarith only [hs]

/-- Exact isotropic continuation, constructed for an arbitrary current
class marginal. No assigned-fiber entropy gain is used by this test. -/
theorem exists_isotropic_class_earlier_test
    {I : Type*} [Fintype I] [Nonempty I]
    (hS : S.InClass B) (hC : 0 < C)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {γ K ξ : ℝ}
    {Bₑ : ClassBounds} (hearlier : (F.earlierSystem color).InClass Bₑ)
    (hroot : S.RootBoundedS γ K) (hrt : r ≤ S.HP) {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.roots j).V (F.roots j).X
        (F.roots j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (μ : GeometricIndex S r bstar → ℝ)
    (α : GeometricIndex S r bstar → I → ℝ)
    (tag : GeometricIndex S r bstar → I → Fin nm × Fin ng)
    (ret : ∀ j : GeometricIndex S r bstar, I → Finset (Fin (F.roots j).n))
    (hμ : ∀ j, 0 ≤ μ j) (hμsum : (∑ j, μ j) = 1)
    (hα : ∀ j i, 0 ≤ α j i)
    (hαsum : ∀ j, μ j ≠ 0 → (∑ i, α j i) = 1)
    (hret : ∀ j i, ret j i ⊆ (M j).whole (tag j i))
    (hne : ∀ j, μ j ≠ 0 → ∀ i, α j i ≠ 0 → (ret j i).Nonempty) :
    ∃ U : ScoreTest, U.Valid Bₑ γ ∧
      PacketSystem.SameInput S U.system ∧ U.system.t = r ∧ U.rootBound = K ∧
      (∀ O a, 0 < U.law O a →
        (U.aperture a).b = (S.HP - r) / 2 ∧ (U.aperture a).a = (S.HP - r) / 2) ∧
      (∑ j, Real.negMulLog (μ j)) +
        (∑ j, μ j * (∑ i, Real.negMulLog (α j i))) +
        (∑ j, μ j * (∑ i, α j i *
          (Real.log (ret j i).card +
            (3 / 2 : ℝ) * Real.log ((M j).mass (tag j i).1) +
              ((S.HP - r) / 2) * S.ℓ))) ≤
          U.score γ + (3 / 2 : ℝ) * ξ * S.ℓ + 3 * Real.log C +
            (3 / 2 : ℝ) * Real.log (Fintype.card I) := by
  obtain ⟨U, hU, hsame, ht, hK, hP, hs⟩ := F.exists_refined_earlier_test
    color hearlier hroot μ α
    (fun j i => Real.log (ret j i).card +
      (3 / 2 : ℝ) * Real.log ((M j).mass (tag j i).1) + ((S.HP - r) / 2) * S.ℓ)
    (fun D => D.b = (S.HP - r) / 2 ∧ D.a = (S.HP - r) / 2)
    (err := (3 / 2 : ℝ) * ξ * S.ℓ + 3 * Real.log C)
    hμ hμsum hα hαsum (fun j hj i hi => by
      obtain ⟨p, D, hp, -, hshape, hs⟩ := F.exists_isotropic_earlier_cell hS hC color j
        hrt (M j) (tag j i) (ret j i) (hret j i) (hne j hj i hi)
      exact ⟨(F.roots j).n, p, D, hp, fun _ a _ => hshape a, by linarith only [hs]⟩)
  refine ⟨U, hU, hsame, ht, hK, hP, ?_⟩
  linarith only [hs]

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
