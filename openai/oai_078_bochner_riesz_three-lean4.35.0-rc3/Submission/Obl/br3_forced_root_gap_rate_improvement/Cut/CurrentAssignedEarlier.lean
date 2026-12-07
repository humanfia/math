import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.AssignedEarlier
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.EarlierMixtureRows
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentEarlier

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

namespace GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}

set_option backward.isDefEq.respectTransparency false in
/-- The fixed assigned earlier query has the literal current class marginal.
Its physical rows are not copied when auxiliary classes are merged. -/
theorem exists_current_assigned_earlier_law
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (W : F.CurrentWinnerData x R prep) (hS : S.InClass B) (hC : 0 < C)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {γ ξ : ℝ}
    (hr : 0 ≤ r) (hb : 0 ≤ bstar) {nm ng : ℕ} (hq : 0 < q)
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (G : ∀ j, (M j).AssignedGeometry)
    (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
    (ret : ∀ j : GeometricIndex S r bstar × Fin q, Finset (Fin (F.localSystem j.1).n))
    (hret : ∀ j, ret j ⊆ (M j.1).whole (tag j))
    (hne : ∀ j, 0 < W.currentProb j → (ret j).Nonempty) :
    ∃ (N : ℕ) (p : Fin (Fintype.card F.EarlierIndex) → Fin N → ℝ)
      (A : Fin N → Aperture),
      (F.earlierSystem color).EndpointLaw p A ∧
      (∀ O, (∑ a, p O a) = ∑ z, W.currentProb ((F.earlierRoot O).1, z) *
        (if (F.earlierRoot O).2 ∈ ret ((F.earlierRoot O).1, z) then
          1 / ((ret ((F.earlierRoot O).1, z)).card : ℝ) else 0)) ∧
      (∀ O a, 0 < p O a → ∃ (j : GeometricIndex S r bstar)
        (i : Fin (F.roots j).n) (z : Fin q),
        F.earlierRoot O = ⟨j, i⟩ ∧ 0 < W.currentProb (j, z) ∧ i ∈ ret (j, z) ∧
        (A a).U = ((G j).aperture ((G j).assignment i)).U ∧
        (A a).b = bstar + ((G j).aperture ((G j).assignment i)).b ∧
        (A a).a = bstar + ((G j).aperture ((G j).assignment i)).a) ∧
      entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) +
        (∑ j, W.currentProb j * W.retainedEarlierValue M tag ret j) ≤
          (F.earlierSystem color).scoreNat γ p A + 2 * ξ * S.ℓ + 3 * Real.log C +
            (1 / 2 : ℝ) * Real.log 4 + (3 / 2 : ℝ) * Real.log q := by
  letI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let geo := fun ω => geometricTag S r bstar (x.site ω)
  let aux := fun j ω => W.win j (geometricSite S r bstar j (x.site ω))
  obtain ⟨J⟩ := exists_current_joint_marginals x.probability geo aux x.nonneg x.total
  let cost : ℝ := 2 * ξ * S.ℓ + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 +
    (3 / 2 : ℝ) * Real.log q
  let V (j : GeometricIndex S r bstar) : ℝ :=
    (∑ z, Real.negMulLog (J.α j z)) +
      ∑ z, J.α j z * W.retainedEarlierValue M tag ret (j, z)
  have hchoose (j : GeometricIndex S r bstar) :
      ∃ (N : ℕ) (p : Fin (F.roots j).n → Fin N → ℝ) (A : Fin N → Aperture),
        (∀ i a, 0 ≤ p i a) ∧ (J.μ j ≠ 0 →
          (F.earlierCellSystem color j).EndpointLaw p A ∧
          (∀ i, (∑ a, p i a) = ∑ z, J.α j z *
            (if i ∈ ret (j, z) then 1 / ((ret (j, z)).card : ℝ) else 0)) ∧
          (∀ i a, 0 < p i a → (∃ z, J.α j z ≠ 0 ∧ i ∈ ret (j, z)) ∧
            (A a).U = ((G j).aperture ((G j).assignment i)).U ∧
            (A a).b = bstar + ((G j).aperture ((G j).assignment i)).b ∧
            (A a).a = bstar + ((G j).aperture ((G j).assignment i)).a) ∧
          V j ≤ (F.earlierCellSystem color j).scoreNat γ p A + cost) := by
    by_cases hj : J.μ j = 0
    · exact ⟨0, fun _ a => Fin.elim0 a, fun a => Fin.elim0 a,
        fun _ a => Fin.elim0 a, fun hn => (hn hj).elim⟩
    · obtain ⟨N, p, A, hp, hrow, hmeta, hscore⟩ := F.exists_assigned_mixture_cell
        hS hC color j hr hb (M j) (G j) (J.α j) (J.α_nonneg j) (J.α_total j)
        (fun z => tag (j, z)) (fun z => ret (j, z)) (fun z => hret (j, z))
        (fun z hz => hne (j, z) (J.positive_joint hj hz))
      refine ⟨N, p, A, hp.1, fun _ => ⟨hp, ?_, hmeta, ?_⟩⟩
      · intro i
        exact hrow i
      · dsimp only [V, retainedEarlierValue, cost]
        simpa only [Fintype.card_fin, add_assoc] using hscore
  choose n p A hnonneg hpack using hchoose
  obtain ⟨N, p', A', hp', hrow, hmeta, hscore⟩ :=
    F.exists_earlier_geometric_mixture_full_rows color γ n J.μ p A J.μ_nonneg J.μ_total
      hnonneg (fun j hj => (hpack j hj).1)
  refine ⟨N, p', A', hp', ?_, ?_, ?_⟩
  · intro O
    rw [hrow]
    let j := (F.earlierRoot O).1
    by_cases hj : J.μ j = 0
    · have hjoint (z : Fin q) : W.currentProb (j, z) = 0 := by
        change fiberMass x.probability (fun ω => (geo ω, aux (geo ω) ω)) (j, z) = 0
        rw [J.joint, hj, zero_mul]
      change J.μ j * _ = ∑ z, W.currentProb (j, z) * _
      simp only [hj, zero_mul, hjoint, Finset.sum_const_zero]
    · rw [(hpack j hj).2.1]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      change J.μ j * (J.α j z * _) = W.currentProb (j, z) * _
      have hπ : W.currentProb (j, z) = J.μ j * J.α j z := J.joint j z
      rw [hπ, mul_assoc]
  · intro O a ha
    obtain ⟨j, i, b, hO, hj, hb', hA⟩ := hmeta O a ha
    obtain ⟨⟨z, hz, hi⟩, hU, hbd, had⟩ := (hpack j hj).2.2.1 i b hb'
    refine ⟨j, i, z, hO, J.positive_joint hj hz, hi, ?_, ?_, ?_⟩
    · exact hA ▸ hU
    · exact hA ▸ hbd
    · exact hA ▸ had
  · have hmean : (∑ j, J.μ j * V j) ≤
        (∑ j, J.μ j * (F.earlierCellSystem color j).scoreNat γ (p j) (A j)) + cost := by
      have hpoint (j : GeometricIndex S r bstar) : J.μ j * V j ≤
          J.μ j * (F.earlierCellSystem color j).scoreNat γ (p j) (A j) + J.μ j * cost := by
        by_cases hj : J.μ j = 0
        · simp only [hj, zero_mul, add_zero, le_refl]
        · have ht := mul_le_mul_of_nonneg_left (hpack j hj).2.2.2 (J.μ_nonneg j)
          linarith only [ht]
      have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hpoint j
      rwa [Finset.sum_add_distrib, ← Finset.sum_mul, J.μ_total, one_mul] at hs
    have he := J.entropy x.nonneg x.total
    have hexp := J.expectation (W.retainedEarlierValue M tag ret)
    have hid : (∑ j, J.μ j * V j) =
        (∑ j, J.μ j * (∑ z, Real.negMulLog (J.α j z))) +
          (∑ j, W.currentProb j * W.retainedEarlierValue M tag ret j) := by
      dsimp only [V]
      simp only [mul_add, Finset.sum_add_distrib]
      rw [hexp]
    rw [hid] at hmean
    dsimp only [cost] at hmean
    linarith only [hmean, he, hscore]

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
