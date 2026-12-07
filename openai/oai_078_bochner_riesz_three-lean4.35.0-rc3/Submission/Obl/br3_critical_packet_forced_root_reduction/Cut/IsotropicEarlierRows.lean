import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.EarlierMixtureRows
import Submission.Obl.br3_critical_packet_forced_root_reduction.FiniteCut.MergedMixture

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cut

open scoped BigOperators

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

/-- Merge uniform retained-class isotropic queries on one original
physical cell, keeping their precise row mixture for outgoing credit. -/
theorem exists_isotropic_refined_cell_rows
    {I : Type*} [Fintype I] [Nonempty I]
    (hS : S.InClass B) (hC : 0 < C)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) (j : GeometricIndex S r bstar)
    {γ ξ : ℝ} {nm ng : ℕ} (hrt : r ≤ S.HP)
    (M : FiniteCut.GreedyCoefficientClasses (F.roots j).V (F.roots j).X
      (F.roots j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (α : I → ℝ) (tag : I → Fin nm × Fin ng)
    (ret : I → Finset (Fin (F.roots j).n))
    (hα : ∀ i, 0 ≤ α i) (hαsum : (∑ i, α i) = 1)
    (hret : ∀ i, ret i ⊆ M.whole (tag i))
    (hne : ∀ i, α i ≠ 0 → (ret i).Nonempty) :
    ∃ (N : ℕ) (p : Fin (F.roots j).n → Fin N → ℝ) (D : Fin N → Aperture),
      (F.earlierCellSystem color j).EndpointLaw p D ∧
      (∀ O, (∑ a, p O a) =
        ∑ i, α i * (if O ∈ ret i then 1 / ((ret i).card : ℝ) else 0)) ∧
      (∀ O a, 0 < p O a →
        (D a).b = (S.HP - r) / 2 ∧ (D a).a = (S.HP - r) / 2) ∧
      (∑ i, Real.negMulLog (α i)) +
        (∑ i, α i * (Real.log (ret i).card +
          (3 / 2 : ℝ) * Real.log (M.mass (tag i).1) + ((S.HP - r) / 2) * S.ℓ)) ≤
          (F.earlierCellSystem color j).scoreNat γ p D +
            (3 / 2 : ℝ) * ξ * S.ℓ + 3 * Real.log C +
            (3 / 2 : ℝ) * Real.log (Fintype.card I) := by
  classical
  have hchoose (i : I) :
      ∃ (p : Fin (F.roots j).n → Fin (F.roots j).n → ℝ)
        (D : Fin (F.roots j).n → Aperture),
        (∀ O a, 0 ≤ p O a) ∧ (α i ≠ 0 →
          (F.earlierCellSystem color j).EndpointLaw p D ∧
          (∀ O, (∑ a, p O a) = if O ∈ ret i then 1 / ((ret i).card : ℝ) else 0) ∧
          (∀ a, (D a).b = (S.HP - r) / 2 ∧ (D a).a = (S.HP - r) / 2) ∧
          Real.log (ret i).card + (3 / 2 : ℝ) *
              (Real.log (M.mass (tag i).1) - ξ * S.ℓ - 2 * Real.log C) +
            ((S.HP - r) / 2) * S.ℓ ≤ (F.earlierCellSystem color j).scoreNat γ p D) := by
    by_cases hi : α i = 0
    · exact ⟨fun _ _ => 0, fun a => isotropicAperture (F.earlierCellSystem color j) 0 a,
        fun _ _ => le_rfl, fun hn => (hn hi).elim⟩
    · obtain ⟨p, D, hp, hrow, hshape, hs⟩ := F.exists_isotropic_earlier_cell
        hS hC color j hrt M (tag i) (ret i) (hret i) (hne i hi)
      exact ⟨p, D, hp.1, fun _ => ⟨hp, hrow, hshape, hs⟩⟩
  choose p ap hp hpack using hchoose
  obtain ⟨N, q, D, hq, hrow, hprov, hscore⟩ :=
    FiniteCut.PacketSystem.exists_merged_class_mixture (F.earlierCellSystem color j)
      (fun _ : I => (F.roots j).n) α p ap γ hα hαsum hp
      (fun i hi => (hpack i hi).1)
      (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS).le
  refine ⟨N, q, D, hq, ?_, ?_, ?_⟩
  · intro O
    rw [hrow]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : α i = 0
    · simp only [hi, zero_mul]
    · rw [(hpack i hi).2.1]
  · intro O a ha
    obtain ⟨i, b, hi, -, hD⟩ := hprov O a ha
    rw [hD]
    exact (hpack i hi).2.2.1 b
  · have havg : (∑ i, α i * (Real.log (ret i).card +
        (3 / 2 : ℝ) * Real.log (M.mass (tag i).1) + ((S.HP - r) / 2) * S.ℓ)) ≤
        (∑ i, α i * (F.earlierCellSystem color j).scoreNat γ (p i) (ap i)) +
          (3 / 2 : ℝ) * ξ * S.ℓ + 3 * Real.log C := by
      have hpoint (i : I) : α i * (Real.log (ret i).card +
          (3 / 2 : ℝ) * Real.log (M.mass (tag i).1) + ((S.HP - r) / 2) * S.ℓ) ≤
          α i * ((F.earlierCellSystem color j).scoreNat γ (p i) (ap i) +
            (3 / 2 : ℝ) * ξ * S.ℓ + 3 * Real.log C) := by
        by_cases hi : α i = 0
        · simp only [hi, zero_mul, le_refl]
        · apply mul_le_mul_of_nonneg_left _ (hα i)
          linarith only [(hpack i hi).2.2.2]
      have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hαsum, one_mul] at hh
      simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hαsum, one_mul] using hh
    linarith only [hscore, havg]

/-- The returned isotropic law lives on the single joined original-input
observation family. Its rows are the exact mixture of uniform retained
classes, including the full current geometric and auxiliary marginals. -/
theorem exists_isotropic_class_earlier_rows
    {I : Type*} [Fintype I] [Nonempty I]
    (hS : S.InClass B) (hC : 0 < C)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {γ ξ : ℝ} {nm ng : ℕ}
    (hrt : r ≤ S.HP)
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.roots j).V (F.roots j).X
        (F.roots j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (μ : GeometricIndex S r bstar → ℝ) (α : GeometricIndex S r bstar → I → ℝ)
    (tag : GeometricIndex S r bstar → I → Fin nm × Fin ng)
    (ret : ∀ j : GeometricIndex S r bstar, I → Finset (Fin (F.roots j).n))
    (hμ : ∀ j, 0 ≤ μ j) (hμsum : (∑ j, μ j) = 1)
    (hα : ∀ j i, 0 ≤ α j i) (hαsum : ∀ j, μ j ≠ 0 → (∑ i, α j i) = 1)
    (hret : ∀ j i, ret j i ⊆ (M j).whole (tag j i))
    (hne : ∀ j, μ j ≠ 0 → ∀ i, α j i ≠ 0 → (ret j i).Nonempty) :
    ∃ (N : ℕ) (q : Fin (Fintype.card F.EarlierIndex) → Fin N → ℝ)
      (D : Fin N → Aperture),
      (F.earlierSystem color).EndpointLaw q D ∧
      (∀ O, (∑ a, q O a) = μ (F.earlierRoot O).1 *
        ∑ i, α (F.earlierRoot O).1 i *
          (if (F.earlierRoot O).2 ∈ ret (F.earlierRoot O).1 i then
            1 / ((ret (F.earlierRoot O).1 i).card : ℝ) else 0)) ∧
      (∀ O a, 0 < q O a → (D a).b = (S.HP - r) / 2 ∧ (D a).a = (S.HP - r) / 2) ∧
      (∑ j, Real.negMulLog (μ j)) +
        (∑ j, μ j * ((∑ i, Real.negMulLog (α j i)) +
          ∑ i, α j i * (Real.log (ret j i).card +
            (3 / 2 : ℝ) * Real.log ((M j).mass (tag j i).1) + ((S.HP - r) / 2) * S.ℓ))) ≤
          (F.earlierSystem color).scoreNat γ q D + (3 / 2 : ℝ) * ξ * S.ℓ + 3 * Real.log C +
            (3 / 2 : ℝ) * Real.log (Fintype.card I) := by
  classical
  let L := fun j => (∑ i, Real.negMulLog (α j i)) +
    ∑ i, α j i * (Real.log (ret j i).card +
      (3 / 2 : ℝ) * Real.log ((M j).mass (tag j i).1) + ((S.HP - r) / 2) * S.ℓ)
  let err := (3 / 2 : ℝ) * ξ * S.ℓ + 3 * Real.log C +
    (3 / 2 : ℝ) * Real.log (Fintype.card I)
  have hchoose (j : GeometricIndex S r bstar) :
      ∃ (N : ℕ) (p : Fin (F.roots j).n → Fin N → ℝ) (D : Fin N → Aperture),
        (∀ O a, 0 ≤ p O a) ∧ (μ j ≠ 0 →
          (F.earlierCellSystem color j).EndpointLaw p D ∧
          (∀ O, (∑ a, p O a) = ∑ i, α j i *
            (if O ∈ ret j i then 1 / ((ret j i).card : ℝ) else 0)) ∧
          (∀ O a, 0 < p O a → (D a).b = (S.HP - r) / 2 ∧ (D a).a = (S.HP - r) / 2) ∧
          L j ≤ (F.earlierCellSystem color j).scoreNat γ p D + err) := by
    by_cases hj : μ j = 0
    · exact ⟨0, fun _ a => Fin.elim0 a, fun a => Fin.elim0 a,
        fun _ a => Fin.elim0 a, fun hn => (hn hj).elim⟩
    · obtain ⟨N, p, D, hp, hrow, hshape, hs⟩ := F.exists_isotropic_refined_cell_rows
        hS hC color j hrt (M j) (α j) (tag j) (ret j) (hα j) (hαsum j hj)
        (hret j) (hne j hj)
      exact ⟨N, p, D, hp.1, fun _ => ⟨hp, hrow, hshape, by
        simpa only [L, err, add_assoc] using hs⟩⟩
  choose k p ap hp hpack using hchoose
  obtain ⟨N, q, D, hq, hrow, hprov, hscore⟩ := F.exists_earlier_geometric_mixture_rows
    color γ k μ p ap hμ hμsum hp (fun j hj => (hpack j hj).1)
  refine ⟨N, q, D, hq, ?_, ?_, ?_⟩
  · intro O
    rw [hrow]
    by_cases hj : μ (F.earlierRoot O).1 = 0
    · simp only [hj, zero_mul]
    · rw [(hpack (F.earlierRoot O).1 hj).2.1]
  · intro O a ha
    obtain ⟨j, i, b, hj, hab, hD⟩ := hprov O a ha
    rw [hD]
    exact (hpack j hj).2.2.1 i b hab
  · have hm : (∑ j, μ j * L j) ≤
        (∑ j, μ j * (F.earlierCellSystem color j).scoreNat γ (p j) (ap j)) + err := by
      calc
        _ ≤ ∑ j, μ j * ((F.earlierCellSystem color j).scoreNat γ (p j) (ap j) + err) := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hj : μ j = 0
          · simp only [hj, zero_mul, le_refl]
          · exact mul_le_mul_of_nonneg_left (hpack j hj).2.2.2 (hμ j)
        _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμsum, one_mul]
    change (∑ j, Real.negMulLog (μ j)) + (∑ j, μ j * L j) ≤ _
    dsimp only [err] at hm
    linarith only [hscore, hm]

end GeometricCutFamily

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
