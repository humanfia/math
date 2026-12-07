-- Adapted from this LOT tree, o265 (k4_staged_weak_breadth_discovery), branch x1031,
-- commit 2bb8b824, file Submission/Obl/k4_staged_weak_breadth_discovery/Broad/ParentDirect.lean;
-- namespace renamed to this obligation. Attributions in the file are kept.
import Submission.Obl.k4_physical_parent_potential_candidates.Broad.DirectPackaging

/-!
# Direct candidates from a physical parent signal

When the potential of a parent signal is already quadratic, its group test is a direct
candidate. The hidden derivative and curvature bounds are those of the physical parent;
the old chart test need not coincide with it.
-/

namespace Submission.Obl.k4_physical_parent_potential_candidates.Broad

open MvPolynomial MeasureTheory Set

noncomputable section

/-- A quadratic physical potential gives the frozen direct exit on the original law.
The input set `G` is counted against the original assigned prior and old clock. -/
theorem direct_of_parent_group {Nk L : ℝ} {W : ℕ} {ν : Fin W → Measure Ln}
    {B : Fin W → ℝ} {Mc : ℕ} {d₁ ρ gain ε K : ℝ} {r : ℕ → ℝ} {T : ℕ → ℕ}
    {Cn : ℕ} {lev : Fin Cn → ℕ} {γ : Fin Cn → Fin W} {j : Fin Cn → ℕ}
    {A : Fin Cn → Set Ln} {H : Fin W → Set Ev}
    (b : Fin Cn) (hN : 1 ≤ Nk) (hB : 0 < B (γ b)) (hK : 0 < K)
    (hKpow : K ≤ Nk ^ (ρ * gain * L + ε))
    (ag : ℝ) (hag : gain ≤ ag) (hag8 : ag ≤ 1 / 8)
    (hroom : r (lev b) + 2 * ag * L ≤ L)
    (hδ : δ Nk (r (lev b) + ag * L) ≤ 1)
    (P0 : Po) (Pot : MvPolynomial (Fin 3) ℝ) (c₀ : ℝ)
    (hP0 : P0.totalDegree ≤ 2) (hPot : Pot.totalDegree ≤ 2)
    (hcoeff : ∀ e, |(groupTest P0 Pot c₀).coeff e| ≤ Nk ^ Mc)
    (A' : Set Ln) (hA'm : MeasurableSet A') (hA' : A' ⊆ A b)
    (hval : ∀ l ∈ A', ∀ t ∈ Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b))
        (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b)),
      |eval (xp l t) (groupTest P0 Pot c₀)| ≤
        Nk ^ (ρ * gain * L + ε) * δ Nk (r (lev b) + ag * L))
    (hder : ∀ l ∈ A', ∀ t ∈ Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b))
        (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b)),
      |eval (xp l t) (pderiv 3 P0)| ≤ K * B (γ b) ∧
        |eval (xp l t) (pderiv 3 (pderiv 3 P0))| ≤ K * B (γ b) ^ 2)
    (G : Set Ev)
    (hG : ∀ p ∈ G, p ∈ H (γ b) ∧ p.1 ∈ A' ∧
      p.2 ∈ Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b))
        (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b)) ∧
      B (γ b) / K ≤ |eval (xp p.1 p.2) (pderiv 3 P0)|)
    (hmass : ENNReal.ofReal (Nk ^ (-((d₁ * ag + ρ * gain) * L) - ε) /
        (2 : ℝ) ^ T (lev b)) * ν (γ b) (A b) ≤ ((ν (γ b)).prod volume) G) :
    direct Nk L W ν B Mc d₁ ρ gain ε r T Cn lev γ j A H := by
  have hpow : 0 < Nk ^ (ρ * gain * L + ε) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hN) _
  have hδpos : 0 < δ Nk (r (lev b) + ag * L) := δ_pos _ _
  refine ⟨b, ag, hag, hag8, hroom, groupTest P0 Pot c₀, A',
    totalDegree_groupTest_le c₀ hP0 hPot, hcoeff, hA'm, hA', ?_, ?_⟩
  · intro l hl t ht
    obtain ⟨hd, hdd⟩ := hder l hl t ht
    refine ⟨hval l hl t ht, ?_, ?_⟩
    · rw [pderiv_three_groupTest]
      exact hd.trans (mul_le_mul_of_nonneg_right hKpow hB.le)
    · rw [pderiv_three_groupTest]
      calc
        |eval (xp l t) (pderiv 3 (pderiv 3 P0))|
            ≤ Nk ^ (ρ * gain * L + ε) * B (γ b) ^ 2 :=
          hdd.trans (mul_le_mul_of_nonneg_right hKpow (sq_nonneg _))
        _ ≤ Nk ^ (ρ * gain * L + ε) * B (γ b) ^ 2 /
            δ Nk (r (lev b) + ag * L) := by
          rw [le_div_iff₀ hδpos]
          exact mul_le_of_le_one_right (by positivity) hδ
  · apply hmass.trans
    apply measure_mono
    intro p hp
    obtain ⟨hpH, hpA, hpt, hpder⟩ := hG p hp
    refine ⟨hpH, hpA, hpt, ?_⟩
    rw [pderiv_three_groupTest]
    exact (div_le_div_of_nonneg_left hB.le hK hKpow).trans hpder

end

end Submission.Obl.k4_physical_parent_potential_candidates.Broad
