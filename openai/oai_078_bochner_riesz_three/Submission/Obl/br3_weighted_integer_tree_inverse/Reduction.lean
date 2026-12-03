import Submission.Obl.br3_weighted_integer_tree_inverse.ScaleLayers

namespace Submission.Obl.br3_weighted_integer_tree_inverse

open Finset

/-- The tree part of the required certificate, without its mass condition. -/
def TreeCertificate (σ : ℝ) (m l : ℕ) (X T : Finset ℤ) : Prop :=
  ∃ s : ℤ, ∃ J : Finset ℕ, J ⊆ range l ∧
    (2 : ℝ) ^ ((1 - σ) * m * J.card) ≤ X.card ∧
    ∀ j ∈ range l, j ∉ J → ∀ z : ℤ,
      (((T.filter (fun y => (y + s) / (2 : ℤ) ^ (m * (l - j)) = z)).image
        (fun y => (y + s) / (2 : ℤ) ^ (m * (l - (j + 1))))).card : ℝ) ≤
          (2 : ℝ) ^ (σ * m)

/-- The unweighted spatial multiscale inverse theorem needed by the reduction.
This is a hypothesis of the reduction, not an assertion that it is proved. -/
def UnweightedInverse : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < 1 → ∀ m₀ : ℕ,
    ∃ m : ℕ, 0 < m ∧ m₀ ≤ m ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ l₀ : ℕ,
      ∀ l : ℕ, l₀ ≤ l → ∀ X B : Finset ℤ,
        X.Nonempty → B.Nonempty →
        (∀ x ∈ X, |(x : ℝ)| ≤ (2 : ℝ) ^ (m * l)) →
        (∀ z ∈ B, |(z : ℝ)| ≤ (2 : ℝ) ^ (m * l)) →
        (2 : ℝ) ^ (-ε * (m * l)) * X.card * (B.card : ℝ) ^ 2 ≤ (X.addEnergy B : ℝ) →
        ∃ T : Finset ℤ, T ⊆ B ∧
          (2 : ℝ) ^ (-σ * (m * l)) * B.card ≤ (T.card : ℝ) ∧
          TreeCertificate σ m l X T

theorem TreeCertificate.mono {τ σ : ℝ} {m l : ℕ} {X T : Finset ℤ}
    (h : TreeCertificate τ m l X T) (hτσ : τ ≤ σ) : TreeCertificate σ m l X T := by
  obtain ⟨s, J, hJ, hcard, hbranch⟩ := h
  refine ⟨s, J, hJ, ?_, ?_⟩
  · apply le_trans _ hcard
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    gcongr
  · intro j hj hjJ z
    apply (hbranch j hj hjJ z).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    gcongr

theorem pow_scale_rpow (m l : ℕ) (t : ℝ) :
    ((2 : ℝ) ^ (m * l)) ^ t = (2 : ℝ) ^ (t * (m * l)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  congr 1
  ring

/-- Weighted inversion follows from unweighted inversion, without changing the
order in which the block length and the energy tolerance are chosen. -/
theorem weighted_inverse_of_unweighted (hinverse : UnweightedInverse) :
    ∀ σ : ℝ, 0 < σ → σ < 1 → ∀ m₀ : ℕ, ∃ m : ℕ, 0 < m ∧ m₀ ≤ m ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l →
      ∀ X S : Finset ℤ, X.Nonempty →
      (∀ x ∈ X, |(x : ℝ)| ≤ (2 : ℝ)^(m*l)) →
      (∀ z ∈ S, |(z : ℝ)| ≤ (2 : ℝ)^(m*l)) →
      ∀ ν : ℤ → ℝ, (∀ z : ℤ, 0 ≤ ν z) → (∑ z ∈ S, ν z) = 1 →
      (2 : ℝ)^(-ε*(m*l)) * X.card ≤ weightedEnergy X S ν →
      ∃ T : Finset ℤ, T ⊆ S ∧ (2 : ℝ)^(-σ*(m*l)) ≤ ∑ z ∈ T, ν z ∧
        TreeCertificate σ m l X T := by
  intro σ hσ hσ1 m₀
  obtain ⟨m, hm, hmm, εu, hεu, lu, hlu⟩ :=
    hinverse (σ / 2) (by positivity) (by linarith) m₀
  let κ := min (εu / 4) (σ / 8)
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκu : 2 * κ ≤ εu := by
    have := min_le_left (εu / 4) (σ / 8)
    change κ ≤ εu / 4 at this
    linarith
  have hκσ : κ ≤ σ / 8 := min_le_right _ _
  have hκ1 : κ ≤ 1 := by linarith
  obtain ⟨D, hD2, hD⟩ := exists_weight_layer_at_scale κ hκ hκ1
  obtain ⟨ld, hld⟩ := exists_nat_gt D
  refine ⟨m, hm, hmm, κ / 2, by positivity, max lu ld, ?_⟩
  intro l hl X S hX hXbox hSbox ν hν hmass henergy
  let lam : ℝ := (2 : ℝ) ^ (m * l)
  have hlamD : D ≤ lam := by
    have hlreal : (ld : ℝ) ≤ l := by exact_mod_cast ((le_max_right lu ld).trans hl)
    have hlml : l ≤ m * l := Nat.le_mul_of_pos_left l hm
    have hn : m * l ≤ 2 ^ (m * l) := Nat.lt_two_pow_self.le
    have hh : (l : ℝ) ≤ lam := by
      change (l : ℝ) ≤ (2 : ℝ) ^ (m * l)
      exact_mod_cast hlml.trans hn
    linarith
  have hlam2 : 2 ≤ lam := hD2.trans hlamD
  have hlam1 : 1 ≤ lam := by linarith
  have hlam0 : 0 < lam := by linarith
  have henergy' : lam ^ (-κ / 2) * X.card ≤ weightedEnergy X S ν := by
    simpa only [lam, pow_scale_rpow, neg_div] using henergy
  obtain ⟨B, hBS, hB, hmassB, hEB, hfour, a, ha, hflat⟩ :=
    hD lam hlamD X S hX hSbox ν (fun z _ => hν z) hmass henergy'
  have hEu : (2 : ℝ) ^ (-εu * (m * l)) * X.card * (B.card : ℝ) ^ 2 ≤
      (X.addEnergy B : ℝ) := by
    have hh : lam ^ (-εu) ≤ lam ^ (-2 * κ) :=
      Real.rpow_le_rpow_of_exponent_le hlam1 (by linarith)
    rw [← pow_scale_rpow]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)) (sq_nonneg _)).trans hEB
  obtain ⟨T, hTB, hTcard, hTtree⟩ := hlu l ((le_max_left lu ld).trans hl)
    X B hX hB hXbox (fun z hz => hSbox z (hBS hz)) hEu
  have hTcard' : lam ^ (-(σ / 2)) * B.card ≤ (T.card : ℝ) := by
    simpa only [lam, pow_scale_rpow] using hTcard
  have hTmass := mass_of_flat_subset B T ν hTB a (lam ^ (-κ))
    (lam ^ (-(σ / 2))) ha.le (by positivity) hflat hmassB hTcard'
  have hgain : 2 ≤ lam ^ (σ / 2 - κ) := by
    calc
      (2 : ℝ) ≤ 4 := by norm_num
      _ ≤ lam ^ κ := hfour
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlam1 (by linarith)
  have heq : lam ^ (-σ) * lam ^ (σ / 2 - κ) =
      lam ^ (-(σ / 2)) * lam ^ (-κ) := by
    rw [← Real.rpow_add hlam0, ← Real.rpow_add hlam0]
    congr 1
    ring
  have hmassloss : lam ^ (-σ) ≤ lam ^ (-(σ / 2)) * lam ^ (-κ) / 2 := by
    have hh := mul_le_mul_of_nonneg_left hgain (by positivity : 0 ≤ lam ^ (-σ))
    rw [heq] at hh
    linarith
  refine ⟨T, hTB.trans hBS, ?_, hTtree.mono (by linarith)⟩
  rw [← pow_scale_rpow]
  exact hmassloss.trans hTmass

end Submission.Obl.br3_weighted_integer_tree_inverse
