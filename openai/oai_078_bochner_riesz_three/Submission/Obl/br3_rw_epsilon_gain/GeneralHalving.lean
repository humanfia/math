-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralHalving.lean.
-- Original source attributions are retained below.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part35

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

/-- Affinely rescaling the point profile reduces halving selection to the
accepted dimension-one lemma while preserving the right-minima of `G-s·id`. -/
theorem halving_window (G : ℕ → ℝ) {s θ E : ℝ} {K M : ℕ}
    (hs : 0 ≤ s) (hsθ : s < θ) (hθ : θ ≤ 1)
    (hKs : (4 : ℝ) / (θ - s) + 3 ≤ 2 ^ K) (hM1 : 1 ≤ M)
    (hMs : 2 ≤ (θ - s) / 32 * M) (hEM : E ≤ 3 * (θ - s) / 32 * M)
    (hlip : ∀ i j : ℕ, i ≤ j → G j - G i ≤ 2 * ((j : ℝ) - i) + E)
    (htop : θ * ((2 ^ K * M : ℕ) : ℝ) - E ≤ G (2 ^ K * M))
    (hbot : G M ≤ 2 * M + E) :
    ∃ h a : ℕ, a ≤ 2 ^ K * M ∧ ((2 ^ K * M : ℕ) : ℝ) ≤ 2 ^ K * (a : ℝ) ∧
      (a : ℝ) ≤ 2 * h ∧ (h : ℝ) + (θ - s) / (8 * (2 + (θ - s))) * a ≤ a ∧
      ∀ i : ℕ, h ≤ i → i ≤ a → G h - s * h ≤ G i - s * i := by
  let g := θ - s
  have hg : 0 < g := sub_pos.mpr hsθ
  have hθ0 : 0 ≤ θ := hs.trans hsθ.le
  let s' := 1 - g / 2
  let G' : ℕ → ℝ := fun i => G i / 2 + (1 - θ / 2) * i
  have hs'0 : 0 ≤ s' := by dsimp [s', g]; linarith
  have hs'1 : s' < 1 := by dsimp [s']; linarith
  have hgap : 1 - s' = g / 2 := by dsimp [s']; ring
  have hK : (2 : ℝ) / (1 - s') + 3 ≤ 2 ^ K := by
    rw [hgap]
    convert hKs using 1 <;> dsimp [g] <;> field_simp <;> ring
  obtain ⟨h, a, han, hna, hah, hwindow, hmin⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High.halving_window
      G' hs'0 hs'1 hK hM1
      (by rw [hgap]; dsimp [g]; linarith)
      (E := E / 2) (by rw [hgap]; dsimp [g]; linarith)
      (by
        intro i j hij
        have hh := hlip i j hij
        have hc : (i : ℝ) ≤ j := by exact_mod_cast hij
        dsimp [G']
        nlinarith only [hh, mul_nonneg hθ0 (show 0 ≤ (j : ℝ) - i by linarith)])
      (by dsimp [G']; linarith only [htop])
      (by dsimp [G']; nlinarith only [hbot, mul_nonneg hθ0 (Nat.cast_nonneg (α := ℝ) M)])
  have hfrac : (1 - s') / (8 * (2 - s')) = g / (8 * (2 + g)) := by
    have hden : 2 - s' = (2 + g) / 2 := by dsimp [s']; ring
    rw [hgap, hden]
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    ring
  rw [hfrac] at hwindow
  refine ⟨h, a, han, hna, hah, hwindow, ?_⟩
  intro i hhi hia
  have hh := hmin i hhi hia
  dsimp [G', s', g] at hh
  linarith

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
