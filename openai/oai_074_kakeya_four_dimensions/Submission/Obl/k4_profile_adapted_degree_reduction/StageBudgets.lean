import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasReplacement

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory

noncomputable section

/-- Enlarge predetermined stage formats/slack without changing the
specified original atlas witness, its beta, parents or source sets. -/
theorem AtlasData.Valid.mono_stage_budgets
    {Nk L : ℝ} {W C m q Mf Df Mf' Df' : ℕ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Ln} {E H : Fin W → Set Ev} {B : Fin W → ℝ}
    {s r nw : ℕ → ℝ} {T : ℕ → ℕ} {gain κ α α' e : ℝ}
    {lev j : Fin C → ℕ} {γ : Fin C → Fin W} {R : Fin C → Po}
    {A : Fin C → Set Ln} {F : Fin C → Set Ev} {d : AtlasData W C}
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hκ : 0 ≤ κ) (hB : ∀ w, 0 ≤ B w)
    (hM : Mf ≤ Mf') (hD : Df ≤ Df') (hα : α ≤ α') :
    d.Valid Nk L W ω ν E B m s r T nw gain κ Mf' Df' q α' e C lev γ j R A F H := by
  have hcharts := hd.2.2.2.2.2.2.2.2.1
  apply hd.map_models hN hκ hB hM hD hα d.P₂
  · intro b
    exact (hcharts b).2.2.2.2.2.2.1
  · intro b a
    exact ((hcharts b).2.2.2.2.2.2.2.1 a).trans (pow_le_pow_right₀ hN hM)
  · intro b l hl t ht
    exact ((hcharts b).2.2.2.2.2.2.2.2 l hl t ht).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN hα)
        (by dsimp only [δ]; positivity))

/-- A smaller common path sigma can be used at every stage. All original
charts, maps, packet lists and reference priors remain the specified ones. -/
theorem original_path_mono_sigma
    {Nk L : ℝ} {W C m Mp Dp : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {f : ℝ → ℝ} {κ₁ δ₀ σ σ' κ : ℝ}
    {s r nw : ℕ → ℝ} {T : ℕ → ℕ} {lev j : Fin C → ℕ} {par : Fin C → Fin C}
    {γ : Fin C → Fin W} {c u : Fin C → P2} {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (hN : 1 ≤ Nk) (hσ : σ ≤ σ') :
    Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ' r T nw κ C lev par γ j c u Q R A F lst :=
  ⟨hpath.1,hpath.2.1.trans (Real.rpow_le_rpow_of_exponent_le hN hσ),hpath.2.2⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
