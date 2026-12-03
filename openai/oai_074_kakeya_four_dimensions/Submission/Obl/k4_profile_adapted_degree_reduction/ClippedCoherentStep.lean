import Submission.Obl.k4_profile_adapted_degree_reduction.CoherentAtlasStep
import Submission.Obl.k4_profile_adapted_degree_reduction.CoherentStepNumerics

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialAtlasUpgrade

noncomputable section

/-- A real coherent source advances to the EXACT clipped next beta.
This is the actual accepted atlas upgrade, with every stage format and
slack inflation explicit; the increment may be arbitrarily small. -/
theorem AtlasData.Valid.clipped_coherent_step
    {Nk L : ℝ} {W C m Mf Df q : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E H : Fin W → Set Ev} {B : Fin W → ℝ} {s r nw : ℕ → ℝ} {T : ℕ → ℕ}
    {gain κ α e g increment : ℝ} {lev j : Fin C → ℕ} {γ : Fin C → Fin W}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev} {d : AtlasData W C}
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ} {par : Fin C → Fin C}
    {c u : Fin C → P2} {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 2 ≤ Nk) (hL : 0 < L) (hB : ∀ w, 0 ≤ B w)
    (hα : 0 ≤ α) (hα1 : 8*α ≤ 1) (hκ : κ ≤ Nk^α) (hκ4 : 4 ≤ Nk^(8*α))
    (hinc : 0 ≤ increment) (hincg : increment*L ≤ g)
    (hmargin : 6 ≤ Nk^(g-9*α)) (hHm : ∀ w, MeasurableSet (H w))
    (hsource : d.CoherentSource Nk (32*α) κ ((1+2*Nk^α)/(Nk^(2*g))) T j γ H ω ν) :
    ∃ d' : AtlasData W C, d'.i = d.i ∧ d'.β = min gain (d.β+increment) ∧
      d'.Valid Nk L W ω ν E B m s r T nw gain κ
        (CoherentStripAtlas.outputExponent Mf (⌈gain*L⌉₊+2)) (max Df 1) q (32*α) e C lev γ j R A F H ∧
      ∃ old : Fin d'.C₂ → Fin d.C₂,
        (∀ a, d'.Χ a = d.Χ (old a)) ∧ (∀ a, d'.P₂ a = d.P₂ (old a)) ∧
        (∀ a, d'.A₂ a ⊆ d.A₂ (old a)) ∧ (∀ a, d'.F₂ a ⊆ d.F₂ (old a)) := by
  have hβ : d.β ≤ min gain (d.β+increment) :=
    le_min hd.2.2.2.2.1 (by linarith)
  have hstep : (min gain (d.β+increment)-d.β)*L ≤ g := by
    have hh : min gain (d.β+increment)-d.β ≤ increment := by
      have hm := min_le_right gain (d.β+increment)
      linarith
    exact (mul_le_mul_of_nonneg_right hh hL.le).trans hincg
  exact hd.small_step_upgrade hpath hN hL hB hα hα1 hκ hκ4 hβ (min_le_left _ _) hHm hsource
    (by simpa only [neg_mul] using coherent_strip_radius_budget (by linarith : 1 ≤ Nk) hα hstep hmargin)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
