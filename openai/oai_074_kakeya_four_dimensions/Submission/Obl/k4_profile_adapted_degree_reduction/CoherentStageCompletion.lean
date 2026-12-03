import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasFitMono
import Submission.Obl.k4_quadratic_finite_greedy_cover.Monotonicity
import Submission.Obl.k4_profile_adapted_degree_reduction.CoherentQuadraticStop

/-! Actual large-tail coherent sources at finitely many preassigned stages
give the exact original width exit or a literal quadratic atlas. The
source producer stays explicit, for use by the original coarse step and
its full original-packet return. -/

noncomputable section

namespace Submission.Obl.k4_profile_adapted_degree_reduction.CoherentStageCompletion

open Set MeasureTheory
open CoherentIteration CoherentQuadraticStop

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
    {par : Fin C → Fin C} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}

/-- The original middle clock has a fixed exponent bound independent of
all later atlas stages and losses. -/
theorem middle_clock_bound
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hN : 1 ≤ Nk) (hL : 0 ≤ L) (hκ₁ : 0 ≤ κ₁) (hκ₁1 : κ₁ ≤ 1) (hδ : δ₀ ≤ 1)
    (i : ℕ) (hi : i < m) (hsi : 1/4 ≤ s i) (hsi' : s i ≤ 1/2) :
    (2 : ℝ)^T i ≤ Nk^⌈2*L⌉₊ := by
  obtain ⟨_,_,_,hTup,_⟩ := hpath.2.2.2.2.1 i hi
  apply hTup.trans
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hN
  have hcoeff : κ₁*s i+δ₀ ≤ 2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right hcoeff hL).trans (Nat.le_ceil _)

/-- Small tails can stop at every stage; actual large-tail sources drive
all other stages. The quadratic and width formats are fixed using only
the finite number of possible refinements. -/
theorem width_or_quadratic {Done : Prop} {increment τ α2 : ℝ}
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (steps : ℕ) (slack : ℕ → ℝ)
    (hinc : 0 < increment) (hsteps : gain ≤ (steps : ℝ)*increment)
    (hN : 2 ≤ Nk) (hL : 0 < L) (hB : ∀ w, 0 ≤ B w)
    (hκ₁ : 0 ≤ κ₁) (hκ₁1 : κ₁ ≤ 1) (hδ : δ₀ ≤ 1)
    (hslack0 : 0 ≤ slack 0) (hmono : Monotone slack)
    (hnext : ∀ k, k < steps → 64*slack k ≤ slack (k+1))
    (hslack1 : slack steps ≤ 1) (hκ : κ ≤ Nk^(slack 0)) (hκ4 : 4 ≤ Nk^(slack 0))
    (hmargin : 6 ≤ Nk^(increment*L-18*slack steps))
    (hH : ∀ w, MeasurableSet (H w))
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q (slack 0) e C lev γ j R A F H)
    (hdepth : r d.i+2*gain*L ≤ L) (hτ : slack steps ≤ τ)
    (hmass : 16*Nk^(-τ) ≤ Nk^(-2*slack steps))
    (hα2 : 2*slack steps ≤ α2) (hgap2 : 2 ≤ Nk^(α2-2*slack steps))
    (he : 0 ≤ e) (hq : 2 ≤ q)
    (prepare : ∀ k, k < steps → ∀ a : AtlasData W C,
      a.Valid Nk L W ω ν E B m s r T nw gain κ
        (formatAt Mf (⌈gain*L⌉₊+2) k) (degreeAt Df k) q (slack k) e C lev γ j R A F H →
      a.β < gain → ∀ keep : Fin a.C₂ → Prop,
      (∀ b, keep b → δ Nk (r a.i+(e/2)*(Real.log ((2 : ℝ)^T a.i)/Real.log Nk)) <
        4*2^q*Nk^((2*q : ℝ)*slack k)*chartHigherMass a T j b) →
      ENNReal.ofReal (Nk^(-slack k)*κ⁻¹/32) ≤ (a.mask keep).mass ω ν γ H →
      Done ∨ (a.mask keep).CoherentSource Nk (64*slack k) κ
        ((1+2*Nk^(2*slack k))/Nk^(2*(increment*L))) T j γ H ω ν) :
    Done ∨ wi Nk L W ω ν E B m r T nw gain
      (formatAt Mf (⌈gain*L⌉₊+2) steps) (degreeAt Df steps) τ ∨
      Δ Nk L W ω ν E B m s r T nw gain κ
        (quadraticFormat (formatAt Mf (⌈gain*L⌉₊+2) steps) ⌈2*L⌉₊ q)
          (degreeAt Df steps) 2 α2 (e/2) C lev γ j R A F H := by
  have hN1 : 1 ≤ Nk := by linarith
  let Quad := Δ Nk L W ω ν E B m s r T nw gain κ
    (quadraticFormat (formatAt Mf (⌈gain*L⌉₊+2) steps) ⌈2*L⌉₊ q)
      (degreeAt Df steps) 2 α2 (e/2) C lev γ j R A F H
  have hproducer : ∀ k, k < steps → ∀ a : AtlasData W C,
      a.Valid Nk L W ω ν E B m s r T nw gain κ
        (formatAt Mf (⌈gain*L⌉₊+2) k) (degreeAt Df k) q (slack k) e C lev γ j R A F H →
      a.β < gain → (Done ∨ Quad) ∨ a.CoherentSource Nk (64*slack k) κ
        ((1+2*Nk^(2*slack k))/Nk^(2*(increment*L))) T j γ H ω ν := by
    intro k hk a ha hβ
    have hak : 0 ≤ slack k := hslack0.trans (hmono (Nat.zero_le k))
    have hakEnd := hmono (by omega : k ≤ steps)
    have h2a : 2*slack k ≤ α2 := by linarith
    have hgap : 2 ≤ Nk^(slack k) := (by norm_num : (2 : ℝ) ≤ 4).trans
      (hκ4.trans (Real.rpow_le_rpow_of_exponent_le hN1 (hmono (Nat.zero_le k))))
    have hgap' : 2 ≤ Nk^(α2-2*slack k) := hgap2.trans
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    have hclock := middle_clock_bound hpath hN1 hL.le hκ₁ hκ₁1 hδ a.i ha.1 ha.2.1 ha.2.2.1
    have hbins (b : Fin a.C₂) : j (a.Χ b) < 2^T a.i := by
      have hlev := (ha.2.2.2.2.2.2.2.2.1 b).1
      have hh := (hpath.2.2.2.2.2.2.2 (a.Χ b)).2.1
      rwa [hlev] at hh
    rcases quadratic_or_coherent_of_large_tail ha hN (by linarith [hpath.1]) hB
      hak h2a he hq hgap hgap' hclock hbins (prepare k hk a ha hβ) with h | hquad | hs
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (quadratic_stop_mono (by omega : k ≤ steps) hN1
        (by linarith [hpath.1]) hB hquad))
    · exact Or.inr hs
  rcases CoherentIteration.width_or_exit hpath steps slack hinc hsteps hN hL hB
    hslack0 hmono hnext hslack1 hκ hκ4 hmargin hH hd hdepth hτ hmass hproducer with h | hw
  · rcases h with h | hq
    · exact Or.inl h
    · exact Or.inr (Or.inr hq)
  · exact Or.inr (Or.inl hw)

/-- Different early exits can share the same final output budgets and
coarser fit exponent. This changes neither original paths nor sources. -/
theorem outputs_mono {Done : Prop} {τ α2 eOut : ℝ}
    {Mw Dw Mq Dq Mi Di M2 D2 : ℕ}
    (hN : 2 ≤ Nk) (hκ : 0 ≤ κ) (hB : ∀ w, 0 ≤ B w)
    (hMw : Mw ≤ Mi) (hDw : Dw ≤ Di) (hMq : Mq ≤ M2) (hDq : Dq ≤ D2)
    (he : eOut ≤ e/2)
    (h : Done ∨ wi Nk L W ω ν E B m r T nw gain Mw Dw τ ∨
      Δ Nk L W ω ν E B m s r T nw gain κ Mq Dq 2 α2 (e/2) C lev γ j R A F H) :
    Done ∨ wi Nk L W ω ν E B m r T nw gain Mi Di τ ∨
      Δ Nk L W ω ν E B m s r T nw gain κ M2 D2 2 α2 eOut C lev γ j R A F H := by
  have hN1 : 1 ≤ Nk := by linarith
  rcases h with h | hw | hq
  · exact Or.inl h
  · exact Or.inr (Or.inl (Submission.Obl.k4_quadratic_finite_greedy_cover.width_mono
      Nk L W ω ν E B m r T nw gain Mw Dw Mi Di τ τ hN1 hMw hDw le_rfl hB hw))
  · exact Or.inr (Or.inr (atlas_fit_mono hN hκ hB he
      (atlas_mono hN1 hκ hB hMq hDq le_rfl le_rfl hq)))

end Submission.Obl.k4_profile_adapted_degree_reduction.CoherentStageCompletion
