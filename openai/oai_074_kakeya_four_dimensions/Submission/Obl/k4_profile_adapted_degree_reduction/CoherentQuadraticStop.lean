import Submission.Obl.k4_profile_adapted_degree_reduction.CoherentIteration
import Submission.Obl.k4_profile_adapted_degree_reduction.Assembly

/-! Small higher tails can stop a coherent iteration at every intermediate
stage. The remaining large-tail source is lifted back to its literal
unmasked atlas before any coherent upgrade. -/

noncomputable section

namespace Submission.Obl.k4_profile_adapted_degree_reduction.CoherentQuadraticStop

open Set MeasureTheory
open CoherentIteration

/-- The quadratic replacement's output format is monotone in the old
format. Its fixed final-stage value therefore covers every early exit. -/
theorem quadraticFormat_mono {M M' U q : ℕ} (hM : M ≤ M') :
    quadraticFormat M U q ≤ quadraticFormat M' U q := by
  unfold quadraticFormat
  gcongr

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Mt Df q : ℕ} {α α2 e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- An actual large-tail source producer yields the exact quadratic exit
or one coherent source on the original old atlas. The producer need not
work on its small-tail half. -/
theorem quadratic_or_coherent_of_large_tail {Done : Prop} {radius : ℝ}
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 2 ≤ Nk) (hκ : 0 ≤ κ) (hB : ∀ w, 0 ≤ B w)
    (hα : 0 ≤ α) (hα2 : 2*α ≤ α2) (he : 0 ≤ e) (hq : 2 ≤ q)
    (hgap : 2 ≤ Nk^α) (hgap' : 2 ≤ Nk^(α2-2*α))
    (hT : (2 : ℝ)^T d.i ≤ Nk^Mt) (hj : ∀ b, j (d.Χ b) < 2^T d.i)
    (prepare : ∀ keep : Fin d.C₂ → Prop,
      (∀ b, keep b → δ Nk (r d.i+(e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk)) <
        4*2^q*Nk^((2*q : ℝ)*α)*chartHigherMass d T j b) →
      ENNReal.ofReal (Nk^(-α)*κ⁻¹/32) ≤ (d.mask keep).mass ω ν γ H →
      Done ∨ (d.mask keep).CoherentSource Nk (64*α) κ radius T j γ H ω ν) :
    Done ∨ Δ Nk L W ω ν E B m s r T nw gain κ (quadraticFormat Mf Mt q) Df 2 α2 (e/2)
      C lev γ j R A F H ∨ d.CoherentSource Nk (64*α) κ radius T j γ H ω ν := by
  have hN1 : 1 ≤ Nk := by linarith
  have hgap0 : 2 ≤ Nk^(2*α-α) := by simpa only [show 2*α-α = α by ring] using hgap
  rcases quadratic_atlas_or_heavy_large_tail (αmid := 2*α) (αout := α2) (e' := e/2)
    hd hN hκ hB (by linarith) hα2 (by linarith) (by linarith) hq hgap0 hgap' hT hj with hquad | hlarge
  · exact Or.inr (Or.inl hquad)
  · let keep := fun b => ¬ d.SmallTail T j Nk (2*α) α2 (e/2) q r b
    have hhigh : ∀ b, keep b → δ Nk (r d.i+(e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk)) <
        4*2^q*Nk^((2*q : ℝ)*α)*chartHigherMass d T j b := by
      intro b hb
      exact large_of_not_smallTail hN1 (by linarith : 2*α ≤ 2*α) (by linarith : 0 ≤ α2) hb
    rcases prepare keep hhigh hlarge with h | hs
    · exact Or.inl h
    · exact Or.inr (Or.inr (source_of_mask keep hs))

/-- A quadratic stop at an earlier iteration stage has a uniform output
format, chosen from the last possible stage before all requested losses. -/
theorem quadratic_stop_mono {Mf0 Df0 U k steps : ℕ} (hk : k ≤ steps)
    (hN : 1 ≤ Nk) (hκ : 0 ≤ κ) (hB : ∀ w, 0 ≤ B w)
    (h : Δ Nk L W ω ν E B m s r T nw gain κ
      (quadraticFormat (formatAt Mf0 U k) Mt q) (degreeAt Df0 k) 2 α2 (e/2)
        C lev γ j R A F H) :
    Δ Nk L W ω ν E B m s r T nw gain κ
      (quadraticFormat (formatAt Mf0 U steps) Mt q) (degreeAt Df0 steps) 2 α2 (e/2)
        C lev γ j R A F H :=
  atlas_mono hN hκ hB (quadraticFormat_mono (formatAt_mono Mf0 U hk))
    (degreeAt_mono Df0 hk) le_rfl le_rfl h

end Submission.Obl.k4_profile_adapted_degree_reduction.CoherentQuadraticStop
