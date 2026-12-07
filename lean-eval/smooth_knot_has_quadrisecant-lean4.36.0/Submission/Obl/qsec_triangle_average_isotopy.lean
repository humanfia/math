import Mathlib
import ChallengeDeps
import Submission.Obl.qsec_triangle_average_isotopy.Transport
set_option linter.unusedVariables false

/-!
The equal first two edge times give a reflection symmetry after an affine change of
coordinates and a parameter shift. Averages with radius less than `δ / 2` retain
this symmetry and interpolate through regular embeddings to a circle. Independent
pairs of vectors in three-space can be joined continuously, so the resulting
ellipse is isotopic to the standard circle.
-/

open Submission.Obl.qsec_triangle_average_isotopy

theorem Submission.qsec_triangle_average_isotopy : ∀ (p₀ p₁ p₂ : LeanEval.KnotTheory.Quadrisecant.Space), ¬ Collinear ℝ ({p₀, p₁, p₂} : Set LeanEval.KnotTheory.Quadrisecant.Space) → ∀ δ : ℝ, 0 < δ → δ < Real.pi / 2 → ∀ f : ℝ → LeanEval.KnotTheory.Quadrisecant.Space, (∀ t : ℝ, f t = (fun q : ℝ => if q ≤ δ then p₀ + (q / δ) • (p₁ - p₀) else if q ≤ 2 * δ then p₁ + ((q - δ) / δ) • (p₂ - p₁) else p₂ + ((q - 2 * δ) / (LeanEval.KnotTheory.Quadrisecant.period - 2 * δ)) • (p₀ - p₂)) (t - (⌊t / LeanEval.KnotTheory.Quadrisecant.period⌋ : ℝ) * LeanEval.KnotTheory.Quadrisecant.period)) → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ H : ℝ → ℝ → LeanEval.KnotTheory.Quadrisecant.Space, Continuous (fun p : ℝ × ℝ => H p.1 p.2) ∧ (∀ s : ℝ, Differentiable ℝ (fun t : ℝ => H t s)) ∧ Continuous (fun p : ℝ × ℝ => deriv (fun t : ℝ => H t p.2) p.1) ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Periodic (fun t : ℝ => H t s) LeanEval.KnotTheory.Quadrisecant.period ∧ Set.InjOn (fun t : ℝ => H t s) (Set.Ico (0 : ℝ) LeanEval.KnotTheory.Quadrisecant.period) ∧ ∀ t : ℝ, deriv (fun t : ℝ => H t s) t ≠ 0) ∧ (∀ t : ℝ, H t 0 = ((2 * ε)⁻¹ : ℝ) • (∫ u in t - ε..t + ε, f u)) ∧ (∀ t : ℝ, H t 1 = LeanEval.KnotTheory.Quadrisecant.standardCircle t) := by
  intro p₀ p₁ p₂ hn δ hδ hδπ f hf
  have he : f = periodize (triangleBase p₀ p₁ p₂ δ) := by
    funext t
    simpa only [periodize, wrap_floor, triangleBase] using hf t
  refine ⟨δ / 2, by linarith, ?_⟩
  intro ε hε hεδ
  obtain ⟨H,hc,hd,hdc,hr,h0,h1⟩ := triangle_average_isotopic hn hδ hδπ hε hεδ
  refine ⟨H,hc,fun s => (hd s).differentiable_one,hdc,
    fun s hs => (hr s hs).2,?_,h1⟩
  intro t
  simpa only [average, he] using h0 t
