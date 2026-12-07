import Mathlib
import ChallengeDeps
import Submission.Obl.qsec_clean_polygon_geometry.Uniform

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant
open Submission.Obl.qsec_clean_polygon_geometry
set_option linter.unusedVariables false

/-!
# `Submission.qsec_clean_polygon_geometry`

The local graph and chord–arc constants control short chord replacements.
Cleanness separates the closing chord from the retained arc and excludes
reversal at both closing corners. Compactness supplies uniform corner
projection margins; the periodic family then has a common local cone radius.
-/

theorem Submission.qsec_clean_polygon_geometry : ∀ (r : ℝ → LeanEval.KnotTheory.Quadrisecant.Space), LeanEval.KnotTheory.Quadrisecant.IsSmoothKnot r → ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < Real.pi / 2 ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ a b : ℝ → ℝ, Continuous a → Continuous b → (∀ s ∈ Set.Icc (0 : ℝ) 1, 2 * δ ≤ b s - a s ∧ b s - a s ≤ 2 * Real.pi - 2 * δ ∧ ∀ m ∈ Set.Icc (a s + δ) (b s - δ), r m ∉ openSegment ℝ (r (a s)) (r (b s))) → ∀ G : ℝ → ℝ → LeanEval.KnotTheory.Quadrisecant.Space, (∀ t s : ℝ, G t s = (fun q w : ℝ => if q ≤ δ then r (a s) + (q / δ) • (r ((a s) + δ) - r (a s)) else if q ≤ w - δ then r ((a s) + q) else if q ≤ w then r ((b s) - δ) + ((q - (w - δ)) / δ) • (r (b s) - r ((b s) - δ)) else r (b s) + ((q - w) / (LeanEval.KnotTheory.Quadrisecant.period - w)) • (r (a s) - r (b s))) (t - (⌊t / LeanEval.KnotTheory.Quadrisecant.period⌋ : ℝ) * LeanEval.KnotTheory.Quadrisecant.period) ((b s) - (a s))) → ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Periodic (fun t : ℝ => G t s) LeanEval.KnotTheory.Quadrisecant.period ∧ Set.InjOn (fun t : ℝ => G t s) (Set.Ico (0 : ℝ) LeanEval.KnotTheory.Quadrisecant.period)) ∧ (∃ ρ μ : ℝ, 0 < ρ ∧ 0 < μ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, ∃ v : LeanEval.KnotTheory.Quadrisecant.Space, ‖v‖ = 1 ∧ ∀ x ∈ Set.Icc (t - ρ) (t + ρ), ∀ y ∈ Set.Icc (t - ρ) (t + ρ), x ≤ y → μ * (y - x) ≤ inner ℝ v (G y s - G x s)) ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1, b s - a s = 2 * δ → ¬ Collinear ℝ ({r (a s), r (a s + δ), r (b s)} : Set LeanEval.KnotTheory.Quadrisecant.Space)) := by
  intro r hr
  obtain ⟨C⟩ := exists_control hr
  let δ₀ : ℝ := min (Real.pi / 4) (min (C.lam / 2) (C.κ * C.lam / (4 * C.M)))
  have hδ₀ : 0 < δ₀ := lt_min (by positivity)
    (lt_min (half_pos C.lam_pos) (div_pos (mul_pos C.κ_pos C.lam_pos) (by nlinarith [C.M_pos])))
  refine ⟨δ₀, hδ₀, (min_le_left _ _).trans_lt (by nlinarith [Real.pi_pos]), ?_⟩
  intro δ hδ hδsmall a b ha hb hclean G hG
  have hδlam : δ < C.lam / 2 := hδsmall.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hδsep : 4 * C.M * δ < C.κ * C.lam := by
    have h := hδsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h' := (lt_div_iff₀ (show 0 < 4 * C.M by nlinarith [C.M_pos])).mp h
    nlinarith
  have hband : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      2 * δ ≤ b s - a s ∧ b s - a s ≤ period - 2 * δ :=
    fun s hs => ⟨(hclean s hs).1, (hclean s hs).2.1⟩
  have hwidth : ∀ s ∈ Set.Icc (0 : ℝ) 1, b s - a s < period := by
    intro s hs
    linarith [(hband s hs).2]
  have hcl : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ m ∈ Set.Icc (a s + δ) (b s - δ),
      r m ∉ openSegment ℝ (r (a s)) (r (b s)) := fun s hs => (hclean s hs).2.2
  change ∀ t s, G t s = curve r δ (a s) (b s) t at hG
  have hGeq : G = fun t s => curve r δ (a s) (b s) t := funext fun t => funext (hG t)
  subst G
  refine ⟨continuousOn_curve (Knot.continuous hr) hδ ha hb (fun s hs => (hband s hs).1) hwidth,
    ?_, uniform_cones hr C hδ hδlam hδsep ha hb hband hcl, ?_⟩
  · intro s hs
    refine ⟨curve_periodic r δ (a s) (b s), ?_⟩
    intro x hx y hy heq
    apply piece_injOn hr C hδ hδlam hδsep (hband s hs).1 (hwidth s hs) (hcl s hs) hx hy
    simpa only [curve, phase_self hx, phase_self hy] using heq
  · intro s hs hbottom
    exact bottom_noncollinear hr C hδ hδlam hδsep hbottom (hwidth s hs)
      (hcl s hs (a s + δ) ⟨le_rfl, by linarith⟩)
