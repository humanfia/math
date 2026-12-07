import Mathlib
import ChallengeDeps
import Submission.Obl.br3_projective_slice_estimate.Phase
import Submission.Obl.br3_projective_slice_estimate.AmplitudeBounds
import Submission.Obl.br3_projective_slice_estimate.Geometry
import Submission.Obl.br3_projective_slice_estimate.Oscillatory
import Submission.Obl.br3_projective_slice_estimate.OutputCoordinates
set_option linter.unusedVariables false

/-!
# `Submission.br3_projective_slice_estimate`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_projective_slice_estimate`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_projective_slice_estimate/`
belong to this obligation.
-/

theorem Submission.br3_projective_slice_estimate : (∃ (h : EuclideanSpace ℝ (Fin 2) → ℝ) (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (c₀ c₁ A₀ : ℝ), 0 < c₀ ∧ 1 ≤ A₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧ (∀ q : EuclideanSpace ℝ (Fin 2), HasGradientAt h (G q) q) ∧ (∀ q : EuclideanSpace ℝ (Fin 2), ‖q‖ ≤ (200 : ℝ) → h q = Real.sqrt (1 + ‖q‖ ^ 2)) ∧ (∀ (q u w : EuclideanSpace ℝ (Fin 2)), inner ℝ (fderiv ℝ G q u) w = inner ℝ u (fderiv ℝ G q w)) ∧ (∀ (q u : EuclideanSpace ℝ (Fin 2)), c₀ * ‖u‖ ^ 2 ≤ inner ℝ (fderiv ℝ G q u) u ∧ inner ℝ (fderiv ℝ G q u) u ≤ c₁ * ‖u‖ ^ 2) ∧ (∀ (j : ℕ) (q : EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ j (fderiv ℝ G) q‖ ≤ A₀ ^ (j + 1) * (Nat.factorial j : ℝ) ^ 3)) → (∀ (Kv Kx : Set (EuclideanSpace ℝ (Fin 2))), Bornology.IsBounded Kv → Bornology.IsBounded Kx → ∀ (a₀ a₁ A : ℝ), 0 < a₀ → 1 ≤ A → ∀ Mb : ℕ → ℝ, ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => Φ q.1 q.2.1 q.2.2) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ζ q.1 q.2) → (∀ (v p u w : EuclideanSpace ℝ (Fin 2)), inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ (v p u : EuclideanSpace ℝ (Fin 2)), a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (j : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ j (fun r : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => fderiv ℝ (ζ r.1) r.2) q‖ ≤ A ^ (j + 1) * (Nat.factorial j : ℝ) ^ 3) → (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ (x v : EuclideanSpace ℝ (Fin 2)), HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ B : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B → (∀ q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), B q ≠ 0 → q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2.1 ∈ Kx ∧ q.2.2 ∈ Kv) → (∀ (k : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ k B q‖ ≤ Mb k) → ∀ f : EuclideanSpace ℝ (Fin 2) → ℂ, MeasureTheory.MemLp f 3 MeasureTheory.volume → (∀ v, v ∉ Kv → f v = 0) → MeasureTheory.eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => ∫ v, Complex.exp (Complex.I * ((lam * Φ q.1 q.2 v : ℝ) : ℂ)) * B (q.1, q.2, v) * f v) 3 MeasureTheory.volume ≤ ENNReal.ofReal (C * lam ^ (-1 + ν)) * MeasureTheory.eLpNorm f 3 MeasureTheory.volume) → ∀ ν : ℝ, 0 < ν → ∀ M : ℕ → ℝ, ∃ C : ℝ, ∀ lam : ℝ, 2 ≤ lam → ∀ a : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a → tsupport a ⊆ {z : EuclideanSpace ℝ (Fin 3) | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ (1 / 8 : ℝ) ≤ z 2} → (∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin 3)), ‖iteratedFDeriv ℝ k a z‖ ≤ M k) → ∀ g : EuclideanSpace ℝ (Fin 2) → ℂ, MeasureTheory.MemLp g 3 MeasureTheory.volume → (∀ v : EuclideanSpace ℝ (Fin 2), (3 : ℝ) < ‖v‖ → g v = 0) → MeasureTheory.eLpNorm (fun z : EuclideanSpace ℝ (Fin 3) => ∫ y, Complex.exp (2 * Real.pi * Complex.I * ((lam * ‖z - WithLp.toLp 2 ![y 0, y 1, 0]‖ : ℝ) : ℂ)) * a (z - WithLp.toLp 2 ![y 0, y 1, 0]) * g y) 3 MeasureTheory.volume ≤ ENNReal.ofReal (C * lam ^ (-1 + ν)) * MeasureTheory.eLpNorm g 3 MeasureTheory.volume := by
  intro hext hosc ν hν M
  rcases hext with ⟨h, G, c₀, c₁, A₀, hc₀, hA₀, hG, hgrad, hprofile, hsym, hdef, hgev⟩
  obtain ⟨C, hC⟩ := Submission.Obl.br3_projective_slice_estimate.chart_bound
    hosc hc₀ hA₀ hG hgrad hsym hdef hgev hν M
  refine ⟨131073 * C, ?_⟩
  intro lam hlam a ha hasupp hM g hg hgsupp
  change MeasureTheory.eLpNorm
    (Submission.Obl.br3_projective_slice_estimate.sliceOperator lam a g) 3 MeasureTheory.volume ≤ _
  calc
    _ ≤ ENNReal.ofReal 131073 * MeasureTheory.eLpNorm
        (Submission.Obl.br3_projective_slice_estimate.chartOperator h lam a g) 3
          MeasureTheory.volume :=
      Submission.Obl.br3_projective_slice_estimate.slice_norm_le_chart
        hprofile ha.continuous hasupp hg.aestronglyMeasurable hgsupp lam
    _ ≤ ENNReal.ofReal 131073 *
        (ENNReal.ofReal (C * lam ^ (-1 + ν)) * MeasureTheory.eLpNorm g 3 MeasureTheory.volume) :=
      mul_le_mul_right (hC lam hlam a ha hM g hg hgsupp) _
    _ = ENNReal.ofReal ((131073 * C) * lam ^ (-1 + ν)) *
        MeasureTheory.eLpNorm g 3 MeasureTheory.volume := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 131073)]
      congr 2
      ring
