import Submission.Obl.br3_projective_slice_estimate.Geometry

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal

namespace Submission.Obl.br3_projective_slice_estimate

/-- The measurable oscillatory hypothesis of the frozen statement. -/
abbrev MeasurableOscillatoryEstimate : Prop :=
∀ (Kv Kx : Set (EuclideanSpace ℝ (Fin 2))), Bornology.IsBounded Kv → Bornology.IsBounded Kx → ∀ (a₀ a₁ A : ℝ), 0 < a₀ → 1 ≤ A → ∀ Mb : ℕ → ℝ, ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => Φ q.1 q.2.1 q.2.2) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ζ q.1 q.2) → (∀ (v p u w : EuclideanSpace ℝ (Fin 2)), inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ (v p u : EuclideanSpace ℝ (Fin 2)), a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (j : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ j (fun r : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => fderiv ℝ (ζ r.1) r.2) q‖ ≤ A ^ (j + 1) * (Nat.factorial j : ℝ) ^ 3) → (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ (x v : EuclideanSpace ℝ (Fin 2)), HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ B : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B → (∀ q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), B q ≠ 0 → q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2.1 ∈ Kx ∧ q.2.2 ∈ Kv) → (∀ (k : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ k B q‖ ≤ Mb k) → ∀ f : EuclideanSpace ℝ (Fin 2) → ℂ, MeasureTheory.MemLp f 3 MeasureTheory.volume → (∀ v, v ∉ Kv → f v = 0) → MeasureTheory.eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => ∫ v, Complex.exp (Complex.I * ((lam * Φ q.1 q.2 v : ℝ) : ℂ)) * B (q.1, q.2, v) * f v) 3 MeasureTheory.volume ≤ ENNReal.ofReal (C * lam ^ (-1 + ν)) * MeasureTheory.eLpNorm f 3 MeasureTheory.volume

/-- Apply the assumed oscillatory estimate to the fixed projective phase and amplitudes. -/
lemma chart_bound (hosc : MeasurableOscillatoryEstimate)
    {h : E2 → ℝ} {G : E2 → E2} {c₀ c₁ A₀ : ℝ}
    (hc₀ : 0 < c₀) (hA₀ : 1 ≤ A₀) (hG : ContDiff ℝ ∞ G)
    (hgrad : ∀ q, HasGradientAt h (G q) q)
    (hsym : ∀ q u w, inner ℝ (fderiv ℝ G q u) w = inner ℝ u (fderiv ℝ G q w))
    (hdef : ∀ q u, c₀ * ‖u‖ ^ 2 ≤ inner ℝ (fderiv ℝ G q u) u ∧
      inner ℝ (fderiv ℝ G q u) u ≤ c₁ * ‖u‖ ^ 2)
    (hgev : ∀ j q, ‖iteratedFDeriv ℝ j (fderiv ℝ G) q‖ ≤
      A₀ ^ (j + 1) * (Nat.factorial j : ℝ) ^ 3)
    {ν : ℝ} (hν : 0 < ν) (M : ℕ → ℝ) :
    ∃ C : ℝ, ∀ lam : ℝ, 2 ≤ lam → ∀ a : E3 → ℂ, ContDiff ℝ ∞ a →
      (∀ k z, ‖iteratedFDeriv ℝ k a z‖ ≤ M k) →
      ∀ g : E2 → ℂ, MemLp g 3 volume →
      (∀ v : E2, (3 : ℝ) < ‖v‖ → g v = 0) →
      eLpNorm (chartOperator h lam a g) 3 volume ≤
        ENNReal.ofReal (C * lam ^ (-1 + ν)) * eLpNorm g 3 volume := by
  obtain ⟨A, hA, hgev'⟩ := gevrey_projectiveField hG hA₀ hgev
  obtain ⟨Mb, hMb⟩ := bounds_pulledAmplitude M
  obtain ⟨C, hC⟩ := hosc (closedBall (0 : E2) 4) (closedBall (0 : E2) 6)
    isBounded_closedBall isBounded_closedBall
    (16 * Real.pi * c₀) (16 * Real.pi * c₁) A (by positivity) hA Mb ν hν
  refine ⟨C, ?_⟩
  intro lam hlam a ha hM g hg hgsupp
  exact hC lam hlam (-1) (Or.inr rfl) (projectiveField G) (projectivePhase h)
    (measurable_projectivePhase_of_gradient hgrad) (contDiff_projectiveField hG)
    (symmetric_projectiveField hG hsym) (definite_projectiveField hG hdef) hgev'
    (fun c hc x v => hasGradientAt_projectivePhase hgrad hc x v)
    (pulledAmplitude a) (contDiff_pulledAmplitude ha)
    (fun q hq => support_pulledAmplitude a hq) (hMb a ha hM) g hg (fun v hv => by
      have hv' : (4 : ℝ) < ‖v‖ := by
        simpa only [mem_closedBall, dist_zero_right, not_le] using hv
      exact hgsupp v (by linarith))

end Submission.Obl.br3_projective_slice_estimate
