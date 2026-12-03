import Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces.Frozen

/-!
# `Submission.br3_directional_bv_transverse_curve_traces`

Directional-BV fields have one-sided strong mean traces at almost every transverse point of a
Lipschitz curve. Proved by session x0380 directly from the order-zero bounds (no signed measure):
see `Traces/` (slice BV by mollification along the BV direction, Lebesgue differentiation of the
one-sided slice traces, bi-Lipschitz patches, tangent parallelograms, half squares).
-/

theorem Submission.br3_directional_bv_transverse_curve_traces : ∀ (c : Fin 4 → ℝ) (W : Set (ℝ × ℝ)) (K : NNReal) (a : Fin 4 → (ℝ × ℝ) → ℝ) (D : (ℝ × ℝ) → ℝ) (b : ℝ → ℝ), W = {q | q.2 ∈ Set.Ioo (0:ℝ) 1} → LipschitzWith K b → (∀ j, Measurable (a j)) → Measurable D → (∃ M : ℝ, ∀ q, (∀ j, 0 ≤ a j q ∧ a j q ≤ 1) ∧ 0 ≤ D q ∧ D q ≤ M) → (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W → ∃ M : ℝ, ∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ Q → (∀ q, |φ q| ≤ 1) → (∀ j, |(∫ q, a j q*(fderiv ℝ φ q) (-c j,1))| ≤ M) ∧ |(∫ q, D q*(fderiv ℝ φ q) (1,0))| ≤ M) → ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Ioo (0:ℝ) 1), ∃ (A : Fin 2 → Fin 4 → ℝ) (d : Fin 2 → ℝ), ∀ k : Fin 2, (fun (g : (ℝ × ℝ) → ℝ) (i u p t : ℝ) (k : Fin 2) => Filter.Tendsto (fun h : ℝ => ∫ q in {q : ℝ × ℝ | ‖q‖ < 1 ∧ (if k = 0 then q.1 + p*q.2 < 0 else 0 < q.1 + p*q.2)}, |g ((i,u) + h • q) - t|) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (0:ℝ))) D (b u) u (-deriv b u) (d k) k ∧ ∀ j : Fin 4, c j ≠ -deriv b u → (fun (g : (ℝ × ℝ) → ℝ) (i u p t : ℝ) (k : Fin 2) => Filter.Tendsto (fun h : ℝ => ∫ q in {q : ℝ × ℝ | ‖q‖ < 1 ∧ (if k = 0 then q.1 + p*q.2 < 0 else 0 < q.1 + p*q.2)}, |g ((i,u) + h • q) - t|) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (0:ℝ))) (a j) (b u) u (-deriv b u) (A k j) k :=
  Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces.directional_bv_transverse_curve_traces
