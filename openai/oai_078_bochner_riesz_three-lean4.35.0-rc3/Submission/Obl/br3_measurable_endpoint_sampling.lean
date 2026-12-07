import Mathlib
import ChallengeDeps
import Submission.Obl.br3_measurable_endpoint_sampling.Assembly
import Submission.Obl.br3_measurable_endpoint_sampling.SmoothPhase
set_option linter.unusedVariables false

/-!
# `Submission.br3_measurable_endpoint_sampling`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_measurable_endpoint_sampling`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_measurable_endpoint_sampling/`
belong to this obligation.
-/

theorem Submission.br3_measurable_endpoint_sampling : ∀ Kv Kx : Set (EuclideanSpace ℝ (Fin 2)), Bornology.IsBounded Kv → Bornology.IsBounded Kx → ∀ a₀ a₁ A : ℝ, 0 < a₀ → 1 ≤ A → ∀ Mb : ℕ → ℝ, ∃ (R C : ℝ) (M : ℕ → ℝ), 1 ≤ R ∧ 0 < C ∧ Kv ⊆ Metric.closedBall 0 R ∧ ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (Φ : ℝ → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → ℝ), Measurable (Function.uncurry (fun c => Function.uncurry (Φ c))) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) → (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (k : ℕ) (q : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))), ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤ A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) → (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ B : ℝ × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B → (∀ q : ℝ × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)), B q ≠ 0 → q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2.1 ∈ Kx ∧ q.2.2 ∈ Kv) → (∀ k q, ‖iteratedFDeriv ℝ k B q‖ ≤ Mb k) → ∀ f : (EuclideanSpace ℝ (Fin 2)) → ℂ, MeasureTheory.MemLp f 3 MeasureTheory.volume → (∀ v, v ∉ Kv → f v = 0) → ∃ Φ' : ℝ → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ' c))) ∧ (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ' c x) (ζ v (x - c • v)) v) ∧ ∃ (n : ℕ) (c : Fin n → ℝ) (X : Fin n → (EuclideanSpace ℝ (Fin 2))) (ψ : Fin n → (EuclideanSpace ℝ (Fin 2)) → ℂ), (∀ i j, i ≠ j → lam⁻¹ ≤ |c i - c j| ∨ lam⁻¹ ≤ ‖X i - X j‖) ∧ (∀ i, c i ∈ Set.Icc (0 : ℝ) 1 ∧ ‖X i‖ ≤ R ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ i) ∧ (∀ v, ψ i v ≠ 0 → ‖v‖ ≤ R) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (ψ i) v‖ ≤ M k) ∧ MeasureTheory.eLpNorm (fun q : ℝ × (EuclideanSpace ℝ (Fin 2)) => ∫ v, Complex.exp (Complex.I * ((lam * Φ q.1 q.2 v : ℝ) : ℂ)) * B (q.1, q.2, v) * f v) 3 MeasureTheory.volume ^ (3 : ℕ) ≤ ENNReal.ofReal (C * lam ^ (-3 : ℝ)) * ENNReal.ofReal (∑ i, ‖∫ v, Complex.exp (Complex.I * ((lam * Φ' (c i) (X i) v : ℝ) : ℂ)) * ψ i v * f v‖ ^ 3) := by
  classical
  intro Kv Kx hKv hKx a₀ a₁ A ha₀ hA Mb
  obtain ⟨Rv, hRv, hv⟩ := hKv.exists_pos_norm_le
  obtain ⟨Rx, hRx, hx⟩ := hKx.exists_pos_norm_le
  let R : ℝ := max 1 (max Rv Rx)
  have hR : 1 ≤ R := le_max_left _ _
  have hvR : ∀ v ∈ Kv, ‖v‖ ≤ R := fun v hvK =>
    (hv v hvK).trans ((le_max_left Rv Rx).trans (le_max_right 1 (max Rv Rx)))
  have hxR : ∀ x ∈ Kx, ‖x‖ ≤ R := fun x hxK =>
    (hx x hxK).trans ((le_max_right Rv Rx).trans (le_max_right 1 (max Rv Rx)))
  refine ⟨R, 1024 * Real.pi, Mb, hR, by positivity, ?_, ?_⟩
  · intro v hvK
    simpa only [Metric.mem_closedBall, dist_zero_right] using hvR v hvK
  · intro lam hlam σ hσ ζ Φ hΦ hζ hsym hell hζbound hgrad B hB hsuppB hMb f hf hsuppf
    obtain ⟨Φ', hΦ', hgrad', hnormal⟩ :=
      Submission.Obl.br3_measurable_endpoint_sampling.exists_smooth_phase ζ Φ hζ hgrad
    refine ⟨Φ', hΦ', hgrad', ?_⟩
    exact Submission.Obl.br3_measurable_endpoint_sampling.samples_of_phase_normalization
      hR hKv hvR hxR Mb (by linarith) Φ Φ' hΦ hnormal B hB hsuppB hMb f hf hsuppf
