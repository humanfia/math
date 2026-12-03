import Mathlib
import ChallengeDeps
import Submission.Obl.br3_intermediate_packet_decomposition.SquaredWindow
import Submission.Obl.br3_finite_gevrey_packet_frame
import Submission.Obl.br3_mixed_packet_decay_and_tails
set_option linter.unusedVariables false

/-!
# `Submission.br3_intermediate_packet_decomposition`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_intermediate_packet_decomposition`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_intermediate_packet_decomposition/`
belong to this obligation.
-/

theorem Submission.br3_intermediate_packet_decomposition : (fun Phase Win atom (test : (ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) → ℂ) → (EuclideanSpace ℝ (Fin 2) → ℂ) → ℂ) => ∀ R a₀ a₁ A P : ℝ, 1 ≤ R → 0 < a₀ → 1 ≤ A → 0 < P → ∀ M : ℕ → ℝ, ∃ (D C Q B : ℝ) (J : ℕ) (H : ℕ → ℝ), R ≤ D ∧ 1 ≤ D ∧ 0 < C ∧ 0 ≤ Q ∧ 0 ≤ B ∧ 0 < J ∧ (∀ k, 0 ≤ H k) ∧ ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), Phase a₀ a₁ A σ ζ Φ → ∀ s : ℝ, s = lam ^ (-(1 : ℝ) / 2) → ∀ f : EuclideanSpace ℝ (Fin 2) → ℂ, MeasureTheory.MemLp f 2 MeasureTheory.volume → (∀ v, v ∉ Metric.closedBall 0 R → f v = 0) → ∃ (n : ℕ) (V X : Fin n → EuclideanSpace ℝ (Fin 2)) (η : Fin n → EuclideanSpace ℝ (Fin 2) → ℂ) (co : Fin n → ℂ) (col : Fin n → Fin J), (n : ℝ) ≤ C * lam ^ Q ∧ (∀ i j, i ≠ j → col i = col j → s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖) ∧ (∀ i, ‖V i‖ ≤ D ∧ ‖X i‖ ≤ D ∧ Win 4 (fun k => D ^ (k + 1) * (Nat.factorial k : ℝ) ^ 5) (η i)) ∧ (∀ i, Win 100 (fun k => (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10) (fun v => star (η i v) / (C : ℂ)) ∧ co i = (C : ℂ) * test Φ lam (1 / 2) s (V i) (X i) (fun v => star (η i v) / (C : ℂ)) f) ∧ (∑ i, ‖co i‖ ^ 2) ≤ C * (MeasureTheory.eLpNorm f 2 MeasureTheory.volume).toReal ^ 2 ∧ (∀ i, lam ^ (-B) * (MeasureTheory.eLpNorm f 2 MeasureTheory.volume).toReal ^ 2 ≤ ‖co i‖ ^ 2) ∧ ∀ (c ρ : ℝ) (W Y : EuclideanSpace ℝ (Fin 2)) (ψ : EuclideanSpace ℝ (Fin 2) → ℂ), c ∈ Set.Icc (0 : ℝ) 1 → s ≤ ρ → ρ ≤ 1 → ‖W‖ ≤ R → ‖Y‖ ≤ R → Win R M ψ → ‖test Φ lam c ρ W Y ψ (fun v => f v - ∑ i, co i * atom Φ lam s (V i) (X i) (η i) v)‖ ≤ C * lam ^ (-P) * (MeasureTheory.eLpNorm f 2 MeasureTheory.volume).toReal ∧ ∀ (F : Finset (Fin n)) (T : ℝ), 2 ≤ T → ∀ k : ℕ, ‖test Φ lam c ρ W Y ψ (fun v => ∑ i ∈ F.filter (fun i => T * s ≤ ‖Y - X i - (c - 1 / 2) • V i‖), co i * atom Φ lam s (V i) (X i) (η i) v)‖ ≤ H k * T ^ (-((k : ℝ) + 1)) * (MeasureTheory.eLpNorm f 2 MeasureTheory.volume).toReal) (fun (a₀ a₁ A σ : ℝ) (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) => ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) ∧ (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) ∧ (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) ∧ (∀ (k : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤ A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) ∧ (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)) (fun (R : ℝ) (M : ℕ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) => ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ v, ψ v ≠ 0 → ‖v‖ ≤ R) ∧ ∀ k v, ‖iteratedFDeriv ℝ k ψ v‖ ≤ M k) (fun (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) (lam s : ℝ) (V X : EuclideanSpace ℝ (Fin 2)) (η : EuclideanSpace ℝ (Fin 2) → ℂ) (v : EuclideanSpace ℝ (Fin 2)) => ((s⁻¹ : ℝ) : ℂ) * η (s⁻¹ • (v - V)) * Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)))) (fun (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) (lam c ρ : ℝ) (V X : EuclideanSpace ℝ (Fin 2)) (ψ f : EuclideanSpace ℝ (Fin 2) → ℂ) => ((ρ⁻¹ : ℝ) : ℂ) * ∫ v, Complex.exp (Complex.I * ((lam * Φ c X v : ℝ) : ℂ)) * ψ (ρ⁻¹ • (v - V)) * f v) := by
  intro R a₀ a₁ A P hR ha₀ hA hP M
  obtain ⟨hMD, hTB⟩ := Submission.br3_mixed_packet_decay_and_tails
  obtain ⟨D, C, Q, B, J, hRD, hD, hC, hQ, hB, hJ, hframe⟩ :=
    Submission.br3_finite_gevrey_packet_frame
      Submission.Obl.br3_intermediate_packet_decomposition.SquaredWindow.exists_gevrey_square_partition
      hMD R a₀ a₁ A P hR ha₀ hA hP M
  choose H hH htail using fun k => hTB a₀ A R D M
    (fun k => D ^ (k + 1) * (Nat.factorial k : ℝ) ^ 5) J ha₀ hA hR k
  refine ⟨D, C, Q, B, J, (fun k => H k * (C + 1)), hRD, hD, hC, hQ, hB, hJ,
    (fun k => mul_nonneg (hH k) (by linarith)), ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase s hs f hf hfsupp
  obtain ⟨n, V, X, η, co, col, hcount, hsep, hsites, hcanonical,
    henergy, hfloor, happ⟩ := hframe lam hlam σ hσ ζ Φ hPhase s hs f hf hfsupp
  refine ⟨n, V, X, η, co, col, hcount, hsep, hsites, hcanonical,
    henergy, hfloor, ?_⟩
  intro c ρ W Y ψ hc hsρ hρ hW hY hψ
  refine ⟨happ c ρ W Y ψ hc hsρ hρ hW hY hψ, ?_⟩
  have hE : (∑ i, ‖co i‖ ^ 2) ≤
      ((C + 1) * (MeasureTheory.eLpNorm f 2 MeasureTheory.volume).toReal) ^ 2 := by
    calc
      _ ≤ C * (MeasureTheory.eLpNorm f 2 MeasureTheory.volume).toReal ^ 2 := henergy
      _ ≤ (C + 1) ^ 2 *
          (MeasureTheory.eLpNorm f 2 MeasureTheory.volume).toReal ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg C, hC]) (sq_nonneg _)
      _ = _ := by ring
  have hsqrt : Real.sqrt (∑ i, ‖co i‖ ^ 2) ≤
      (C + 1) * (MeasureTheory.eLpNorm f 2 MeasureTheory.volume).toReal := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg (by linarith) ENNReal.toReal_nonneg)).mp
    rw [Real.sq_sqrt (by positivity)]
    exact hE
  intro F T hT k
  have ht := htail k lam hlam a₁ σ ζ Φ hσ hPhase s hs n V X η co col hsep hsites
    c ρ W Y ψ hc hsρ hρ hW hY hψ F T hT
  calc
    _ ≤ H k * T ^ (-((k : ℝ) + 1)) * Real.sqrt (∑ i, ‖co i‖ ^ 2) := ht
    _ ≤ H k * T ^ (-((k : ℝ) + 1)) *
        ((C + 1) * (MeasureTheory.eLpNorm f 2 MeasureTheory.volume).toReal) :=
      mul_le_mul_of_nonneg_left hsqrt
        (mul_nonneg (hH k) (Real.rpow_nonneg (by linarith only [hT]) _))
    _ = _ := by ring
