import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.Certificates

namespace Submission.Obl.br3_finite_synthesis_moment_of_positive_transport

open MeasureTheory
open scoped ContDiff

/-- Definition-free interface for the proved analytic base of the model theorem.
All fixed data, including the window bounds and color count, precede `B₁`. -/
theorem finite_synthesis_root_certificates :
    ∀ R a₀ a₁ A B : ℝ, 1 ≤ R → 0 < a₀ → 1 ≤ A → 1 ≤ B →
    ∀ J : ℕ, ∀ M : ℕ → ℝ,
    ∃ B₁ : ℝ, 1 ≤ B₁ ∧ ∀ lam : ℝ, 2 ≤ lam →
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))) →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) →
    (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) →
    (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧
      σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) →
    (∀ (k : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤
        A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) →
    (∀ c ∈ Set.Icc 0 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) →
    ∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) →
    ∀ (n : ℕ) (V X : Fin n → EuclideanSpace ℝ (Fin 2))
      (η : Fin n → EuclideanSpace ℝ (Fin 2) → ℂ) (co : Fin n → ℂ)
      (col : Fin n → Fin J) (g : EuclideanSpace ℝ (Fin 2) → ℂ),
    (∀ i j, i ≠ j → col i = col j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖) →
    (∀ i, ‖V i‖ ≤ R ∧ ‖X i‖ ≤ R ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η i) ∧
      (∀ v, η i v ≠ 0 → ‖v‖ ≤ R) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (η i) v‖ ≤ M k) →
    (∀ v, g v = ∑ i, co i * ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) *
      Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)))) →
    ∀ s : ℝ, 0 < s → (∑ i, ‖co i‖ ^ 2) ≤ B * s →
    (∑ i, ‖co i‖ ^ 2) ^ ((3 : ℝ) / 2) ≤ B * s →
    (∀ (cap : Finset (Fin n)) (b a : ℝ), 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
      ∀ (U : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
        (z : EuclideanSpace ℝ (Fin 2)),
      (∀ i ∈ cap, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧ |(U (V i - z)) 1| ≤ lam ^ (-a)) →
      (∑ i ∈ cap, ‖co i‖ ^ 2) ≤ B * lam ^ (-(a + b))) →
    MemLp g 2 volume ∧
    (∀ v, v ∉ Metric.closedBall 0 (2 * R) → g v = 0) ∧
    eLpNorm g 2 volume ^ (3 : ℕ) ≤ ENNReal.ofReal (B₁ * s) ∧
    ∀ (k : ℕ) (V₀ X₀ : Fin k → EuclideanSpace ℝ (Fin 2))
      (ψ : Fin k → EuclideanSpace ℝ (Fin 2) → ℂ),
    (∀ i j, i ≠ j → ρ ≤ ‖V₀ i - V₀ j‖ ∨ ρ ≤ ‖X₀ i - X₀ j‖) →
    (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ i) ∧
      (∀ v, ψ i v ≠ 0 → ‖v‖ ≤ 100) ∧
      ∀ k v, ‖iteratedFDeriv ℝ k (ψ i) v‖ ≤ (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10) →
    ∀ m : Fin k → ℝ,
    (∀ i, m i = (ρ⁻¹ * ‖∫ v,
      Complex.exp (Complex.I * ((lam * Φ (1 / 2) (X₀ i) v : ℝ) : ℂ)) *
        ψ i (ρ⁻¹ • (v - V₀ i)) * g v‖) ^ 2) →
    (∑ i, m i) ≤ B₁ * s ∧
    ∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
    ∀ (U : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (z : EuclideanSpace ℝ (Fin 2)),
    (∀ i, |(U (V₀ i - z)) 0| ≤ lam ^ (-b) ∧ |(U (V₀ i - z)) 1| ≤ lam ^ (-a)) →
    (∑ i, m i) ≤ B₁ * lam ^ (-(a + b)) := by
  intro R a₀ a₁ A B hR ha₀ hA hB J M
  obtain ⟨B₁, hB₁, hCert⟩ := exists_model_root_certificates R a₀ a₁ A (B := B)
    (by linarith) ha₀ hA (by linarith) J M
  refine ⟨B₁, hB₁, ?_⟩
  intro lam hlam σ hσ ζ Φ hΦ hζ hsym hell hG hgrad ρ hρ
    n V X η co col g hsep hpack hg s hs htotal hnorm hcap
  have hPhase : br3_restricted_root_packet_bounds.IsRootPhase a₀ a₁ A σ ζ Φ :=
    ⟨hΦ, hζ, hsym, hell, hG, hgrad⟩
  have hη : ∀ i, IsModelWindow R M (η i) := fun i =>
    ⟨(hpack i).2.2.1, (hpack i).2.2.2.1, (hpack i).2.2.2.2⟩
  have hgeq : g = modelSynthesis Φ lam ρ V X η co := by
    funext v
    rw [hg v]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [modelAtom]
    push_cast
    ring
  obtain ⟨hf, hfnorm, hroot⟩ := hCert lam hlam σ hσ ζ Φ hPhase ρ hρ
    n V X η co col hsep hη s hs htotal hnorm hcap
  rw [hgeq]
  refine ⟨hf, ?_, hfnorm, ?_⟩
  · have hρpos : 0 < ρ := by
      rw [hρ]
      exact Real.rpow_pos_of_pos (by linarith) _
    have hρ1 : ρ ≤ 1 := by
      rw [hρ]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    intro v hv
    apply modelSynthesis_eq_zero_of_norm_gt Φ lam hρpos hρ1 V X η co
      (by linarith) (fun i => (hpack i).1) (fun i => (hpack i).2.2.2.1)
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hv
  · intro k V₀ X₀ ψ hsep₀ hψ m hm
    have hm' : (∑ i, m i) = ∑ i, (ρ⁻¹ * ‖∫ v,
        br3_restricted_root_packet_bounds.rootPacket lam ρ Φ (V₀ i) (X₀ i) (ψ i) v *
          modelSynthesis Φ lam ρ V X η co v‖) ^ 2 :=
      Finset.sum_congr rfl fun i _ => hm i
    rw [hm']
    exact hroot k V₀ X₀ ψ hsep₀ hψ

end Submission.Obl.br3_finite_synthesis_moment_of_positive_transport
