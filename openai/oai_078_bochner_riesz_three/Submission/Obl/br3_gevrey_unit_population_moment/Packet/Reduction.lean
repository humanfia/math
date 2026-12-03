import Submission.Obl.br3_gevrey_unit_population_moment.Packet.Growth
import Submission.Obl.br3_gevrey_unit_population_moment.Packet.UnitFinal
import Submission.Obl.br3_gevrey_unit_population_moment.Packet.Trivial
import Submission.Lib.BR3PacketCredit.FaithfulTransport

/-!
The exact frozen unit-population conclusion, reduced to the two remaining
packet-growth assertions. The transport predicate is imported from the
accepted finite-credit library and is definitionally the frozen premise.
-/

namespace Submission.Obl.br3_gevrey_unit_population_moment

abbrev PositiveTransport := Submission.Lib.BR3PacketCredit.PositiveTransport

/-- The conclusion of o084, before its transport premise. -/
def UnitPopulationMoment : Prop :=
  ∀ R a₀ a₁ A δ : ℝ, 1 ≤ R → 0 < a₀ → 1 ≤ A → 0 < δ → ∀ J : ℕ, 0 < J → ∀ M : ℕ → ℝ, ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) → (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (k : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤ A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) → (∀ c ∈ Set.Icc 0 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) → ∀ (n : ℕ) (V X : Fin n → EuclideanSpace ℝ (Fin 2)) (η : Fin n → EuclideanSpace ℝ (Fin 2) → ℂ) (col : Fin n → Fin J), (∀ i j, i ≠ j → col i = col j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖) → (∀ i, ‖V i‖ ≤ R ∧ ‖X i‖ ≤ R ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η i) ∧ (∀ v, η i v ≠ 0 → ‖v‖ ≤ 4) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (η i) v‖ ≤ R ^ (k + 1) * (Nat.factorial k : ℝ) ^ 5) → ∀ (F : Finset (Fin n)) (u : Fin n → ℂ), (∀ i ∈ F, ‖u i‖ ≤ 1) → ∀ K : ℝ, 0 < K → (∀ (cap : Finset (Fin n)), cap ⊆ F → ∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 / 2 → ∀ (U : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)), (∀ i ∈ cap, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧ |(U (V i - z)) 1| ≤ lam ^ (-a)) → (cap.card : ℝ) ≤ K * lam ^ (-(a + b))) → ∀ (m : ℕ) (c : Fin m → ℝ) (Y : Fin m → EuclideanSpace ℝ (Fin 2)) (ψ : Fin m → EuclideanSpace ℝ (Fin 2) → ℂ), (∀ i j, i ≠ j → lam⁻¹ ≤ |c i - c j| ∨ lam⁻¹ ≤ ‖Y i - Y j‖) → (∀ i, c i ∈ Set.Icc 0 1 ∧ ‖Y i‖ ≤ R ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ i) ∧ (∀ v, ψ i v ≠ 0 → ‖v‖ ≤ R) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (ψ i) v‖ ≤ M k) → (∑ j, ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (c j) (Y j) v : ℝ) : ℂ)) * ψ j v * (∑ i ∈ F, u i * ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) * Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ))))‖ ^ 3) ≤ C * lam ^ δ * F.card * Real.sqrt K

/-- Sharp packet-score growth gives the exact unit-population moment. -/
theorem unit_population_of_half_growth
    (hgrowth : ∀ γ : ℝ, 0 < γ → γ < 1 → PacketGrowth γ (γ / 2)) :
    UnitPopulationMoment := by
  apply unit_moment_of_endpointGrowth
  intro γ hγ hγ1
  exact endpointGrowth_of_packetGrowth hγ (hgrowth γ hγ hγ1) endpointTrivial

/-- The preliminary rate and transport-driven improvement complete o084. -/
theorem unit_population_of_growth (hpre : PrelimGrowth)
    (himp : PositiveTransport → GrowthImprovement) :
    PositiveTransport → UnitPopulationMoment := by
  intro htransport
  exact unit_population_of_half_growth (packetGrowth_half hpre (himp htransport))

end Submission.Obl.br3_gevrey_unit_population_moment
