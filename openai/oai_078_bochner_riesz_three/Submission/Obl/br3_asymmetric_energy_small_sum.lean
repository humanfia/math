import Submission.Obl.br3_asymmetric_energy_small_sum.Main
import Submission.Obl.br3_asymmetric_energy_small_sum.Lift

namespace Submission

/-- High asymmetric integer energy yields large subsets with a small full sumset,
with the energy tolerance chosen after the requested ambient power loss. -/
theorem br3_asymmetric_energy_small_sum :
    ∀ τ : ℝ, 0 < τ → ∃ e D : ℝ, 0 < e ∧ 2 ≤ D ∧ ∀ L : ℝ, D ≤ L →
      ∀ X B : Finset ℤ, X.Nonempty → B.Nonempty →
      (∀ x ∈ X, |(x : ℝ)| ≤ L) → (∀ z ∈ B, |(z : ℝ)| ≤ L) →
      L ^ (-e) * X.card * (B.card : ℝ) ^ 2 ≤ (X.addEnergy B : ℝ) →
      ∃ A C : Finset ℤ, A ⊆ X ∧ C ⊆ B ∧ A.Nonempty ∧ C.Nonempty ∧
        L ^ (-τ) * X.card ≤ (A.card : ℝ) ∧
        L ^ (-τ) * B.card ≤ (C.card : ℝ) ∧
        (((A.product C).image (fun p => p.1+p.2)).card : ℝ) ≤ L ^ τ * A.card := by
  intro τ hτ
  obtain ⟨e, D, he, hD, hmain⟩ :=
    Obl.br3_asymmetric_energy_small_sum.ambient_extraction_of_lift
      Obl.br3_asymmetric_energy_small_sum.dyadic_lift τ hτ
  refine ⟨e, D, he, hD, ?_⟩
  intro L hL X B hX hB hXL _hBL hE
  exact hmain L hL X B hX hB hXL hE

end Submission
