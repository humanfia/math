import Submission.Obl.k4_scalar_angular_pair_agreement.SourceCap

namespace Submission.Obl.k4_scalar_angular_pair_agreement

open Set MeasureTheory
open Submission.Obl.k4_scalar_linear_critical_extremizers.Split
open Submission.Obl.k4_scalar_terminal_chart_packet_extraction

section Charts

variable {p : Code} {B k T n : ℕ} {h θ : ℝ} {flag : Bool}
  {γ : Fin n → Fin (W p k)} {j : Fin n → Fin (2 ^ T)}
  {A : Fin n → Set (ℕ × (Fin 5 → ℝ))}
  {C : Fin n → Set ((ℕ × (Fin 5 → ℝ)) × ℝ)}
  {u v J : Fin n → ℝ} {P : Fin n → MvPolynomial (Fin 2) ℝ}
  {Λ : Fin (W p k) → ((Fin 2 → ℝ) × ℤ) → Finset (Fin n)}

/-- The old terminal list knows every selected label of its world almost everywhere. -/
theorem old_label_known_ae
    (hdata : ChartData p B (L p) (L p) h θ flag k T n γ j A C u v J P Λ)
    (i : Fin n) :
    ∀ᵐ q ∂mu p k (γ i), ∀ i' : Fin n,
      γ i' = γ i → q ∈ C i' → i' ∈ Λ (γ i) (obsL (N p k ^ (-L p)) q) := by
  have hknown (i' : Fin n) (hγ : γ i' = γ i) :
      ∀ᵐ q ∂mu p k (γ i), q ∈ C i' →
        i' ∈ Λ (γ i) (obsL (N p k ^ (-L p)) q) := by
    rw [ae_iff]
    have hz := hdata.2.2.2.2.2.2.2.2.1 i'
    rw [hγ] at hz
    convert hz using 1
    congr 1
    ext q
    simp only [mem_ofPred_eq, not_imp, obsL, spatial, Submission.Obl.k4_scalar_terminal_chart_packet_extraction.hidden, x, y]
  apply ae_all_iff.mpr
  intro i'
  by_cases hγ : γ i' = γ i
  · exact (hknown i' hγ).mono (fun q hq _ => hq)
  · exact Filter.Eventually.of_forall (fun q hq => (hγ hq).elim)

/-- Every selected bad witness satisfies the known-witness cap constraints almost everywhere. -/
theorem bad_witness_known_ae
    (hdata : ChartData p B (L p) (L p) h θ flag k T n γ j A C u v J P Λ)
    (a e : ℝ) (T₁ : ℕ) (b : Fin (2 ^ T₁)) (i : Fin n) :
    ∀ᵐ q ∂mu p k (γ i), q.1 ∈ A i →
      (∃ i' : Fin n, γ i' = γ i ∧ I T (j i') ⊆ I T₁ b ∧ q ∈ C i' ∧
        ¬ Agrees p k T₁ n u v P a e b i i') →
      q ∈ sourceBadKnownIncidences p k T n γ j A u v P Λ a e T₁ b i := by
  filter_upwards [old_label_known_ae hdata i] with q hq
  rintro hl ⟨i', hγ, hblock, hCi', hbad⟩
  have hCsub := hdata.2.2.2.2.1 i' hCi'
  exact ⟨hl, hblock hCsub.2.2, i', hblock, hCsub.2.1, hbad, hq i' hγ hCi'⟩

end Charts

end Submission.Obl.k4_scalar_angular_pair_agreement
