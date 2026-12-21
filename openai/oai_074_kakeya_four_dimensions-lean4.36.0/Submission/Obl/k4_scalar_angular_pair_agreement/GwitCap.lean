import Submission.Obl.k4_scalar_angular_pair_agreement.Fixed
import Submission.Obl.k4_scalar_angular_pair_agreement.KnownWitnesses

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

/-- Every selected bad witness is known by the original terminal list almost everywhere. -/
theorem gwit_known_ae
    (hdata : ChartData p B (L p) (L p) h θ flag k T n γ j A C u v J P Λ)
    (a e : ℝ) (T₁ : ℕ) (b : Fin (2 ^ T₁)) (i : Fin n) :
    ∀ᵐ q ∂mu p k (γ i),
      q ∈ Gwit p k T n γ j C u v P a e T₁ (γ i) b i → q.1 ∈ A i →
        q ∈ sourceBadKnownIncidences p k T n γ j A u v P Λ a e T₁ b i := by
  classical
  filter_upwards [bad_witness_known_ae hdata a e T₁ b i] with q hq
  intro hGw hl
  apply hq hl
  simp only [Gwit, mem_iUnion] at hGw
  obtain ⟨i', hi', hCi'⟩ := hGw
  have hfilter := Finset.mem_filter.mp hi'
  have hblk := mem_Sblk.mp hfilter.1
  exact ⟨i', hblk.1, hblk.2, hCi', hfilter.2⟩

/-- Deleting list failures costs zero original selected mass, also off any exceptional set. -/
theorem gwit_off_le_known
    (hdata : ChartData p B (L p) (L p) h θ flag k T n γ j A C u v J P Λ)
    (a e : ℝ) (T₁ : ℕ) (b : Fin (2 ^ T₁)) (i : Fin n)
    (Q : Set ((ℕ × (Fin 5 → ℝ)) × ℝ)) :
    mu p k (γ i) ((Gwit p k T n γ j C u v P a e T₁ (γ i) b i ∩ A i ×ˢ univ) \ Q) ≤
      mu p k (γ i) (sourceBadKnownIncidences p k T n γ j A u v P Λ a e T₁ b i \ Q) := by
  classical
  apply measure_mono_ae
  exact (gwit_known_ae hdata a e T₁ b i).mono
    (fun q hq hmem => ⟨hq hmem.1.1 hmem.1.2.1, hmem.2⟩)

/-- A selected witness of the source world lies in the original world event. -/
theorem gwit_subset_E
    (hdata : ChartData p B (L p) (L p) h θ flag k T n γ j A C u v J P Λ)
    (a e : ℝ) (T₁ : ℕ) (b : Fin (2 ^ T₁)) (i : Fin n) :
    Gwit p k T n γ j C u v P a e T₁ (γ i) b i ⊆ E p k (γ i) := by
  classical
  intro q hq
  simp only [Gwit, mem_iUnion] at hq
  obtain ⟨i', hi', hCi'⟩ := hq
  have hγ := (mem_Sblk.mp (Finset.mem_filter.mp hi').1).1
  have hE := (hdata.2.2.2.2.1 i' hCi').1
  simpa only [hγ] using hE

/-- The prior-times-time measure of selected witnesses equals their original selected law. -/
theorem gwit_off_product_eq_selected
    (hdata : ChartData p B (L p) (L p) h θ flag k T n γ j A C u v J P Λ)
    (a e : ℝ) (T₁ : ℕ) (b : Fin (2 ^ T₁)) (i : Fin n)
    (Q : Set ((ℕ × (Fin 5 → ℝ)) × ℝ)) (hQ : MeasurableSet Q) :
    ((ν p k (γ i)).prod volume)
        ((Gwit p k T n γ j C u v P a e T₁ (γ i) b i ∩ A i ×ˢ univ) \ Q) =
      mu p k (γ i) ((Gwit p k T n γ j C u v P a e T₁ (γ i) b i ∩ A i ×ˢ univ) \ Q) := by
  classical
  have hC : ∀ i', MeasurableSet (C i') := fun i' => (hdata.2.2.1 i').2
  have hA : MeasurableSet (A i) := (hdata.2.2.1 i).1
  rw [mu, Measure.restrict_apply
    (((measurableSet_Gwit hC u v P a e T₁ (γ i) b i).inter (hA.prod MeasurableSet.univ)).diff hQ)]
  congr 1
  symm; apply inter_eq_left.mpr; intro q hq; exact gwit_subset_E hdata a e T₁ b i hq.1.1

end Charts

end Submission.Obl.k4_scalar_angular_pair_agreement
