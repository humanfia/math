import Submission.Obl.k4_scalar_true_terminal_lifting.DyadicComposition
import Submission.Obl.k4_scalar_true_terminal_lifting.ListMultiplicity

open MeasureTheory Set
open scoped ENNReal

namespace Submission.Obl.k4_scalar_true_terminal_lifting

open k4_scalar_linear_critical_extremizers.Split

/-- Raw parent assignments already control the sum of retained original masses
by twice their original-world union mass. Closed dyadic endpoints are included
pointwise, so no time-endpoint null-set argument is needed. -/
theorem raw_parent_subselection_mass_le_union
    {X ι Γ : Type*} [MeasurableSpace X] [Fintype ι] [Fintype Γ]
    (μ : Γ → Measure (X × ℝ)) (T : ℕ) (γ : ι → Γ) (j : ι → Fin (2 ^ T))
    (A : ι → Set X) (C : ι → Set (X × ℝ)) (hC : ∀ i, MeasurableSet (C i))
    (hsub : ∀ i, C i ⊆ A i ×ˢ I T (j i))
    (hdisj : ∀ i i', i ≠ i' → γ i = γ i' → j i = j i' → Disjoint (A i) (A i'))
    (w : Γ → ℝ≥0∞) (R : ι → Set (X × ℝ)) (hR : ∀ i, MeasurableSet (R i))
    (hRsub : ∀ i, R i ⊆ C i) :
    (∑ i, w (γ i) * μ (γ i) (R i)) ≤
      2 * ∑ a, w a * μ a {z | ∃ i, γ i = a ∧ z ∈ R i} := by
  classical
  let L : Γ → X × ℝ → Finset ι := fun a z =>
    Finset.univ.filter (fun i => γ i = a ∧ z.1 ∈ A i ∧ z.2 ∈ I T (j i))
  have hknown (i : ι) : ∀ᵐ z ∂(μ (γ i)).restrict (C i), i ∈ L (γ i) z := by
    filter_upwards [ae_restrict_mem (hC i)] with z hz
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hsub i hz
  have hcard (a : Γ) (z : X × ℝ) : ((L a z).card : ℝ≥0∞) ≤ 2 := by
    exact_mod_cast parent_assignment_multiplicity_le_two T γ j A hdisj a z.1 z.2
  exact grouped_subselection_mass_le_union μ γ C hC L hknown 2 hcard w R hR hRsub

end Submission.Obl.k4_scalar_true_terminal_lifting
