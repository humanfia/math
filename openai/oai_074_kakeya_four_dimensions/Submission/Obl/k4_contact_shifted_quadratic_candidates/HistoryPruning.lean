import Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.StablePruning
import Submission.Obl.k4_horizontal_supercritical_three_projections.Parent.Mass

namespace Submission.Obl.k4_contact_shifted_quadratic_candidates

open Set MeasureTheory
open scoped ENNReal

noncomputable section

/-- Prune all history cells together, charging the unchanged original label
reference equally to its possible histories. Every nonempty surviving cell has
its floor in the final restriction. -/
theorem simultaneous_history_pruning
    {Ω H : Type*} [MeasurableSpace Ω] [Fintype H]
    (I : H → Type*) [∀ h, Fintype (I h)]
    (M : H → ℕ) (hM : ∀ h, 0 < M h)
    (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (Cells : (h : H) → I h → Fin (M h) → Set Ω)
    (hCells : ∀ h i u, MeasurableSet (Cells h i u))
    (reference : (h : H) → I h → ℝ≥0∞)
    (hbudget : ∀ h, ∑ i, reference h i ≤ 1) (δ : ℝ≥0∞) :
    ∃ E : Set Ω, MeasurableSet E ∧ E ⊆ A ∧
      μ A ≤ μ E + (Fintype.card H : ℝ≥0∞) * δ ∧
      ∀ h i u, E ∩ Cells h i u = ∅ ∨
        (δ / (M h : ℝ≥0∞)) * reference h i ≤ μ (E ∩ Cells h i u) := by
  classical
  let State := Σ h : H, I h × Fin (M h)
  let cell : State → Set Ω := fun z => Cells z.1 z.2.1 z.2.2
  let weight : State → ℝ≥0∞ := fun z =>
    (δ / (M z.1 : ℝ≥0∞)) * reference z.1 z.2.1
  have hw : ∑ z : State, weight z ≤ (Fintype.card H : ℝ≥0∞) * δ := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ h : H, δ * ∑ i, reference h i := by
        apply Finset.sum_congr rfl
        intro h _
        rw [Fintype.sum_prod_type]
        dsimp only [weight]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hnonzero : (M h : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hM h).ne'
        have hfinite : (M h : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        simp_rw [← mul_assoc]
        rw [← Finset.mul_sum, mul_comm (M h : ℝ≥0∞) (δ / (M h : ℝ≥0∞)),
          ENNReal.div_mul_cancel hnonzero hfinite]
      _ ≤ ∑ _h : H, δ := Finset.sum_le_sum (fun h _ => by
        simpa only [mul_one] using mul_le_mul' le_rfl (hbudget h))
      _ = _ := by simp [nsmul_eq_mul]
  obtain ⟨E, hE, hsub, hmass, hfloor⟩ :=
    Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.PathPruning.simultaneous_cell_pruning
      μ cell weight Finset.univ (fun z _ => hCells z.1 z.2.1 z.2.2) A hA
  refine ⟨E, hE, hsub, hmass.trans (add_le_add le_rfl hw), ?_⟩
  intro h i u
  exact hfloor ⟨h, i, u⟩ (Finset.mem_univ _)


/-- The same pruning theorem with an arbitrary finite history type. -/
theorem simultaneous_history_type_pruning
    {Ω H : Type*} [MeasurableSpace Ω] [Fintype H]
    (I U : H → Type*) [∀ h, Fintype (I h)] [∀ h, Fintype (U h)]
    [∀ h, Nonempty (U h)]
    (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (Cells : (h : H) → I h → U h → Set Ω)
    (hCells : ∀ h i u, MeasurableSet (Cells h i u))
    (reference : (h : H) → I h → ℝ≥0∞)
    (hbudget : ∀ h, ∑ i, reference h i ≤ 1) (δ : ℝ≥0∞) :
    ∃ E : Set Ω, MeasurableSet E ∧ E ⊆ A ∧
      μ A ≤ μ E + (Fintype.card H : ℝ≥0∞) * δ ∧
      ∀ h i u, E ∩ Cells h i u = ∅ ∨
        (δ / (Fintype.card (U h) : ℝ≥0∞)) * reference h i ≤ μ (E ∩ Cells h i u) := by
  classical
  let e (h : H) := Fintype.equivFin (U h)
  obtain ⟨E, hE, hsub, hmass, hfloor⟩ := simultaneous_history_pruning I
    (fun h => Fintype.card (U h)) (fun h => Fintype.card_pos)
    μ A hA (fun h i u => Cells h i ((e h).symm u))
    (fun h i u => hCells h i _) reference hbudget δ
  refine ⟨E, hE, hsub, hmass, ?_⟩
  intro h i u
  simpa only [Equiv.symm_apply_apply] using hfloor h i (e h u)

/-- The history budget uses the full original prior, even if the current
incidence law has already been restricted or the successful affine entry is rare. -/
theorem simultaneous_original_label_history_pruning
    {α H : Type*} [MeasurableSpace α] [Fintype H]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (I : H → Type*) [∀ h, Fintype (I h)]
    (T : H → ℕ) (j : (h : H) → I h → Fin (2 ^ T h))
    (A : (h : H) → I h → Set α)
    (hA : ∀ h i, MeasurableSet (A h i))
    (hdisj : ∀ h i i', i ≠ i' → j h i = j h i' → Disjoint (A h i) (A h i'))
    (M : H → ℕ) (hM : ∀ h, 0 < M h)
    (ρ : Measure (α × ℝ)) (source : Set (α × ℝ)) (hsource : MeasurableSet source)
    (Cells : (h : H) → I h → Fin (M h) → Set (α × ℝ))
    (hCells : ∀ h i u, MeasurableSet (Cells h i u)) (δ : ℝ≥0∞) :
    ∃ E : Set (α × ℝ), MeasurableSet E ∧ E ⊆ source ∧
      ρ source ≤ ρ E + (Fintype.card H : ℝ≥0∞) * δ ∧
      ∀ h i u, E ∩ Cells h i u = ∅ ∨
        (δ / (M h : ℝ≥0∞)) * (((2 : ℝ≥0∞) ^ T h)⁻¹ * ν (A h i)) ≤
          ρ (E ∩ Cells h i u) := by
  exact simultaneous_history_pruning I M hM ρ source hsource Cells hCells
    (fun h i => ((2 : ℝ≥0∞) ^ T h)⁻¹ * ν (A h i))
    (fun h =>
      Submission.Obl.k4_horizontal_supercritical_three_projections.Parent.sum_full_label_weights_le_one
        ν (T h) (j h) (A h) (hA h) (hdisj h)) δ

end

end Submission.Obl.k4_contact_shifted_quadratic_candidates
