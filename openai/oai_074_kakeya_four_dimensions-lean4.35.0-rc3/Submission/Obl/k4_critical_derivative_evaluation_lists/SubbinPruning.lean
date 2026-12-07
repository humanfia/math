import Submission.Lib.K4ReferencePruning
import Submission.Obl.k4_critical_derivative_evaluation_lists.CoefficientSubbinLists

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open MeasureTheory Set Finset
open scoped ENNReal

noncomputable section

/-- A finite table of state floors can be imposed without changing any retained
whole-state mass. All discarded mass is paid from the original floor budget. -/
theorem finite_state_floor_pruning {Ω Q : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [Countable Q] [DecidableEq Q]
    (μ : Measure Ω) (state : Ω → Q) (hstate : Measurable state)
    (F : Finset Q) (hcover : ∀ᵐ p ∂μ, state p ∈ F)
    (θ : Q → ℝ) :
    ∃ σ : Measure Ω, σ ≤ μ ∧
      μ univ ≤ σ univ + ∑ q ∈ F, ENNReal.ofReal (θ q) ∧
      (∀ q, σ (state ⁻¹' {q}) = 0 ∨ σ (state ⁻¹' {q}) = μ (state ⁻¹' {q})) ∧
      ∀ᵐ p ∂σ, state p ∈ F ∧ ENNReal.ofReal (θ (state p)) ≤ σ (state ⁻¹' {state p}) := by
  classical
  let w : Q → ℝ≥0∞ := fun q => if q ∈ F then ENNReal.ofReal (θ q) else 0
  let V := Submission.Lib.K4ReferencePruning.referenceKeep μ state w 1
  let σ := μ.restrict V
  have hV : MeasurableSet V :=
    Submission.Lib.K4ReferencePruning.measurableSet_referenceKeep μ state hstate w 1
  have hsum : (∑' q, w q) = ∑ q ∈ F, ENNReal.ofReal (θ q) := by
    rw [tsum_eq_sum (s := F) (fun q hq => by simp [w, hq])]
    exact Finset.sum_congr rfl (fun q hq => by simp only [w, if_pos hq])
  have hwhole (q : Q) : σ (state ⁻¹' {q}) =
      if w q ≤ μ (state ⁻¹' {q}) then μ (state ⁻¹' {q}) else 0 := by
    simpa only [one_mul] using
      Submission.Lib.K4ReferencePruning.reference_kept_state_mass μ state hstate w 1 q
  refine ⟨σ, Measure.restrict_le_self, ?_, ?_, ?_⟩
  · simpa only [one_mul, hsum] using
      Submission.Lib.K4ReferencePruning.reference_pruning_mass_budget μ state hstate w 1
  · intro q
    rw [hwhole]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · have hc : ∀ᵐ p ∂σ, state p ∈ F :=
      ae_mono Measure.restrict_le_self hcover
    filter_upwards [hc, ae_restrict_mem hV] with p hp hkeep
    refine ⟨hp, ?_⟩
    have hfloor : w (state p) ≤ μ (state ⁻¹' {state p}) := by
      simpa only [V, Submission.Lib.K4ReferencePruning.referenceKeep, Set.mem_setOf_eq, one_mul] using hkeep
    rw [hwhole, if_pos hfloor]
    simpa only [w, if_pos hp] using hfloor

/-- Compatible coefficient entries in a fixed old group and time subbin are
counted by their unchanged subbin floors and the original scalar-band cap. -/
theorem coefficient_lists_on_one_subbin {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (D : Set Ω) (hD : MeasurableSet D)
    (a : Ω → Submission.Obl.k4_scalar_coefficient_clustering.Coeff)
    (ha : Measurable a) (time : Ω → ℝ)
    (C : Finset (Fin 3 → ℤ)) (p B h θ M : ℝ)
    (hp : 0 < p) (hθ : 0 < θ)
    (hB : ∀ e ∈ D, ‖a e‖ ≤ B)
    (hunit : ∀ e ∈ D, time e ∈ Icc (0 : ℝ) 1)
    (htime : ∀ e ∈ D, ∀ e' ∈ D, |time e - time e'| ≤ h)
    (hband : ∀ j : ℤ, μ.real {e | |Submission.Obl.k4_scalar_coefficient_clustering.quadratic
      (a e) (time e) - p * (j : ℝ)| ≤ 10 * p + 3 * B * h} ≤ M) :
    ∃ lists : ℤ → Finset (Fin 3 → ℤ),
      (∀ j, ((lists j).card : ℝ) ≤ M / θ) ∧
      ∀ e ∈ D,
        Submission.Obl.k4_scalar_coefficient_clustering.coefficientCode p (a e) ∈ C →
        θ ≤ μ.real {e' | e' ∈ D ∧
          Submission.Obl.k4_scalar_coefficient_clustering.coefficientCode p (a e') =
            Submission.Obl.k4_scalar_coefficient_clustering.coefficientCode p (a e)} →
        Submission.Obl.k4_scalar_coefficient_clustering.coefficientCode p (a e) ∈
          lists ⌊Submission.Obl.k4_scalar_coefficient_clustering.quadratic (a e) (time e) / p⌋ := by
  classical
  let cell : (Fin 3 → ℤ) → Set Ω := fun q =>
    {e | e ∈ D ∧ Submission.Obl.k4_scalar_coefficient_clustering.coefficientCode p (a e) = q}
  let lists : ℤ → Finset (Fin 3 → ℤ) := fun j =>
    C.filter (fun q => θ ≤ μ.real (cell q) ∧
      ∃ e ∈ cell q,
        ⌊Submission.Obl.k4_scalar_coefficient_clustering.quadratic (a e) (time e) / p⌋ = j)
  refine ⟨lists, ?_, ?_⟩
  · intro j
    apply coefficient_subbin_list_card μ (lists j) cell a time p B h θ M j hp hθ
    · intro q hq
      exact hD.inter ((Submission.Obl.k4_scalar_coefficient_clustering.measurable_coefficientCode p
        |>.comp ha) (measurableSet_singleton q))
    · intro q hq e he
      exact he.2
    · intro q hq e he
      exact hB e he.1
    · intro q hq e he
      exact hunit e he.1
    · intro q hq e he e' he'
      exact htime e he.1 e' he'.1
    · intro q hq
      exact (Finset.mem_filter.mp hq).2.1
    · intro q hq
      exact (Finset.mem_filter.mp hq).2.2
    · exact hband j
  · intro e he hc hf
    exact Finset.mem_filter.mpr ⟨hc, hf, e, ⟨he, rfl⟩, rfl⟩

end
end Submission.Obl.k4_critical_derivative_evaluation_lists
