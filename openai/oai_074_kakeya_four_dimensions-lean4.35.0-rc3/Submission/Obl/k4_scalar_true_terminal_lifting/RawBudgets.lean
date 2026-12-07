import Submission.Obl.k4_scalar_true_terminal_lifting.FiniteInterface
import Submission.Obl.k4_scalar_true_terminal_lifting.RefinementData

namespace Submission.Obl.k4_scalar_true_terminal_lifting

open MeasureTheory Set
open scoped ENNReal BigOperators
open k4_scalar_linear_critical_extremizers.Split

/-- The finite version of the refinement's original prior normalizer. -/
noncomputable def rawChartNormalizer (p : Code) (k T : ℕ) {n : ℕ}
    (γ : Fin n → Fin (W p k)) (A : Fin n → Set (ℕ × (Fin 5 → ℝ))) : ℝ :=
  ∑ i, ω p k (γ i) * ((2 : ℝ) ^ T)⁻¹ * (ν p k (γ i) (A i)).toReal

section

variable {p : Code} {B k T n : ℕ} {r b h ε : ℝ} {isTrue : Bool}
    {γ : Fin n → Fin (W p k)} {j : Fin n → Fin (2 ^ T)}
    {A : Fin n → Set (ℕ × (Fin 5 → ℝ))}
    {C : Fin n → Set ((ℕ × (Fin 5 → ℝ)) × ℝ)} {u v J : Fin n → ℝ}
    {P : Fin n → MvPolynomial (Fin 2) ℝ}
    (hd : RawChartData p B r b h ε isTrue k T n γ j A C u v J P)

include hd in
theorem raw_selection_mass_le_budget (i : Fin n) :
    mu p k (γ i) (C i) ≤ ENNReal.ofReal (((2 : ℝ) ^ T)⁻¹) * ν p k (γ i) (A i) := by
  have htime : (volume : Measure ℝ) (I T (j i)) =
      ENNReal.ofReal (((2 : ℝ) ^ T)⁻¹) := by
    rw [I, Real.volume_Icc]
    congr 1
    rw [← sub_div]
    ring
  calc
    _ ≤ ((ν p k (γ i)).prod (volume : Measure ℝ)) (C i) :=
      Measure.restrict_apply_le _ _
    _ ≤ ((ν p k (γ i)).prod (volume : Measure ℝ)) (A i ×ˢ I T (j i)) :=
      measure_mono (fun z hz => (hd.2.2.2.2.1 i hz).2)
    _ = _ := by rw [Measure.prod_prod, htime]; exact mul_comm _ _

include hd in
theorem raw_assigned_prior_ne_zero (i : Fin n) : ν p k (γ i) (A i) ≠ 0 := by
  intro hz
  have hb := raw_selection_mass_le_budget hd i
  rw [hz, mul_zero] at hb
  exact (not_lt_of_ge hb) (hd.2.2.2.2.2.1 i).1

theorem rawChartNormalizer_ofReal (hp : SampleValid p k) :
    ENNReal.ofReal (rawChartNormalizer p k T γ A) =
      ∑ i, ENNReal.ofReal (ω p k (γ i)) *
        (ENNReal.ofReal (((2 : ℝ) ^ T)⁻¹) * ν p k (γ i) (A i)) := by
  have hw (i : Fin n) : 0 ≤ ω p k (γ i) := (hp.2 _).1
  have hdt : 0 ≤ ((2 : ℝ) ^ T)⁻¹ := by positivity
  have hfinite (i : Fin n) : ν p k (γ i) (A i) ≠ ∞ := by
    let : IsProbabilityMeasure (ν p k (γ i)) := (hp.2 _).2.1
    exact measure_ne_top _ _
  rw [rawChartNormalizer, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (mul_nonneg (hw i) hdt) ENNReal.toReal_nonneg)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_mul (mul_nonneg (hw i) hdt), ENNReal.ofReal_mul (hw i),
    ENNReal.ofReal_toReal (hfinite i), mul_assoc]

include hd in
/-- The raw success clause already bounds the full-prior normalizer below;
lists and global exactness are unnecessary. -/
theorem rawChartNormalizer_lower_bound (hp : SampleValid p k) :
    N p k ^ (-ε) ≤ rawChartNormalizer p k T γ A := by
  have hZ : 0 ≤ rawChartNormalizer p k T γ A := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (mul_nonneg (hp.2 _).1 (by positivity)) ENNReal.toReal_nonneg
  apply (ENNReal.ofReal_le_ofReal_iff hZ).mp
  calc
    _ ≤ ∑ a, ENNReal.ofReal (ω p k a) *
        mu p k a {z | ∃ i, γ i = a ∧ z ∈ C i} := hd.2.2.2.2.2.2
    _ ≤ ∑ i, ENNReal.ofReal (ω p k (γ i)) * mu p k (γ i) (C i) :=
      weighted_union_mass_le_sum (mu p k) (fun a => ENNReal.ofReal (ω p k a)) γ C
    _ ≤ ∑ i, ENNReal.ofReal (ω p k (γ i)) *
        (ENNReal.ofReal (((2 : ℝ) ^ T)⁻¹) * ν p k (γ i) (A i)) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul' le_rfl (raw_selection_mass_le_budget hd i))
    _ = _ := (rawChartNormalizer_ofReal hp).symm

end

end Submission.Obl.k4_scalar_true_terminal_lifting
