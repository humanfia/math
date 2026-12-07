import Submission.Obl.k4_scalar_true_terminal_lifting.SelectedTransport
import Submission.Obl.k4_scalar_true_terminal_lifting.ParentMultiplicity

namespace Submission.Obl.k4_scalar_true_terminal_lifting

open MeasureTheory Set
open scoped ENNReal BigOperators
open k4_scalar_linear_critical_extremizers.Split

/-- The lower normalizer bound and the geometric factor two spend at most
four copies of the input small exponent in retained mass. -/
theorem lifted_power_mass_lower {N ε Z : ℝ} {mass : ℝ≥0∞}
    (hN : 0 < N) (hlarge : 2 ≤ N ^ ε) (hZ : N ^ (-ε) ≤ Z)
    (hmass : ENNReal.ofReal (N ^ (-(2 * ε))) ≤ ENNReal.ofReal Z⁻¹ * (2 * mass)) :
    ENNReal.ofReal (N ^ (-(4 * ε))) ≤ mass := by
  have hZpos : 0 < Z := (Real.rpow_pos_of_pos hN _).trans_le hZ
  have hfac : ENNReal.ofReal (Z / 2) * ENNReal.ofReal Z⁻¹ * 2 = 1 := by
    have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
    have heq : Z / 2 * Z⁻¹ * 2 = 1 := by field_simp
    rw [htwo, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), heq, ENNReal.ofReal_one]
  have hlower : ENNReal.ofReal (Z / 2) * ENNReal.ofReal (N ^ (-(2 * ε))) ≤ mass := by
    calc
      _ ≤ ENNReal.ofReal (Z / 2) * (ENNReal.ofReal Z⁻¹ * (2 * mass)) :=
        mul_le_mul' le_rfl hmass
      _ = (ENNReal.ofReal (Z / 2) * ENNReal.ofReal Z⁻¹ * 2) * mass := by ring
      _ = mass := by rw [hfac, one_mul]
  have hpower : N ^ (-(4 * ε)) ≤ Z / 2 * N ^ (-(2 * ε)) := by
    calc
      N ^ (-(4 * ε)) = N ^ (-(3 * ε)) / N ^ ε := by
        rw [← Real.rpow_sub hN]
        congr 1
        ring
      _ ≤ N ^ (-(3 * ε)) / 2 :=
        div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hN _).le (by norm_num) hlarge
      _ = N ^ (-ε) / 2 * N ^ (-(2 * ε)) := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add hN]
        congr 2
        ring
      _ ≤ Z / 2 * N ^ (-(2 * ε)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hZ (by norm_num))
          (Real.rpow_pos_of_pos hN _).le
  apply (ENNReal.ofReal_le_ofReal hpower).trans
  rwa [ENNReal.ofReal_mul (by positivity)]

/-- Exact selected-law transport and the parent's dyadic multiplicity bound
control the child's retained union by the original lifted union. -/
theorem lifted_union_mass_le
    {X Y ι κ Γ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype ι] [Fintype κ] [Fintype Γ]
    (μ : Γ → Measure (X × ℝ)) (μ' : ι → Measure Y)
    (T : ℕ) (γ : ι → Γ) (j : ι → Fin (2 ^ T))
    (A : ι → Set X) (C : ι → Set (X × ℝ)) (hC : ∀ i, MeasurableSet (C i))
    (hsub : ∀ i, C i ⊆ A i ×ˢ I T (j i))
    (hdisj : ∀ i i', i ≠ i' → γ i = γ i' → j i = j i' → Disjoint (A i) (A i'))
    (F : ι → X × ℝ → Y) (hF : ∀ i, Measurable (F i))
    (parent : κ → ι) (D : κ → Set Y) (hD : ∀ a, MeasurableSet (D a))
    (w : Γ → ℝ) (hw : ∀ a, 0 ≤ w a) (m : ι → ℝ≥0∞)
    (hm : ∀ i, m i ≠ 0) (hmtop : ∀ i, m i ≠ ∞)
    {dt Z : ℝ} (hdt : 0 < dt) (hZ : 0 < Z)
    (hlaw : ∀ i, μ' i = (ENNReal.ofReal dt * m i)⁻¹ •
      ((μ (γ i)).restrict (C i)).map (F i)) :
    (∑ i, ENNReal.ofReal (w (γ i) * dt * (m i).toReal / Z) *
      μ' i {z | ∃ a, parent a = i ∧ z ∈ D a}) ≤
      ENNReal.ofReal Z⁻¹ * (2 * ∑ g, ENNReal.ofReal (w g) *
        μ g {z | ∃ a, γ (parent a) = g ∧ z ∈ C (parent a) ∩ F (parent a) ⁻¹' D a}) := by
  classical
  let U : ι → Set Y := fun i => {z | ∃ a, parent a = i ∧ z ∈ D a}
  have hU (i : ι) : MeasurableSet (U i) := by
    have heq : U i = ⋃ a, {z | parent a = i ∧ z ∈ D a} := by
      ext z
      simp only [U, mem_ofPred_eq, mem_iUnion]
    rw [heq]
    apply MeasurableSet.iUnion
    intro a
    by_cases ha : parent a = i
    · simpa [ha] using hD a
    · simp only [ha, false_and, ofPred_false, MeasurableSet.empty]
  let R : ι → Set (X × ℝ) := fun i => C i ∩ F i ⁻¹' U i
  have hR (i : ι) : MeasurableSet (R i) := (hC i).inter (hF i (hU i))
  have hRsub (i : ι) : R i ⊆ C i := inter_subset_left
  have hbound := raw_parent_subselection_mass_le_union μ T γ j A C hC hsub hdisj
    (fun g => ENNReal.ofReal (w g)) R hR hRsub
  have hunion :
      (∑ g, ENNReal.ofReal (w g) * μ g {z | ∃ i, γ i = g ∧ z ∈ R i}) =
        ∑ g, ENNReal.ofReal (w g) *
          μ g {z | ∃ a, γ (parent a) = g ∧ z ∈ C (parent a) ∩ F (parent a) ⁻¹' D a} := by
    apply Finset.sum_congr rfl
    intro g _
    congr 2
    ext z
    constructor
    · rintro ⟨i, hi, hzi, a, ha, hza⟩
      subst i
      exact ⟨a, hi, hzi, hza⟩
    · rintro ⟨a, ha, hza, hchild⟩
      exact ⟨parent a, ha, hza, a, rfl, hchild⟩
  calc
    _ = ENNReal.ofReal Z⁻¹ *
        ∑ i, ENNReal.ofReal (w (γ i)) * μ (γ i) (R i) := by
      simp_rw [hlaw]
      exact weighted_normalized_pushforward μ γ C F hF U hU w hw m hm hmtop hdt hZ
    _ ≤ ENNReal.ofReal Z⁻¹ *
        (2 * ∑ g, ENNReal.ofReal (w g) * μ g {z | ∃ i, γ i = g ∧ z ∈ R i}) :=
      mul_le_mul' le_rfl hbound
    _ = _ := by rw [hunion]

end Submission.Obl.k4_scalar_true_terminal_lifting
