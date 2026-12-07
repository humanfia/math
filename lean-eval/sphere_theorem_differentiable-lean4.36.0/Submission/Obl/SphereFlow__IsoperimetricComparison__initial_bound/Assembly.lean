import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.Rosenau
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.Disks

open Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The comparison in the frozen theorem, at the initial conformal factor. -/
def InitialComparison
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (k z : ℝ) : Prop :=
  ∀ F : ℝ × ℝ → M, IsEmbeddedDisk (I := I) F →
    16 * Real.pi ^ 2 / k * rosenauProfile z (k * diskArea g F / (4 * Real.pi)) ≤
      diskLength g F ^ 2

/-- The exact scale conversion from normalized perimeter squares. -/
lemma initialComparison_of_normalized
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    {k z : ℝ} (hk : 0 < k)
    (h : ∀ F : ℝ × ℝ → M, IsEmbeddedDisk (I := I) F →
      rosenauProfile z (k * diskArea g F / (4 * Real.pi)) ≤
        k * diskLength g F ^ 2 / (16 * Real.pi ^ 2)) :
    InitialComparison g k z := by
  intro F hF
  calc
    16 * Real.pi ^ 2 / k * rosenauProfile z (k * diskArea g F / (4 * Real.pi)) ≤
        16 * Real.pi ^ 2 / k * (k * diskLength g F ^ 2 / (16 * Real.pi ^ 2)) :=
      mul_le_mul_of_nonneg_left (h F hF) (by positivity)
    _ = diskLength g F ^ 2 := by field_simp

/-- Direct geometric hypotheses sufficient for the initial comparison.
All disk areas and boundary lengths here are the frozen Gram integrals. -/
theorem initialComparison_of_quadratic_estimates
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    {k C δ m : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (hm : 0 < m)
    (hsmall : 2 * C * δ ≤ 1)
    (hleft : ∀ F : ℝ × ℝ → M, IsEmbeddedDisk (I := I) F →
      k * diskArea g F / (4 * Real.pi) ∈ Icc 0 δ →
      k * diskArea g F / (4 * Real.pi) -
          C * (k * diskArea g F / (4 * Real.pi)) ^ 2 ≤
        k * diskLength g F ^ 2 / (16 * Real.pi ^ 2))
    (hright : ∀ F : ℝ × ℝ → M, IsEmbeddedDisk (I := I) F →
      k * diskArea g F / (4 * Real.pi) ∈ Icc (1 - δ) 1 →
      (1 - k * diskArea g F / (4 * Real.pi)) -
          C * (1 - k * diskArea g F / (4 * Real.pi)) ^ 2 ≤
        k * diskLength g F ^ 2 / (16 * Real.pi ^ 2))
    (hmiddle : ∀ F : ℝ × ℝ → M, IsEmbeddedDisk (I := I) F →
      k * diskArea g F / (4 * Real.pi) ∈ Icc δ (1 - δ) →
      m ≤ k * diskLength g F ^ 2 / (16 * Real.pi ^ 2)) :
    ∃ z : ℝ, 0 < z ∧ InitialComparison g k z := by
  let D := {F : ℝ × ℝ → M // IsEmbeddedDisk (I := I) F}
  let area : D → ℝ := fun F => k * diskArea g F.val / (4 * Real.pi)
  let perimeterSq : D → ℝ := fun F => k * diskLength g F.val ^ 2 / (16 * Real.pi ^ 2)
  obtain ⟨z, hz, hbelow⟩ := exists_parameter_of_quadratic_bounds area perimeterSq hC hm hsmall
    (fun F => by dsimp [perimeterSq]; positivity)
    (fun F => hleft F.val F.property)
    (fun F => hright F.val F.property)
    (fun F => hmiddle F.val F.property)
  refine ⟨z, hz, initialComparison_of_normalized g hk ?_⟩
  intro F hF
  exact hbelow ⟨F, hF⟩

/-- A version suited to rational local isoperimetric inequalities. -/
theorem initialComparison_of_rational_estimates
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    {k C δ m : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (hm : 0 < m)
    (hleft : ∀ F : ℝ × ℝ → M, IsEmbeddedDisk (I := I) F →
      k * diskArea g F / (4 * Real.pi) ∈ Icc 0 δ →
      (k * diskArea g F / (4 * Real.pi)) /
          (1 + C * (k * diskArea g F / (4 * Real.pi))) ≤
        k * diskLength g F ^ 2 / (16 * Real.pi ^ 2))
    (hright : ∀ F : ℝ × ℝ → M, IsEmbeddedDisk (I := I) F →
      k * diskArea g F / (4 * Real.pi) ∈ Icc (1 - δ) 1 →
      (1 - k * diskArea g F / (4 * Real.pi)) /
          (1 + C * (1 - k * diskArea g F / (4 * Real.pi))) ≤
        k * diskLength g F ^ 2 / (16 * Real.pi ^ 2))
    (hmiddle : ∀ F : ℝ × ℝ → M, IsEmbeddedDisk (I := I) F →
      k * diskArea g F / (4 * Real.pi) ∈ Icc δ (1 - δ) →
      m ≤ k * diskLength g F ^ 2 / (16 * Real.pi ^ 2)) :
    ∃ z : ℝ, 0 < z ∧ InitialComparison g k z := by
  let D := {F : ℝ × ℝ → M // IsEmbeddedDisk (I := I) F}
  let area : D → ℝ := fun F => k * diskArea g F.val / (4 * Real.pi)
  let perimeterSq : D → ℝ := fun F => k * diskLength g F.val ^ 2 / (16 * Real.pi ^ 2)
  obtain ⟨z, hz, hbelow⟩ := exists_parameter_of_rational_bounds area perimeterSq hC hm
    (fun F => by dsimp [perimeterSq]; positivity)
    (fun F => hleft F.val F.property)
    (fun F => hright F.val F.property)
    (fun F => hmiddle F.val F.property)
  refine ⟨z, hz, initialComparison_of_normalized g hk ?_⟩
  intro F hF
  exact hbelow ⟨F, hF⟩

/-- The geometric input can be restricted to short boundaries. -/
def ShortBoundaryEstimate
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (k : ℝ) : Prop :=
  ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ F : ℝ × ℝ → M, IsEmbeddedDisk (I := I) F →
    k * diskLength g F ^ 2 / (16 * Real.pi ^ 2) < ε →
    k * diskArea g F / (4 * Real.pi) ≤
      k * diskLength g F ^ 2 / (16 * Real.pi ^ 2) +
        C * (k * diskLength g F ^ 2 / (16 * Real.pi ^ 2)) ^ 2 ∨
    1 - k * diskArea g F / (4 * Real.pi) ≤
      k * diskLength g F ^ 2 / (16 * Real.pi ^ 2) +
        C * (k * diskLength g F ^ 2 / (16 * Real.pi ^ 2)) ^ 2

/-- This packages all the remaining geometry into a small-side area estimate;
long boundaries satisfy the comparison by the explicit `1/z` upper bound. -/
theorem initialComparison_of_short_boundary
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    {k : ℝ} (hk : 0 < k) (hshort : ShortBoundaryEstimate g k) :
    ∃ z : ℝ, 0 < z ∧ InitialComparison g k z := by
  rcases hshort with ⟨C, ε, hC, hε, hshort⟩
  let D := {F : ℝ × ℝ → M // IsEmbeddedDisk (I := I) F}
  let area : D → ℝ := fun F => k * diskArea g F.val / (4 * Real.pi)
  let perimeterSq : D → ℝ := fun F => k * diskLength g F.val ^ 2 / (16 * Real.pi ^ 2)
  obtain ⟨z, hz, hbelow⟩ := exists_parameter_of_short_perimeter area perimeterSq hC hε
    (fun F => by dsimp [perimeterSq]; positivity)
    (fun F => hshort F.val F.property)
  refine ⟨z, hz, initialComparison_of_normalized g hk ?_⟩
  intro F hF
  exact hbelow ⟨F, hF⟩

/-- Conversion of a geometric area estimate to the normalized variables. -/
lemma normalize_area_length_estimate {A L C k : ℝ} (hk : 0 < k)
    (h : 4 * Real.pi * A ≤ L ^ 2 + C * L ^ 4) :
    k * A / (4 * Real.pi) ≤ k * L ^ 2 / (16 * Real.pi ^ 2) +
      (16 * Real.pi ^ 2 * C / k) * (k * L ^ 2 / (16 * Real.pi ^ 2)) ^ 2 := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hh := mul_le_mul_of_nonneg_left h
    (by positivity : (0 : ℝ) ≤ k / (16 * Real.pi ^ 2))
  convert hh using 1 <;> field_simp <;> ring

/-- A short-boundary estimate in ordinary area and length units suffices.
The total-area input is only the lower bound `4*pi ≤ k*V`. -/
theorem shortBoundaryEstimate_of_area_bound
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    {k V C r : ℝ} (hk : 0 < k) (hV : 4 * Real.pi ≤ k * V)
    (hC : 0 ≤ C) (hr : 0 < r)
    (hshort : ∀ F : ℝ × ℝ → M, IsEmbeddedDisk (I := I) F →
      diskLength g F < r →
      4 * Real.pi * diskArea g F ≤ diskLength g F ^ 2 + C * diskLength g F ^ 4 ∨
      4 * Real.pi * (V - diskArea g F) ≤ diskLength g F ^ 2 + C * diskLength g F ^ 4) :
    ShortBoundaryEstimate g k := by
  refine ⟨16 * Real.pi ^ 2 * C / k, k * r ^ 2 / (16 * Real.pi ^ 2),
    by positivity, by positivity, ?_⟩
  intro F hF hsmall
  have hl : diskLength g F < r := by
    have hh := (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 16 * Real.pi ^ 2)).mp hsmall
    have hs := (mul_lt_mul_iff_right₀ hk).mp hh
    nlinarith [diskLength_nonneg g F]
  rcases hshort F hF hl with ha | ha
  · exact Or.inl (normalize_area_length_estimate hk ha)
  · refine Or.inr (le_trans ?_ (normalize_area_length_estimate hk ha))
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)).mpr
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    nlinarith

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
